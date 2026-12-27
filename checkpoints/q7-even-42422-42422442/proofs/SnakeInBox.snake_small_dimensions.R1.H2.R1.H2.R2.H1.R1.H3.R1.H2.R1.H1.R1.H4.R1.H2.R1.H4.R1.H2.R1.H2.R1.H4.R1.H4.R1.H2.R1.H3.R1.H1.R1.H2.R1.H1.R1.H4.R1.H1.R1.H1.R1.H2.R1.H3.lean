import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s35267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 59927477723179) (lf 8265096191712208519192) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724033677) (lf 14966390792) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 114361021841450) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261111943) (lf 3473789) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015642841255) (lf 9297978762848117375020) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 122609506680892) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 134153036005436) (lf 16846348531) (lf 16846348531))) (node (node (lf 954846693886673028) (lf 16913031292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 139651802185806) (lf 12953559213) (lf 12953559213)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (lf 8523849851)) (node (node (lf 125905692598437) (lf 1144050655733727352) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 9371900858127027437632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 12751847486) (lf 15503777959) (lf 15503777959)) (lf 3440913))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 105564391079976) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 116010289102868) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007367613317292) (lf 114361558761528) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 1116982327987077144) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 9150593961442522431532) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023623) (lf 1728720) (lf 2023623) (lf 2023623)) (node (lf 139104933028053) (lf 15839395948) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573011789929414664) (lf 1144021519950659638) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341567) (lf 7600923349557583544374) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 11812306956) (lf 1925349) (lf 1925349)) (lf 68727329235005)) (node (node (lf 1035920284480454790) (lf 7822194189957278826520) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12101532535098123517960) (lf 9298113886230101524552) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835915945) (lf 107762072190996) (lf 136904835915945) (lf 136904835915945)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 166033638277162) (lf 9150449844055423057960) (lf 166033638277162) (lf 166033638277162)) (node (lf 132506252353743) (lf 1004407181648838694) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 1704112) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113259295359110) (lf 1080971124496269356) (lf 113259295359110) (lf 113259295359110)) (node (lf 136902151184553) (lf 136351656640566) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564368585) (lf 1062927586512699400) (lf 14564368585) (lf 14564368585)) (lf 17114800375)) (node (node (lf 7969822186296669536392) (lf 954873085252239432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526449) (lf 9371873831031705026614) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 747687707626749988) (lf 7315726437) (lf 7315726437)) (lf 1720444884832141374)) (node (node (lf 128104447402149) (lf 139648178307096) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 9298276018015710412876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 101166076067876) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 109962706092076) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 127558315540584) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 1098992670636671032) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 14227767331) (lf 12013723795) (lf 12013723795)) (node (lf 16845791403) (lf 131954818023496) (lf 16845791403) (lf 16845791403)) (node (lf 614427) (lf 8707691939896383438856) (lf 614427) (lf 614427)) (lf 13872496543862660726840)) (node (node (lf 15033958552) (lf 1080980471888609364) (lf 15033958552) (lf 15033958552)) (node (lf 125907840344261) (lf 9150485886046581620800) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 104465416962110) (lf 16443547845) (lf 16443547845)) (lf 3293443)) (node (node (lf 8560118009301034123428) (lf 9298023787849274884120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551710789) (lf 9298276022413756923988) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 855780697364217894) (lf 68727060930667) (lf 68727060930667)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 9371900836136794882072) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 950357387305697292) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104396091597) (lf 101166478721066) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 900803497552822404) (lf 3408255) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802505322663) (lf 9371846803936382615596) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557378146326) (lf 14966816828) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2007157) (lf 127556100358206) (lf 2007157) (lf 2007157))) (node (node (lf 188435) (lf 17047249022) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 193520556802136) (lf 7231862344203410636812) (lf 193520556802136) (lf 193520556802136)) (lf 16980599027)) (node (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 9150666030031676768320) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227529) (lf 1704078) (lf 62129454227529) (lf 62129454227529)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 116559507521576) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 14161182740) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 114361827196988) (lf 7584211047) (lf 7584211047))) (node (node (lf 3020005381) (lf 900827139132686376) (lf 3020005381) (lf 3020005381)) (node (lf 66524816023577) (lf 9298239971626505338924) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 15571083368) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 129757942218856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101715094462613) (lf 954870336271843392) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 103363488743436) (lf 1925351) (lf 1925351)) (lf 14020088513050138345532)) (node (node (lf 31338833174565) (lf 9297933715856727310360) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 9298276015816687157320) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 91270471270436) (lf 136904835899593) (lf 136904835899593)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 9150503887250951602216) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 122609506533418) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 16376004724) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 18253709320) (lf 12215148598) (lf 18253709320) (lf 18253709320)) (node (lf 1116998273120780456) (lf 112163071557696) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711950553) (lf 8707610875103090622472) (lf 16711950553) (lf 16711950553)) (lf 16577880247)) (node (node (lf 1548437) (lf 1135017068199903304) (lf 1548437) (lf 1548437)) (node (lf 1614019) (lf 8855446061760190873654) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 846767998940708902) (lf 7315693637) (lf 7315693637)) (lf 140204578889919)) (node (node (lf 101716168335497) (lf 7822239225953552613400) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 9150539936938691559502) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 104464611000356) (lf 7449960491) (lf 7449960491)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772796967) (lf 123156845821996) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1728688) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 130854232637496) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074117) (lf 15033720928) (lf 46730922074117) (lf 46730922074117)) (node (lf 137451571396778) (lf 113263388508236) (lf 137451571396778) (lf 137451571396778)) (node (lf 2056415) (lf 104462731952136) (lf 2056415) (lf 2056415)) (lf 136905775456441)) (node (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 8855355995265201438784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 134152230912116) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 8560118009301034107016) (lf 9150485864056349065240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249052438445024641036) (lf 9298240000213807661152) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 936849888703348774) (lf 68727060930605) (lf 68727060930605)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 9371954879332323426328) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 116012436520972) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 107763548586026) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 9150512896649229615148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 1062965523690389572) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 13960249412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893319) (lf 900827140072210486) (lf 10268893319) (lf 10268893319)) (node (lf 532543) (lf 138553498501216) (lf 532543) (lf 532543)) (node (lf 15101272273) (lf 91268860657676) (lf 15101272273) (lf 15101272273)) (lf 17114816747)) (node (node (lf 3691323431) (lf 8264898033328603856920) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 9372062987713613070400) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 16375726196) (lf 66527500509225) (lf 66527500509225)) (lf 3326229))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 138549740404776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1004407181514620964) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 1071961176730878014) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11610988683) (lf 819749693805658147) (lf 11610988683) (lf 11610988683)) (node (lf 94300641436780481776779288) (lf 9372080991117006307372) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 5973385241) (lf 15973638254) (lf 5973385241) (lf 5973385241)) (node (lf 1135043461982748884) (lf 134156257230956) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10268876937) (lf 1116999922857476160) (lf 10268876937) (lf 10268876937)) (node (lf 175926223028284) (lf 9298059833138968330294) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891)) (lf 139104664527037)) (node (node (lf 57728185999399) (lf 109961363914776) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 9298086866831360507980) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 8707628904894762926116) (lf 136905372803241) (lf 136905372803241)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 131954281685164) (lf 9150593959243499175976) (lf 131954281685164) (lf 131954281685164)) (node (lf 1080987069898670280) (lf 122607895969848) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1974385) (lf 103366441533496) (lf 1974385) (lf 1974385))) (node (node (lf 18253709320) (lf 13087801408) (lf 18253709320) (lf 18253709320)) (node (lf 1116998273120665752) (lf 131954281152576) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16711884953) (lf 855780695350951944) (lf 16711884953) (lf 16711884953)) (lf 9372063017957968363702)) (node (node (lf 19193348118) (lf 1144024269602144328) (lf 19193348118) (lf 19193348118)) (node (lf 46734412161093) (lf 9372026953419035902006) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 11141234726) (lf 6778560549) (lf 6778560549)) (lf 1148555360443547838)) (node (node (lf 101716168319113) (lf 9297978751853001097240) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 9298239990318203011150) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 1098992669294493732) (lf 15906726059) (lf 15906726059)) (lf 3227961))) (node (node (node (lf 1677795333) (lf 3473785) (lf 1677795333) (lf 1677795333)) (node (lf 105015777091763) (lf 139649520484396) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704470204565) (lf 950362887816708152) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 107764756545596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1243039678253408260) (lf 16107462768) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 173727132655660) (lf 136353133035596) (lf 173727132655660) (lf 173727132655660)) (node (lf 137453853360330) (lf 127552476479496) (lf 137453853360330) (lf 137453853360330)) (lf 136904835801273)) (node (node (lf 1466531) (lf 1117015865977405536) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 8855365002464456196160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 114361558483000) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 15772000427) (lf 9150503878454858579992) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601103884) (lf 9372081019704308629600) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630630988) (lf 104464745218086) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 9372062965723380514840) (lf 103915728511141) (lf 103915728511141)) (node (lf 183625824460870) (lf 14966718606) (lf 183625824460870) (lf 183625824460870)) (node (lf 9298240007368016167084) (lf 129753781469226) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476770955) (lf 13087473688) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558569) (lf 9150539918246993887276) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728663) (lf 129756331606099) (lf 1728663) (lf 1728663)) (node (lf 139104933028083) (lf 134153572876356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 819738705199775878) (lf 1080963977066709046) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341879) (lf 139654083887216) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 93467883945996) (lf 942183) (lf 942183)) (lf 2072701)) (node (node (lf 127004935774343) (lf 6715389545532692463640) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098123534404) (lf 9150512912042392404040) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108807751456828358694338600) (lf 93468420816916) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473689))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 7449600039) (lf 9150404808059149271080) (lf 7449600039) (lf 7449600039)) (node (lf 123709085573325) (lf 14161313828) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 127557308907624) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13758734477) (lf 954857689941966892) (lf 13758734477) (lf 13758734477)) (node (lf 101717107875993) (lf 113261912113206) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901705) (lf 936825697433911304) (lf 8120901705) (lf 8120901705)) (lf 8121147495)) (node (node (lf 12416393353) (lf 1144019866924638272) (lf 12416393353) (lf 12416393353)) (node (lf 12953575609) (lf 9371864823832450269238) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 127552744914956) (lf 1990819) (lf 1990819)) (lf 1139548161054703804)) (node (node (lf 57727112224777) (lf 123155503644696) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 8855446073854818779212) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052579048063144) (lf 114361021792292) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 1378131176212152338) (lf 9372062974519473537064) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1745107) (lf 122608298623038) (lf 1745107) (lf 1745107)) (node (lf 202317723697256) (lf 936856486981173304) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 3422724115) (lf 13690830915) (lf 3422724115) (lf 3422724115)) (node (lf 16845873323) (lf 112163608428616) (lf 16845873323) (lf 16845873323)) (node (lf 761883) (lf 1098975075229401096) (lf 761883) (lf 761883)) (lf 66528306077753)) (node (node (lf 157234323734550) (lf 1135019269370642508) (lf 157234323734550) (lf 157234323734550)) (node (lf 97926681079912863791333380) (lf 7600959383852160712768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1062942980078141482) (lf 15638241445) (lf 15638241445)) (lf 3162371)) (node (node (lf 128105521225897) (lf 7600923333064909127704) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893197963) (lf 9372081009808703979598) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 130852890460196) (lf 16846250155) (lf 16846250155)) (lf 3244349))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091735) (lf 7822239236948668891180) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 14161477688) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 13960183868) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876933) (lf 16644595832) (lf 10268876933) (lf 10268876933)) (node (lf 16980123837) (lf 123159127523406) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 114358739894284) (lf 6241820749) (lf 6241820749)) (lf 9187586568371679461560)) (node (node (lf 88255274378863047984037892) (lf 1117024662070427760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062952875682791484) (lf 16577847527) (lf 16577847527)) (lf 3293453)) (node (node (lf 33538124898341) (lf 8265069170114444247064) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 950362884595482632) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 129753513033766) (lf 132507057873101) (lf 132507057873101)) (lf 3211591))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 8855392002071987912728) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 950350790235832332) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 1062946280492073002) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015642841239) (lf 9371765739143089799212) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 1044951124644003900) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 107764890763326) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 139101174472877) (lf 123159530176596) (lf 139101174472877) (lf 139101174472877)) (node (lf 2089183) (lf 6272631652368769122316) (lf 2089183) (lf 2089183)) (lf 8389615731)) (node (node (lf 125905424130181) (lf 1144050657881211000) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893181639) (lf 9150593972437638709312) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 127557308629096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457297))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 109962437656616) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 122607358869524) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 1044936280431722552) (lf 1957999) (lf 1957999))) (node (node (lf 909820592747806859) (lf 1135014318682636312) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 66524279136281) (lf 9298167914032467279916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630359) (lf 1827024) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 15973613678) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 900827140743299136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117047) (lf 7822284278442500816950) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (lf 14020088513050675347548)) (node (node (lf 8486322021408760414342) (lf 8264916047727113371672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 9371900862525073948744) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 129752305074196) (lf 128108608430249) (lf 128108608430249)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 166033638277158) (lf 7822320299542938452008) (lf 166033638277158) (lf 166033638277158)) (node (lf 123709085556937) (lf 1071979318001647654) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 15570698344) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13825597578) (lf 1116987276527599660) (lf 13825597578) (lf 13825597578)) (node (lf 136902151184537) (lf 138550679928886) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711885013) (lf 792723703497785352) (lf 16711885013) (lf 16711885013)) (lf 16712130791)) (node (node (lf 221203) (lf 1008916280780783688) (lf 221203) (lf 221203)) (node (lf 869299194305118384) (lf 8855392018564662329398) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 1062939681543258148) (lf 7852597349) (lf 7852597349)) (lf 1720444884832075838)) (node (node (lf 101716705222823) (lf 7379517368183718068248) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 9372062994310682837068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 936852087592419364) (lf 1925227) (lf 1925227)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 112161729380396) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 129756533489772) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 13960151096) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 945853788350218387) (lf 14227767363) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 104466222563498) (lf 136352864600136) (lf 104466222563498) (lf 104466222563498)) (node (lf 1007643) (lf 9002839845076273135624) (lf 1007643) (lf 1007643)) (lf 13872496542763149099064)) (node (node (lf 303139) (lf 1117009266760155220) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 9298059838636526469184) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 13960085646) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 8560081976655523119240) (lf 7600959361861928157208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 42336231399437) (lf 9372062998708729348180) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 114361021808678) (lf 68726792478797) (lf 68726792478797)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 8855446045267516456984) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062963875027697804) (lf 950360685840629772) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104396091565) (lf 936852087995072554) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900812293645844612) (lf 3441023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 14161526846) (lf 1777875) (lf 1777875)) (node (lf 68727597867123) (lf 129755123646526) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 188423) (lf 864791188308672547) (lf 188423) (lf 188423)) (node (lf 4362592311) (lf 139652204838996) (lf 4362592311) (lf 4362592311)) (node (lf 193520556802136) (lf 936838891842076684) (lf 193520556802136) (lf 193520556802136)) (lf 16980599019)) (node (node (lf 1026913085091496068) (lf 6715371531134182948888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 9298239982621621616704) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 15570419816) (lf 66528037642313) (lf 66528037642313)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 1004393987374891044) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 1062952877964492860) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5167489029) (lf 1080971124227833896) (lf 5167489029) (lf 5167489029)) (node (lf 66524279021593) (lf 9372026947921477763116) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 15838576723) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982863572) (lf 130857453863016) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10268893321) (lf 1008913531800387648) (lf 10268893321) (lf 10268893321)) (node (lf 35738356260921) (lf 9298023804341949300790) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990887) (lf 104463000387596) (lf 1990887) (lf 1990887)) (lf 14020088509751603462204)) (node (node (lf 22542605918217) (lf 9371720692151699734552) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9372062992111659581512) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 792727003911766052) (lf 136904835899561) (lf 136904835899561)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607913) (lf 9371864816135868874792) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008921229322191048) (lf 14161362986) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144046262788374734) (lf 1062963873214988338) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 18253709320) (lf 12214362166) (lf 18253709320) (lf 18253709320)) (node (lf 1116998273120780440) (lf 113262583201856) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272217) (lf 91268592222216) (lf 15101272217) (lf 15101272217)) (lf 17114783975)) (node (node (lf 1548429) (lf 1135017070347386952) (lf 1548429) (lf 1548429)) (node (lf 1630403) (lf 9150593966940080570422) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 855775198195466278) (lf 7315693605) (lf 7315693605)) (lf 140204578824383)) (node (node (lf 101716705222821) (lf 8264961083723387158552) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302231115) (lf 9298113889528636407886) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 34638441930791) (lf 131952938975276) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 1826992) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 134152767569976) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243006692703223812) (lf 15033172035) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 137451705614506) (lf 116561923440716) (lf 137451705614506) (lf 137451705614506)) (node (lf 1728715) (lf 107761266884616) (lf 1728715) (lf 1728715)) (lf 136905641238745)) (node (node (lf 1351843) (lf 1144030864524427348) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1441934) (lf 7449944167) (lf 7449944167)) (lf 3178761)) (node (node (lf 1400875) (lf 9298059816646293913624) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 9372026976508780085344) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 8707691956389057855526) (lf 62129722466349) (lf 62129722466349)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 9298239960631389061144) (lf 95119232770189) (lf 95119232770189)) (node (lf 1504262753983479878) (lf 1098994316951322636) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 130307497500845) (lf 1062963872678117418) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2885787659) (lf 774708756306296856) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 9371873825534146887724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 13154017348) (lf 1777815) (lf 1777815)) (node (lf 66528306045013) (lf 9003056050843736145988) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282175639) (lf 918834390481076278) (lf 12282175639) (lf 12282175639)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 123709958062288) (lf 792727002301153292) (lf 123709958062288) (lf 123709958062288)) (lf 2089211)) (node (node (lf 88859811120682653817520134) (lf 9150341748868272947224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 9372081002112122585152) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 792723704303091732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 4228210727) (lf 139649252048936) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125265038) (lf 116012436717604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 12752126014) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758472331) (lf 819749701120606252) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719529) (lf 105565330604086) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 15973736558) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 134156391448686) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 1135014321366990912) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028280) (lf 8265060179407863906358) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 1044949472155336716) (lf 1925315) (lf 1925315)) (lf 139105000128748)) (node (node (lf 57727112241161) (lf 112160387203096) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 9371873843126332932172) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 93469494558756) (lf 132506789159081) (lf 132506789159081)) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 131954281685160) (lf 9298167911833444024360) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898653896) (lf 116011094638652) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 936853188446240824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (node (lf 12819341491) (lf 136352327729216) (lf 12819341491) (lf 12819341491)) (node (lf 9150593986187708924056) (lf 114361021562888) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 2039929)) (node (node (lf 157234323734550) (lf 1008918479804039244) (lf 157234323734550) (lf 157234323734550)) (node (lf 55531042086981) (lf 9298276005921082507318) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 96768432914474) (lf 15906709733) (lf 15906709733)) (lf 1148555359906676926)) (node (node (lf 128105521160357) (lf 9371765728147973521432) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 9372026966613175435342) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 13959987236) (lf 16846282987) (lf 16846282987)) (lf 3277113))) (node (node (node (lf 2751668233) (lf 3506553) (lf 2751668233) (lf 2751668233)) (node (lf 101717107957927) (lf 7379517379178834346028) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 1004407182856798264) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1085498367919390896) (lf 1044949475376562236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876947) (lf 16107044931) (lf 10268876947) (lf 10268876947)) (node (lf 173731159187500) (lf 138552156323916) (lf 173731159187500) (lf 173731159187500)) (node (lf 6510321749) (lf 129751499767816) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933528)) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 9150512907644345892928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1071957875914293304) (lf 16577798375) (lf 16577798375)) (lf 3391755)) (node (node (lf 129204227498123) (lf 9298077831044803428376) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912724082885) (lf 9372081028500401651824) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630956) (lf 107763280150566) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 9372080980121890029592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1504262753983479878) (lf 116011228577854) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 8855504637150434525356) (lf 130853293113386) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624254603) (lf 878301993096364056) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558553) (lf 9298113870836938735660) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827015) (lf 129756533751916) (lf 1827015) (lf 1827015)) (node (lf 136905641320661) (lf 1062977069367787624) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1253401) (lf 1080963973643788342) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 138555109113976) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 846773496364630028) (lf 942187) (lf 942187)) (lf 68727732084845)) (node (node (lf 127005875298439) (lf 7379472332187444281368) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101460469257547055112) (lf 9298086864632337252424) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803303) (lf 11812372500) (lf 136905372803303) (lf 136905372803303)) (lf 3490073))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 166030416887846) (lf 9297978760649094119464) (lf 166030416887846) (lf 166030416887846)) (node (lf 132505178595533) (lf 14966620196) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 129756332163180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891447050372) (lf 954870334929666092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297257) (lf 116560447045686) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973286937) (lf 9002641686692668473352) (lf 5973286937) (lf 5973286937)) (lf 8121147447)) (node (node (lf 14563877001) (lf 1144021520621748288) (lf 14563877001) (lf 14563877001)) (node (lf 12953575601) (lf 7822347328837284118582) (lf 12953575601) (lf 12953575601)) (node (lf 1597603) (lf 9003074034455920082956) (lf 1597603) (lf 1597603)) (lf 139104597409980)) (node (node (lf 57728185999369) (lf 131951596797976) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 9298167931624653324364) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 1044931881579905060) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158002606098) (lf 9372080988917983051816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728707) (lf 116011631509572) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 107764488110136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422773267) (lf 13691805772) (lf 3422773267) (lf 3422773267)) (node (lf 12819259563) (lf 113263120072776) (lf 12819259563) (lf 12819259563)) (node (lf 680011) (lf 11812274184) (lf 680011) (lf 680011)) (lf 13872496543863466164312)) (node (node (lf 1581209) (lf 1144026468625399884) (lf 1581209) (lf 1581209)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 11409670186) (lf 16443613413) (lf 16443613413)) (lf 3195139)) (node (node (lf 128104984289417) (lf 7822284261949826400280) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772246155) (lf 9150593983432754987092) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 134151425392676) (lf 15772246187) (lf 15772246187)) (lf 3277117))) (node (node (node (lf 79791760605869319544422404) (lf 3391869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802505339063) (lf 8264961094718503436332) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 14966784056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 127555966140476) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295441557) (lf 16912449571) (lf 14295441557) (lf 14295441557)) (node (lf 1548461) (lf 131955220676686) (lf 1548461) (lf 1548461)) (node (lf 8389369941) (lf 9530605580) (lf 8389369941) (lf 8389369941)) (lf 1121531562716496056)) (node (node (lf 10773348921001831055364) (lf 1135039060579942512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 8855392024062220468288) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 12617629756) (lf 16040911047) (lf 16040911047)) (lf 3326221)) (node (node (lf 24741897609229) (lf 9150512885654113337368) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1044957718224109576) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 130853024677926) (lf 132507057873069) (lf 132507057873069)) (lf 3293511))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 33538124849165) (lf 9150539907251877609496) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 116010289037324) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 11812552746) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322675) (lf 7822320301741961707564) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 1098994320172548156) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1062963874020294718) (lf 16846315699) (lf 16846315699))) (node (node (lf 204823) (lf 17046986878) (lf 204823) (lf 204823)) (node (lf 16980123837) (lf 131955623329876) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 792723703766220812) (lf 1843297) (lf 1843297)) (lf 8389615723)) (node (node (lf 774711505958748292) (lf 1144052854756982908) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503794375) (lf 9298167925027583557696) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 129756331884652) (lf 1908841) (lf 1908841)) (lf 3490065))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 112161460944936) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 950362885400789012) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574827) (lf 1098979475960266808) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 35737953443865) (lf 9371954890327439704108) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023575) (lf 1062977069569114216) (lf 2023575) (lf 2023575)) (node (lf 139104664461525) (lf 16376266868) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028832560988168) (lf 918841539252813888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325175) (lf 8265006136212335362102) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 936852085981806604) (lf 1876163) (lf 1876163)) (lf 14020088513050675347516)) (node (node (lf 1035927981061849222) (lf 8855211858086892765208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 9298167929425630068808) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 134150351650836) (lf 136905372803301) (lf 136905372803301)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766697) (lf 8265042157312772997160) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178579145) (lf 14161330214) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 15839133804) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13825597574) (lf 1116999921515298860) (lf 13825597574) (lf 13825597574)) (node (lf 136901614182553) (lf 139650191573046) (lf 136901614182553) (lf 136901614182553)) (node (lf 14564368537) (lf 90169080578056) (lf 14564368537) (lf 14564368537)) (lf 16712130743)) (node (node (lf 221195) (lf 1080973874818842696) (lf 221195) (lf 221195)) (node (lf 565315) (lf 9298113876334496874550) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 11007016996) (lf 7047258181) (lf 7047258181)) (lf 1720444884563640382)) (node (node (lf 97318121824393) (lf 7527091320773662916632) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 9372081008709192351820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 8707709969688055742500) (lf 7449976939) (lf 7449976939)) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 113261241024556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 129757338796140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 127555697705016) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 137451705696434) (lf 138551887888456) (lf 137451705696434) (lf 137451705696434)) (node (lf 12765696388744587329562) (lf 101164197019656) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 136905775554793)) (node (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9371846814931498893376) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 129754184401004) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 8560118005452542083208) (lf 7822320290746845429784) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 9372081013107238862932) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 1044931881714122790) (lf 68727060930661) (lf 68727060930661)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 9150593950447406153752) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 950362884863918092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 8707709972986590625834) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900812294652502150) (lf 3473791) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 14966833214) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 130854635290686) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 450583) (lf 864791194952532022) (lf 450583) (lf 450583)) (node (lf 4362592311) (lf 131956428636256) (lf 4362592311) (lf 4362592311)) (node (lf 23623114844) (lf 8707601870102859120652) (lf 23623114844) (lf 23623114844)) (lf 2072827)) (node (node (lf 1026915284114751620) (lf 7084306412609045069848) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 9372026958916594040896) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 15838855276) (lf 66528037642281) (lf 66528037642281)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 131952670539816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 116010289233956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 12617908284) (lf 8523751535) (lf 8523751535))) (node (node (lf 5167751181) (lf 1144021519011135528) (lf 5167751181) (lf 5167751181)) (node (lf 11511308769138242404392) (lf 9298276000423524368428) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385289) (lf 15839420524) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498644) (lf 134155988795496) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12416393367) (lf 1080971125838446656) (lf 12416393367) (lf 12416393367)) (node (lf 1441187619047702584) (lf 9371810780636921724982) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 936856484028383244) (lf 1892547) (lf 1892547)) (lf 139105067245805)) (node (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013061) (lf 9372081006510169096264) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 6936741473815424745508) (lf 128108474212521) (lf 128108474212521)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 105564995944616) (lf 9298086847040151207976) (lf 105564995944616) (lf 105564995944616)) (node (lf 1080978823360118984) (lf 14966669354) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144046262788341966) (lf 13960101938) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2228236) (lf 13087719478) (lf 2228236) (lf 2228236)) (node (lf 1116994424628641944) (lf 116561118134336) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16711885001) (lf 93467615510536) (lf 16711885001) (lf 16711885001)) (lf 17114783927)) (node (node (lf 12617678988) (lf 1144024264971190307) (lf 12617678988) (lf 12617678988)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 114360350523430) (lf 7852564549) (lf 7852564549)) (lf 140204310388927)) (node (node (lf 97318121808009) (lf 8855256894083166552088) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181279307) (lf 9371900865823608832078) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 1044949473765949476) (lf 16846266603) (lf 16846266603)) (lf 3178809))) (node (node (node (lf 1677795335) (lf 3424633) (lf 1677795335) (lf 1677795335)) (node (lf 93696104730989123407855638) (lf 136350985551916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 950362887414054962) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 104466221613116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243039678253408274) (lf 15033983072) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1548349) (lf 123158993305676) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 13959757832) (lf 2056403) (lf 2056403)) (lf 136905641238713)) (node (node (lf 1368227) (lf 1144030866671910996) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 9298077853035035983936) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 1071954577379409970) (lf 7047274567) (lf 7047274567)) (lf 3211529)) (node (node (lf 10994736873683535806474) (lf 9371846792941266337816) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124504285601153036) (lf 9298276029010826690656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792429645) (lf 101166210285606) (lf 68726792429645) (lf 68726792429645)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 9372026936926361485336) (lf 130303739125925) (lf 130303739125925)) (node (lf 183623744045126) (lf 14161117196) (lf 183623744045126) (lf 183623744045126)) (node (lf 139104127393965) (lf 13960036394) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9814001136677395988491) (lf 878296495538143256) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 14161576004) (lf 1728711) (lf 1728711)) (node (lf 68727329300565) (lf 129755526299716) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282159251) (lf 918841538581725238) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 136355548954736) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 6936741460621285212172) (lf 876645) (lf 876645)) (lf 2056435)) (node (node (lf 100616656707719) (lf 9297915701458217795608) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 9150503904843137646664) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 7231862348601457147924) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 7449436199) (lf 7084369471799921393704) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092016033906830) (lf 122609506484260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834702) (lf 114362364067908) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11610988677) (lf 878301994438541356) (lf 11610988677) (lf 11610988677)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 16376291444) (lf 8120967257) (lf 8120967257)) (lf 8121147507)) (node (node (lf 14563877013) (lf 1144019866924613667) (lf 14563877013) (lf 14563877013)) (node (lf 175926223011896) (lf 9150503894947532996662) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 1062963870664851468) (lf 1925283) (lf 1925283)) (lf 139105000128700)) (node (node (lf 31338833158153) (lf 113259898847256) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 9298113888429124780108) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 828759099465728036) (lf 136904835670185) (lf 136904835670185)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 1080969475564863656) (lf 9371954888128416448552) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 696403) (lf 122608164405308) (lf 696403) (lf 696403)) (node (lf 202317723713644) (lf 9002866893062316474424) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1543675923) (lf 13690830883) (lf 1543675923) (lf 1543675923)) (node (lf 16845889725) (lf 138551351017536) (lf 16845889725) (lf 16845889725)) (node (lf 761931) (lf 1044931879700856840) (lf 761931) (lf 761931)) (lf 66528440393833)) (node (node (lf 19193643034) (lf 1080976073842098252) (lf 19193643034) (lf 19193643034)) (node (lf 46734412128261) (lf 9372062982216054931510) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 855777397218721834) (lf 16443580645) (lf 16443580645)) (lf 1148553160883421374)) (node (node (lf 128104447385737) (lf 7379562404179991855128) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9298276019115222040654) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 127554355527716) (lf 16040943819) (lf 16040943819)) (lf 3178813))) (node (node (node (lf 4899151881) (lf 3539321) (lf 4899151881) (lf 4899151881)) (node (lf 101717107957911) (lf 7527091331768779194412) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 1062965522885083192) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367650955440) (lf 1062963873886076988) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 139651667968076) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 130851011411976) (lf 6510321741) (lf 6510321741)) (lf 1121531563521933496)) (node (node (lf 10773096719422698307588) (lf 1135030264486920288) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670170696942895236) (lf 9298086860234290741312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1098979473678565432) (lf 15638257863) (lf 15638257863)) (lf 3178765)) (node (node (lf 1053936882281627786) (lf 9371864807339775852568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323595) (lf 9372081032898448162936) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 13960003622) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 94569274638376) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967755) (lf 1728654) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 134151828045866) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 918841536568459288) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 9371900847131911159852) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 134154580263028) (lf 2023647) (lf 2023647)) (node (lf 139104664576213) (lf 15570960488) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 1040447) (lf 139654620758136) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 114361021595660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 68727732084797)) (node (node (lf 819747502366670982) (lf 7527046284777389129752) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527523827993837576) (lf 9371873840927309676616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404841) (lf 103364025614356) (lf 132506789404841) (lf 132506789404841)) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 1360147564766511142) (lf 9371765736944066543656) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 123709085573321) (lf 122607359016998) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 130855843790958) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9597698182) (lf 1008900885470511148) (lf 9597698182) (lf 9597698182)) (node (lf 136901614297241) (lf 123157516910646) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901657) (lf 76974940848136) (lf 8120901657) (lf 8120901657)) (lf 8523800631)) (node (node (lf 14564139161) (lf 918844280247222307) (lf 14564139161) (lf 14564139161)) (node (lf 12953559225) (lf 9150512902146787754038) (lf 12953559225) (lf 12953559225)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 2089087)) (node (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 9371954907919625748556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 1062946280089419812) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 1378164161560985618) (lf 100067101294636) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1990867) (lf 14161674416) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 1062963873617641528) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 16845889715) (lf 116561655005256) (lf 16845889715) (lf 16845889715)) (node (lf 679963) (lf 6936804508817045258248) (lf 679963) (lf 679963)) (lf 13872496543863466164280)) (node (node (lf 1843353) (lf 1135020368882270286) (lf 1843353) (lf 1843353)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 97868347195442) (lf 15906676933) (lf 15906676933)) (lf 3227907)) (node (node (lf 128105521160329) (lf 8265006119719660945432) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634004080183119200394) (lf 9371954912317672259668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 93469628776486) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 101717107859607) (lf 8855256905078282829868) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 950367286131720252) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 129754989428796) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235077) (lf 16912769148) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091053) (lf 136353267253326) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 6051198665889813790732) (lf 8389369933) (lf 8389369933)) (lf 1121530463204868280)) (node (node (lf 10773348923200854310916) (lf 1144046259834699888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912811079) (lf 9150539929242110165056) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 114361961136190) (lf 16040911015) (lf 16040911015)) (lf 3375377)) (node (node (lf 59926403964965) (lf 9298086838244058185752) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 1062965519663857672) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 134151559610406) (lf 139104127639757) (lf 139104127639757)) (lf 3375433))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 9298113859841822457880) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062963875027697860) (lf 122607358803980) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823917) (lf 936849888971784234) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 756688309476966532) (lf 3383707) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015642742935) (lf 9298059827641410191404) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 14161510460) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 13960200254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 17046683715) (lf 3691192343) (lf 3691192343)) (node (lf 16980091053) (lf 136353669906516) (lf 16980091053) (lf 16980091053)) (node (lf 193520556802136) (lf 6936714439023520940044) (lf 193520556802136) (lf 193520556802136)) (lf 17114833147)) (node (node (lf 1026915284316102818) (lf 1144052856904466556) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512007) (lf 9371954901322555981888) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 130855843512430) (lf 66528037642343) (lf 66528037642343)) (lf 3522833))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 113260972589096) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 1062965520469164052) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 12349472824) (lf 7584211051) (lf 7584211051))) (node (node (lf 5167489035) (lf 11275624488) (lf 5167489035) (lf 5167489035)) (node (lf 66524816023593) (lf 9150666019036560490540) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798002143725928598) (lf 15570985064) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040563618513108) (lf 9003074085033454960744) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893333) (lf 954868685058244672) (lf 10268893333) (lf 10268893333)) (node (lf 139650863194294) (lf 8855301946572114755638) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876131) (lf 8707709956493916209164) (lf 1876131) (lf 1876131)) (lf 14020088513050675216444)) (node (node (lf 1384489) (lf 9150359763266782461976) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 9298239987019668127816) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 792724804888477732) (lf 132506789388457) (lf 132506789388457)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833321) (lf 8265060171711282511912) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353741) (lf 122607359049770) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374758) (lf 15973351534) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113259295359110) (lf 12214255651) (lf 113259295359110) (lf 113259295359110)) (node (lf 864792845495894168) (lf 109964048269376) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 792724803009429512) (lf 15101272265) (lf 15101272265)) (lf 17114783987)) (node (node (lf 1220749) (lf 1117002671837872200) (lf 1220749) (lf 1220749)) (node (lf 581699) (lf 9371900852629469298742) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 765703205647892518) (lf 7047258149) (lf 7047258149)) (lf 14093884496544902529086)) (node (node (lf 128104984289447) (lf 7600878297068635340824) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 8855392031758801862734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 103365099356196) (lf 7315742763) (lf 7315742763)) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 134154580000884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 129754720993336) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46730922074131) (lf 15033172003) (lf 46730922074131) (lf 46730922074131)) (node (lf 137451705696426) (lf 139651399532616) (lf 137451705696426) (lf 137451705696426)) (node (lf 1827019) (lf 103363220307976) (lf 1827019) (lf 1827019)) (lf 136905775554745)) (node (node (lf 352291) (lf 1135023665269669972) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 8265060184905422045248) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 130853696028782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)) (node (node (lf 8560118009301034123400) (lf 8265042148516679974936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124504285601153092) (lf 9150666047623862812768) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 11812519974) (lf 68727060930637) (lf 68727060930637)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 9298167903037351002136) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 950367282910494732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104127590605) (lf 103365502009386) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 900812294652502148) (lf 3506559) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 9076653869361651925142) (lf 8265069181109560524844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 116012436979780) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 134153170223166) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893331) (lf 864791188510081078) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (node (lf 23623114840) (lf 90169349013516) (lf 23623114840) (lf 23623114840)) (lf 17114816755)) (node (node (lf 1368103) (lf 7822176175558769311768) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9298276011418640646208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 15973073006) (lf 62129453998121) (lf 62129453998121)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 136350717116456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 122607359000612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 114361961414718) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11511308765289750265880) (lf 9372062976718496792620) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901717) (lf 15839518828) (lf 8120901717) (lf 8120901717)) (node (lf 1135041812513980628) (lf 130857722298476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 101715094462601) (lf 1116998271643877440) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 9150485880549023481910) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 8707745985290935238668) (lf 1892515) (lf 1892515)) (lf 139105067245757)) (node (node (lf 31338833174537) (lf 105563317338136) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 9150512914241415659596) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 936842191987621924) (lf 136905372803273) (lf 136905372803273)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131953275011240) (lf 8265096200508301541416) (lf 131953275011240) (lf 131953275011240)) (node (lf 1080987069898670284) (lf 116010826203192) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144045712696983758) (lf 134152364916786) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2228232) (lf 12886237248) (lf 2228232) (lf 2228232)) (node (lf 9150449853405433495704) (lf 123158187999296) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14564270233) (lf 846773496096194568) (lf 14564270233) (lf 14564270233)) (lf 16577781943)) (node (node (lf 4228079639) (lf 1144024267454660680) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1071947980309643302) (lf 7852564517) (lf 7852564517)) (lf 1148555360443678942)) (node (node (lf 128104984289445) (lf 9150404799263056248856) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996939) (lf 9371954909019137376334) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 1062963872275464228) (lf 15906726091) (lf 15906726091)) (lf 3211577))) (node (node (node (lf 4899020807) (lf 3449251) (lf 4899020807) (lf 4899020807)) (node (lf 93696104730989123407757334) (lf 138550008840236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 14161428530) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 936856487249608764) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1243039678052057092) (lf 16107044899) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311917) (lf 131955086458956) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 8707908112678497615880) (lf 2056395) (lf 2056395)) (lf 136905641107641)) (node (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 7822347334334842257472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 11946541106) (lf 7047274535) (lf 7047274535)) (lf 3293449)) (node (node (lf 11611234443) (lf 8265060162915189489688) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 9372063005305799114848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 103365233573926) (lf 68726792233005) (lf 68726792233005)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 9298275989428408090648) (lf 130303739125901) (lf 130303739125901)) (node (lf 183625824460874) (lf 14966423564) (lf 183625824460874) (lf 183625824460874)) (node (lf 9298240007368016167116) (lf 127554758180906) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 14966882372) (lf 2023635) (lf 2023635)) (node (lf 13724918087124272316500) (lf 130855037943876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 1080963973643681827) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 876647) (lf 8707628891700623392780) (lf 876647) (lf 876647)) (lf 2056427)) (node (node (lf 127005875314855) (lf 94568200896536) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 7822347338732888768584) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 792724803814735892) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 7449600043) (lf 8264961092519480180776) (lf 7449600043) (lf 7449600043)) (node (lf 114912858317001) (lf 1071979317867429924) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 13154779204) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472325) (lf 918841537910636588) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184567) (lf 112162400469046) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 16376389748) (lf 6510288921) (lf 6510288921)) (lf 8523817079)) (node (node (lf 101715094446217) (lf 1144019869408149568) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 9298077847537477845046) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 13959790604) (lf 1990851) (lf 1990851)) (lf 139105000063164)) (node (node (lf 57728185999397) (lf 116558433779736) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 9371900864724097204300) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 846773497975242788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 9298275998224501112872) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 116011228856382) (lf 679955) (lf 679955)) (node (lf 202317723713640) (lf 104465953177656) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1812111379) (lf 13691543628) (lf 1812111379) (lf 1812111379)) (node (lf 12685041835) (lf 139650862661696) (lf 12685041835) (lf 12685041835)) (node (lf 1007709) (lf 1062946278210371592) (lf 1007709) (lf 1007709)) (lf 66528440295481)) (node (node (lf 19193643030) (lf 1117004870861127756) (lf 19193643030) (lf 19193643030)) (node (lf 97926090784102505085681668) (lf 9372080996614564446262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 114360618958890) (lf 15638241477) (lf 15638241477)) (lf 9408965512754617893054)) (node (node (lf 101716705222793) (lf 7527136356769936703512) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772278987) (lf 9372062995410194464846) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 129753378816036) (lf 16040943787) (lf 16040943787)) (lf 3195197))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 105015777091751) (lf 7600878308063751618604) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109332) (lf 1071979319209607224) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1085497268139327664) (lf 1098992670905106492) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295408787) (lf 16644333688) (lf 14295408787) (lf 14295408787)) (node (lf 1581245) (lf 116562057658446) (lf 1581245) (lf 1581245)) (node (lf 8389402717) (lf 134149546344456) (lf 8389402717) (lf 8389402717)) (lf 1121531563521802424)) (node (node (lf 10773348923201055662114) (lf 1144037463741677664) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8412670172895966150788) (lf 9371873836529263165504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 12349194296) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 1417261) (lf 7822347312344609701912) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 122607358771208) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091627) (lf 127554489745446) (lf 139104396091627) (lf 139104396091627)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 100066832859176) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300559) (lf 1826958) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298226494919463764140) (lf 855785096081817656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 1008913529116033048) (lf 13624270987) (lf 13624270987)) (node (lf 31339772715033) (lf 8855446056262632734764) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 1704019) (lf 1826967) (lf 1826967)) (node (lf 139104933028069) (lf 1099008065410072684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 1135007172595253302) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575607) (lf 139654889193596) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1062946278478807052) (lf 1892581) (lf 1892581)) (lf 68727329366077)) (node (node (lf 1035927981128999074) (lf 7600833261072361553944) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12101532535098123534344) (lf 9150539933640156676168) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835915977) (lf 104463537258516) (lf 136904835915977) (lf 136904835915977)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 166033638113318) (lf 7600923341861002149928) (lf 166033638113318) (lf 166033638113318)) (node (lf 132505178595529) (lf 950362886608748582) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 134154378674292) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113259295359110) (lf 1008913530458210348) (lf 113259295359110) (lf 113259295359110)) (node (lf 106115288604825) (lf 131953610063926) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 96766553817096) (lf 15101272277) (lf 15101272277)) (lf 16712130803)) (node (node (lf 119309428007049) (lf 918844288233209928) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559217) (lf 9298086854736732602422) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069)) (lf 1720444884832141422)) (node (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 9298239989218691383372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579047833768) (lf 11812503588) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 14966980784) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 1071971072872398904) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (node (lf 16845889707) (lf 123158724870216) (lf 16845889707) (lf 16845889707)) (node (lf 1007691) (lf 8560117987306438590472) (lf 1007691) (lf 1007691)) (lf 13872496543863466033208)) (node (node (lf 1843393) (lf 1008922877850550356) (lf 1843393) (lf 1843393)) (node (lf 117111747322053) (lf 8855337980866691924032) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 101166882078776) (lf 15906676901) (lf 15906676901)) (lf 3260675)) (node (node (lf 6789194545579406164104) (lf 9150449835259330035736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9372026969911710318676) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 828759099599945766) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 110511187370119) (lf 3441021) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669479) (lf 9150404810258172526636) (lf 135802102669479) (lf 135802102669479)) (node (lf 974937) (lf 116012436914236) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 130854501072956) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 16912449603) (lf 14295408773) (lf 14295408773)) (node (lf 2072765) (lf 138552290541646) (lf 2072765) (lf 2072765)) (node (lf 1843423) (lf 7231790286609372577804) (lf 1843423) (lf 1843423)) (lf 2056315)) (node (node (lf 95119098552453) (lf 1135043458626453624) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302181895) (lf 9298113881832055013440) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 1071961174449176638) (lf 16577781927) (lf 16577781927)) (lf 3408145)) (node (node (lf 33538124898317) (lf 9371873814539030609944) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 14161084424) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 846773498377895978) (lf 139104127639725) (lf 139104127639725)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p35267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a82ec45f08b2040282dc483073d416636286f6a0af1c048005055888e144a811c5a5204614f281fc2f9207d414e2428120a0a301d409050238bee1c2c399450989661422419c7df0fce221c41a879f1066408c0a9504f8a0e041441b81530f531fac3d447c990de1f22826c123209720bc824c86f0f2d411e2f38eb0a08b1b0c35f853ca0871c34820c2ff0e693f467e8815290f721f443d8728a07f1c3439a503d8fbe1f9c44388350f3e20cc0a9903b89b2142a7e6cfcd110940e631f842ca02f405c3cf50378e221c3c29e503588ba1c3c343500f8f4e403c198503388b211da818c35f08e540be3f38fd502a940b62a98618a05711642395029906a20ca813cee30245023e1c384a6811b0234004808e9fb716947ed502585360cca811c4810a1540862c282970df5407e03a839aa03b1b0428186990d3e1c1c3a7901b8c6e18ec29e50198c5a1d0a80bc88710554056443879f110a3f927f4c4b108aa3fa2809cecd065e4046419900f906a1f9a7f5c4cd0b5e1bea40dcfeb103540363808ecd2002402e4159009910e2212803c70d200b182439b50038d7a0c3c3a050018d7a0c6c3a04fff8e82221444387df065d3ff618a84f71f963fb443d847f10fa3fee416850a9ff303e407980229fef16bc7fac38307893fce43e887a9fe30e843ffc81b10fa1ffa7f7c455095611a477d8ecc9fdb1c047e5874110f63fae43e88889fd311a40918fe7903621f43ca4fe59dda054a7f1c7130d823f8628183210ea13f7e2b8874e9fbb1c9c2858ef79dee21ea7edc6c10a06166c29e87110c6e1d3a7ecc4590d46174c29e4fd78d321a7c29e4fd5906a1e9a7e9c833106a21ca7e8c32f1f9f1e7c7e6c8870fbd3f2e38087269f93130c37b4fc786f60e6a0bcc03902f13f1626084749f870d7c23a4fc18132212a2c0c5810afe129a7dfc5d70c8d3ef638986cd0ea13c0e0b685811e053eee29a852900b606827dcc8730f3720d43cd4fb78aa616e27dac5530c353db62bb8f6c9f6715c40f24fb1801202ea7d7c4cd094d3eb62e68f909f5719a42a98577038e16e27d4c4d10d821be27d3c171050215dc0e3819e9f4b172c1174fa38aee071c7ac4fa180be129a789c48f09223c4a3edc8550fb53e7e2b886469f3b02740fa4f9b826604027ccc1710cfe09927cbc1710d0a09923fac8290fe93e563da87aa82fb058c0be4f9382e2148c13247ad8f5a219c3ec82f29f230ff42784f8f870a0f127c6c3fb09e13e2e2b785989f1315cc29e4f87866e094a7c2c38700453e0e04980ae9f030d14231835a9eff05c400a82649efb058c2a781769ef71eb443387d905e13de632886169eef19442dc4f758982129a7b9c5550b753dc60188f6f82c6151c0be4f0380ce068a37ec04b1e051bd637a84910df9211643388449edb01840d24f6b8e96191a3acc759000d1d6e3ad80068f171e2c43387d886ef0d2420283769ed30d142a6846306b93ae60b58eb88f8b21dc3e2479d824a1da63b4879c9ecf13bc205418b82d615640c54f658abe3d8e0b5818a9ec3018c2534f5f86920dda7aec5710b753d6e3f9886590aa21927acc061034121462b1818782d6061a3b2c76510a11ed643b87b48c43024c1f2862103d93d5e0b5804d0aca062a7aac6171ea717347a8c5cf09e13d3e29e8023033614f401186cf1e9b045c149418d82d6158c33f818d001a09927a5c67f0d511ef63db88790f793d060de816b1e96062428f85211e813d2e004800b034214a40fa4f498ba207d212cc0d904b13d1e0b5818c9e8b0d24026856506e51e3e1a4804d0aca0dd23b1c7630f1d3d0e0b58559030d1eee43b87ba9e83068400981f49e7f124c1494f3d86920ddc0118f3b87aa102a3bcc8290ef13ce626084769e6f1ddc3f8c8670fe106160b581849e6b05ac026856503113cce4268f3190ce1eb23bac775015d212e2eb81f48c4317d43dd88771095187630e85210c413cbe3be8f2d910e1e7a062c55d0e65030e061801301893cae33f86ac93170a9c14e82a913153c967928eac9e53162c74d4f27937a01d45714f259d62194c7594f238b6e073c2a9822e9e4312342458f1f814213c278ec48d09163c6e04f84f09e331adc3708f1786663c56436886f0fc53c4e27f85110e9e13bc216480390be200a2e0c019001215841ba45bf8b82147c2df4f1189fe116425f84a69e1f13fc21c83d1085d3c361d983a5094d3c2e2eb86489e1317640fa4f078ba61912782c2e9078f1c5c38a853c87830f1c24783c09e070d24238856106ed3c060b585650319174e2ea85d309e13bfe1eb84f10ba610d277ec4cf02813bee4168ef990fa206a77bc87d10590fa61e583e89deb05ac0b681e49de7140c25388158e9213c23b3c76710293bc62638eef89fe10f42894eed890e1d02775c7130ea53ba627f84430a253b9e1e884068c9b14ac29886850c921d5a325c64d0a52192a772c4bd020a0aa40ab81251dc71e7c44387929dc31d0476fc7a7106a223a76ec1f50bb2176c2784edb8b8e17ca76cc5550b6d3b5e2fe860f0a793b562ff86110a793b4e04283c29da312f415186de9d9f0c347624ecd89563b2e279850a9d9313d42864ec7937a2b4c14d8ac09d8b04340a94ec389ea0fa2760c4b70a1d3afe27a8507896e141a75ec09b09e13aee29a85211d7301240c64eb781be099275ac16302f1) (ReplayFast.packedGroup 6 0x44e28a7c3d50811453608382a30249452e1bd8414a29301041b8505b8b16416a8a3c55b0c3145161e984f0822b045c08a51438e8a4506447913f9faa055a89ec4c90a2544ee3808722a27313cc34891379d9a3bec23251359e5a0542899c3e71013202440e51318e9e10742784ffb88ce3be47fd47678ece2182897c6b7225b1c043a0512b8d9a3d32894c5e70ca9449e2c286f8a24b15841b95085a10a1192358c3d108591aae35885230d554206258869109f611a47f48ef9090e4202891c3cb082944862a38eb4a23f142c77d8468a23b174c324511b8e0e1d4a88cc6cd0ea1445e2ab83729fcf3f9c0904f4d832a3d321ccc3990db544163488ed0a1ef42ec0924f01809a3c0285dd0491fdd0e662418398a073162c3714fef905e143a7ecc63f1e7b1c1c3a74f23a1ee1d3a77fc3cb08253b760258372910f18b418c87448f9b1d643e6487d87ea13c243cc70120c921de3ae877690df0e0c1de486d853e4412433c03d008211d242fc05d094d21561b4902a90a7156c2ae86f309420ef208ac115004521260258f3c907f1a6c7ec483d9e4616fa239c45908e518862a486208c9b1a0c326483b82de3b7241cc6bd217520d62798fee9053140477f4259887e40e20bcc55102f105a60b4825884b705a412d425d82d209720f6c16703d90d661a2835886b70d141ad4357868a0d5a1aec34506b905de0b1817688d31154234446588aa11920bdc16302f505d60b181748f0b20d43c2475d90ce1d723e8c8670fa11fe643c87f88eb721e43ad47ef90f21fba3ebc8790fad202642f88088f07217c3c1448990de1222413c86f10d91dce43e8772812b21f404a480790fa201a272c88709c91efe44387be8fbb1f7442447f78fba1fda1c0c82907011dbe414876e8fa721543e9478d90aa1e32411c87710451d6643b8758904b21dc429451d907a1472411c8390a391fee41f851c8ff320ec28e44e5904a13923b9c82709c91226411848887031fec1c0475f8ff20e0204ac7730129001e3af80068ebb1d7400341938ade05960b2819284eb19fc070827504c940c626090309da31aec7684fdf8a063f7a86ec4d121b93f1622c8fc49ed300dc7b44f6d82da3db27cec16f1f393d660b68f589f8305bc7e051158afa3c2a784c16f1e113bae2818eea86df0d241b7437586920dd2343c45d0d0d038e22f80e2831305ac0c441a382da068a0d2c16d0349144e27f8512834305b40d0419f82da067a0cec16d033911ee22c847a88eb116423a447988b211e21eec34d07b90dc61a4837086e70d241b9442f8a0210ba1c7c34b071d07d60b781f488631404218442d8a0210b2219c501086510d628084348eaf140c3ab474f8a061d3a3a9c5030ea509960b882649d6f05c475b47518a061d423aac5030ea9444e38390aaa11f0c8c84750358d8e40d27d1c16d1f453d061068f409dd3131c77450238dee1bd485686bf2045444605280d0a21f0e14253510d8bce3a82885c1512213138420a5107802a0402882c107220712dc0929101a096141a3cec4b70f3a3b3287fc3d108151e763ce8836a1fb16bc37950fba0fe1b7a87cc03b010d3f7e3658fdea1ef1a9434e901aa1eb17dc83e50f38a020e0c25350f18756129a441c46318cd207e40f8882a0ab13fc82a50ef82260502150c2a10d761b7a03cc4bd055601e42c881251f721b82876c10502a5217628187e30fca21bc42f886d10ba1b8432b86b30c461d3a875d049024943a67e68332a1cf039481950e58fbe0cc2871c70b0e1214f2870c7e3100321bc40050df8c06437a3cbc79710de1f8c19750df8bee14f2442c887110a1d0286ec6c5057a1bea86dc6bb0dc1119e22a846688e711cc81883650c35436603b80d0a1af172c83e50d5854e0cca869c80110de1e023e0c7a50322217c3e08242a1a31964436886f10b511de2618476a19f1b0437b4761800e20a43b0484b82de212a866c105024541de22c9076a1970f5427850c980e60492863c31b1d893ef62818fbca18b06ec6625039870640e2861c8030f31207e41a881e8fd703443c3c7eb0f0d43068248780901b221c40650bf8ae2191285ec07300ee266a85cc6b721713d260b78f48a1770c6485250b98c5a195c3a290b7a012215a23bc45908ed40c622c90309f8711647e150b58fd20cd2859c85f10b942c624984a50ded42be3048732a15b1b0c2cd86f2a157140c3608750a1530c4c19944778d4211da853c7df066542960c8826ea1472234850c85f0f8140be8178330a13f3fcc3f0428d897a0a323d3d0850dbd1e7e18e879f02ae221c3d3882b106a142c44784d70e8142761e884f0a13703d40115099879213c284bc0b70299425627b870120d51e7e3cf888502a6424e2718740851b048c7dc86de85170a2c252828ca0b7416c36d50919dc2054a847c6cd20df140c837508d88aa1a442344fbd864a3ef2845c1531f9f3f3c1995089884a030a843cfcd0661421677c886a9fbb12d427b8fdc9e73116479c508388aa0d44232508190d61b7a83fd00910d120864438821091141f636386cb0a7941ee8088332a0f3138c8005077898a11da83ac6890dbd41ce27f8449098e144a3f4c7eb0fd141c6446881390be204a837c7070ea141b603a8124a0d71d04805d00b0a1541a625c90678b161b82832c31d2031418e22e84f0a0c315dc2dd505f9d7a)) (q (ReplayFast.packedGroup 6 0x435e79688c5862e055a459d0370e9d21b614b82c1242628722f2ca5f10da17949078a69132e133446290d71d820414459908f247f46d454e48b39056402479688b32429435e26690d7020a423c91f50d7820a3b3445990d7236a2a0a459c82f104e20ac79688bf0d1222ca462c305091a122c760882b118a22e4386831f246713c417388bd8bb602840fa45e594d2483c43684cd072222f491989a1135226ac4d38ecd0d221c042f25233a41e21b42668a6d2466299a2f2c5e5105922e645c8a7ea4673b34416882b1e5a29bc3489232917b297c389849106421d5c17b82e70bae3c840fa486d90da29a245ac7cb0f923f54449c88b20f121b652f886d112622f490788b5132d22ee0228f46916b297c45a88bb14cd46f635b86de917722ec7608831216620b477c84f308d2039492083050e1a0c7c17382e5029a098404c91bd0d5a14840fa51bd860a1b1439b91bd0df54906760882d1df213cc23480e5060a1c3418f82e7029a1ce404c8f48916b297c18286891d8220c485988b514da041491fd1b514e148f62d185ad0a7922ee760882b1176297290aca9d20f229e28dac6b70f3d435e41588bba0123cb483c8a70917340247969079155d22d637a91bd0e75224e45e8a69116a224c44a9236916b485445a88bb117248da45ac3050e0e1cdc2ef8ecd105620bc4188f2d104e42cc8da88b3a11e04144628ed1116622d486b923b8612055a462c8c5118648de19090d7917e0c1438387370ab641bc86b8752a36b46d48ea52158d1222fe38383050e6922f69078339068222f445f89a3154a04148218689242a29ec15982b7143a48ac5505215863638ca45fc29720861a2445f89a1153a3b04415882f020a3cb48049049024a41e40398a790566287245fc9971d9a20bc41388bf05660adc50e922314d922fe279829724262874160921514d922f619e8339241e1c1c83787530d961b1c91b88bf117a1cdc39a855b2473172c29e5237867241bc35987072226423c19e87350d1248dc4d08a7915323b047e98ed0a46f0a5c766882f104e1b7c536486d90da299a91ac8791539482603982ab220521b65378a5f241e48244cb8a691d9a20ac416882f1e5a209c4368a5d24661a24348905914d948ce0828391243f487c0a8486d89f621b48069105143a29c453685b523a948c63fd87f506b148be38982e4a45b3fcc90c522b80e6488c15588730f360492914c0b30299489e38086b70e461b6c329873ea44b3b3441788270dbe121c3ce522385561634371522180e6033a3bac7590ee946de8db8416a43f138c2f2521d8196486e052814ca433179c39184e302a1485e27083ec8bcb3fcc77c84fb08ca11a43938723006e0bc42f385e50fb21fc41ac4fad87a610247d68406a41f483c4d084b71529483e25884ab13454826533920906821b4c355920f1c914856766882f104e1b7c35d8a5ca41f1a44537520d8bce298a904ca6d0582287415b82972412483427d8297241e266453d921380e648460829102a41f13ec436c86d132d483654089a91546041c039879c90db29a4039886ca4171fdc3d9520993422a6c53c8a9500e613dc43652079c6e118c6cd52058b621bd2901c6430c8214f2900c55d06e52026232880907e147fe1a7840ca38347040a851fd86a234b28fdc5551db247e629586a8a3ef15841b751f587aa10328f9c7a910e947c6814850aa3df19f435451ed870610b28f5d03308ea1a241a78398a3d3137c1f651e7904e20041cc51e580fa04448e350f58c0643d28f1c6bf0d0d47860238370a3bf13442d882c50df5477627984ab06a23fea8edc5b1058a1bd28ecc3750aba102a8ebc37b22153b9e21d8ee6a3ab1b0437d51d38e0e4746360874ea39f098434351cd891e128c0a051cb8b5614f28e4c6892085471e26882c5028147162b28f5e9e77182422280b31e75470e4098830a383121420a51bf869e0f0a8dec5df236946ee31591b98832105c24291b789c205428dac5850cb146ce2e5861aa363016c0f0515b80ea456a8d7c5710c913fc61a884f91fe2119a3d3c7a708d146b60729160a09b413428551ab808e0dca8d4c6851d6d207e40f8722a34f041409091a5a09220428d1c37b234220427f3cfe708d14686400839ea33f20041cd505387420e7c2319052a33b0fb426f8722800f1f6c00350eba1d620428b0c4bb0d1211ec1a783a122c20e6a8cdc4ef081946660cb86cf0b05465e36286faa32b0104044519389821a8c1b2902aa3230bfc3869180a31f015c044517b8e021adc8bd518d820a442a8c5c7130ea144c63899130a3131c4c8c3c7510e9e0c243118157082e461640987a4811f017c0475183a1c613c28c0c7370e6a13c42ad85cf0c3545fe380873ea2fb121c36f517b8c561cfa8bcc4a10df545de1e9853ca2eb137c39f51739d7a02ea863cf2d201241e683c90c6a2e312fc289516f87ae18e4216516d8e0245ae35b873ea2d30c74770cee102ad41fe800907f1da1459e01e80888fff0e843ff8464a2cb02cc8a7484b813a212a408c7a31022442a8b1c31b228240028b0c4850db204928afc4c308ee1a84072902b02420d3c242839aa2bb00ec05d80130111456e25b858b07420e7c24284830242118c36d51598bbe19528abc6b70e81439e34490e6a2ab174c21483dca1b70a8c86d5153a15a438c39a515186a2) (q (ReplayFast.packedGroup 6 0x4a6e0fc81fd1c554a6606e8118a52f3f9c2db92958a561ab2883c009220d4a4e02492918ac63d1a947c58b21714a36005801b02014a1625a9284a517041481390eca513012c7af51a780ea469a943c4d70a154a1625784bd14014a0e27c8468a50315d42b984a6a4ff13cc234527d940a12dc5ed4fe78aaa3f9a93dc437081149e60fc8e04a4ef182430580baa4e7157c939527589f23fa2939c2271e8d49c65a2831b17c949be06f8100a4db0d44233526b848a3c2287dc70121f61d027e9c6df1fa6142a934c6b70d76274a933c6b70d762d3a932c713245e1d443418eb6a4c719fc75b526185ca3c24171525f801607d292ec70d0e6e0ba492dc2171e91496626c84d72121495e0f8853c8f4f12bc34884fb0f4d49562318e82a4a70e0c21f83c4a4a30c34086903d065d493e1b380ff1f892a6654c83bca49b0be483f524b8c123b9a923c0c3062e3602922c2b70d8a3faa921c609080d48fe0398a1ca46b13342d783bca44315dc0d247d3863a18b43e990eca43f1cd439b85fd0ab641f290ac2610d5d483e0058088a2b7162c32c5059856e4162893cff30e4d44461bd91a6a19318b43a250ad8c5a195a83fc31f06853f9e2a9873a9563179c1f640cb94be057c0654a7da30a1062156c70120fd032e1568a5f019629f455883050e1a0c7c795d0430e6e0b94790c55b1e552ac653e8a6b0d8a0adc182870d063e1cdc17383430bee19a40fa8f210df529f654b8a6914fa26844cc8aa9135529f653e8a66955f0aac8644aada08620bc34488271da129f6386830514fa40148218ecd10563cb455682e50cfe2a82556c30915352aae04c81f494fb2aac53e8aa99d9a2a9e863882a954b016c87c4aa38cd21bd2550ceb704ca053400d800d01752a6e0828156953301047af4a97917e0c1438387370ab6140c1908eeb05ce41bc2e5816f092e41f4542c34d09e1268e4158f2d02ad032e90782ad0196268c4cb8a8515462a945508a95820a2a3e35b8a878e0245a2542c105150a48fc54c4a85820a2a1455891b515592a162798455020a3b34415882d105e3cb47f98827150e1a4489c8a710d6e3f2c41086df0db60bc415585450ada2a12543c10510a62aba542c3931503165c42287d89347032c52f82ad1f7a268a4d2c2b304960d0a4d1c9a51342268c4cc89a9821a490476649a594d226944d48a96934b26944d4c2f706421c4c775875105ce0b9431b86c703ea006c13249a5955229f455391050a3b3f4c76640cb94be0ab406589a1134626a44d28fe3135640344cc8ecd056e1b1441b8feb0f0e0bdc18f899b0686092c50e836380ee033a065c2ad241e2a14065836314be2a0454d8a95152e13dc28e4a8194be0ab49078a8501960d8c53484f314d6147615b82f7063e0d0c1258a1d011a01cc28e8a791511147618e8ce886c70d8c53484f30a3a29ee03a8a798a1221b641b8787019d032e52f80cb0d8a0adc26682f7063e1bec7f583430b6a093a429c31d02ad032e542920f01960d8e54d8a9514f22a7435e831b2129032e5428a5f241e0ab40658a9f14f62a9418d8aa309f604149078363087e11145478a8b0796055c3d288130c66105a065c2ad01962a1a1b1c5af099a0bdc1b18feb0dea125c24e84a10d861a241de83c506921584020806b1ebe3f9c072814d080a0fec33b84f104962a041e343638b5e133419c8341058219d433b85cb10a6187c43686f3215a128435f83bd078a0d241b1853d1503005c043486d8d5e19f433f82e4819716bc52f84f3099a21b47658feb0dea20ac416883709421a247968ef91fe61e1c232834f07860ef4035844524922a045418a750e021c8c1f280ca950f2aac554900d14f92a167f18a5e917318fc21648b1a02e3b32156ca5f02be0ab23e9cedf0e890ab653482ad132d17961cb8658855b0ab452f83050bca483c3e98a85020a01d4287882f106e41243c392448fa7297c2f282ad241e3b34417883720921e1c5308075060a041492247d18a16189641584d3821a435a156ca69132e297c2f282ad09a6189454d8ec1105640247f192348c4b3f8c766882b201229c443c8a6e8a3b29cc543900d15110df62b89036855b0ab44cb8a67241e1794766882f104e2004824915b150e3b344178827100241248ad882d10561a447968105243d0ab652f85e5241e0ab44d089a9134e3b3441590091fc621e44d543478ea21d5486786fb0e221c3c2b885550a790ab692182ad14ce3b344159009068e2ab443c8aae868f3b344179049106e1e1c9238a5f0d8a0adc0828ecd106e1e1c4179049100220b47f9882b201213cc133834700ea1e7489387d105e23f2c537434790f22a1a156cec110563cb48049215020a297c760882b117213cc4368455106e1e1c4179049100220b47f98ef92012203479692210d6620841a39249150222c45418a730e0201d48eb837d0e7e1e7453b8625055a4864232872314ea0d3c2ef83d122221032156c68d0d2a414c28e858f0fa60ab2924c1051189488608284f31d8220dc3c3882f209220044168ff310564024796924720f22a04539870100ea1e74893872705e21f463ec87d12441491e52f82f7020a2a2403a92458242039490e51278d12449c829524394be490c9228a6ca4434884156524586461b3415b86fb0dee1d442aa870f0d5d490e52f8fe314fe3b0408292419056) (ReplayFast.packedGroup 6 0x10ec3028369080d4b061da855700820dd2404c4ad101149ce2a9855b0de5492625988c4a48312cc28751e78172053286bc4b90b16479a83ccd1b1b6e08247154e0d8ba2157c10a861a9b8b16342c58a449b6303ec23a4dad872216da663c55d0ac21cea661ccc3037206b46634d279a4e38b2661d0791985349e6df82051a41345e30787369a2b34546d98d19040a383a68acd1503fe07e46874d15a1ae371a683cd171a4e34540fe8d069a4f080c6d64d179a4e37140fd8e0c9a1b34340ff82051b61343668b81f91a1948de0d68176a45b030c03452258e0e1cda906c9710b16250a8d4c403089d45ee00b801920f945362af818899ff00d401c803119fd439e0ad90baa1b710e428950d79a5207ec7074dad841236b2861c029059942ee03882cc818b1a94062902aa0f306cc6d35075839a061275cc55f1d71419e2af8186a09b12d42855039882e406e26a850a9fdf16cc9294fe189ea142a7e1c4b700ea143c825914c9e47012423d4ecb8092013423a48418a421922347c3e9138111e627b87d085830c2415fc6231dd501c615f815f00e20b0425a850e87d3043435d84b5063649641bfcaa70a150afe31282be823b1cdc08e8734857f0b040af807100520afc1598297034e26b40828f23156a0dfc7658ab686ff2ad426081051196231c25a8461052e13d47e18ac30a1620ac416882f2012209c82487f3024a01ac19c8479158a1adc38086df0dc21cfc347868b0b0a15ac1bf8abf0b2e494c42083e9157111e607284f5096a142c4178827105a20ac55a84c11192233446588c708c21c4c77587510d661b1c36f86e10d121a3c345847906ca406c55f858706fd3f0e27a88c9119a0a5c7e1923715893f0e25a86b70a1620bc81f882720e93c8e0af8071057e0acc4d68105058212d47f782bf056626b40af8071096a0a5c824906c9d97130425a8fc301ca42ec3f94cab89ee13d45794c9f89ea2bd23c8c82720921e42649d0b30ca923fe47f85e9241923fe57988fb8bd629ba471cac511c31adc18e9094918b13dc28542c182be01c416082bf137a0acc0828ac100520a5c47088c5098212dc3d18f2d209220ac091850701ca13d47e18af091c326f45718f270976049486b8792904705c40b782e289b71e9440984db0f451fe625e858b00ea049486183a089b70dec24484db08291fce25e81228f2312f476890e702451d7e2ad86a88c633b5439b433d8d52158423a4095a1c647ba038c3390c620afc4dc82b3157a041c1608b0f0d7612f447588e70052118414b833d118a1e843d190490f92048c092826d01ca036403a807100da095c56f80ef09823f0c3c48aed0eb2029c0a283cf012a07ac171469388a2113c326c4c11f8518c615985e3862e2af228ec0e30045115e0fa85d70ba219ca1c0c55106b6482c0bd43578086011c23a411d8e0e43d479140e785ce46a417140d7808a49ca014c15f00522c0c1598abd05822c3c9608b110d560ce434883171d1d034e04b80c0805314741608029160e0acc5608107096e490476540298052034c766882b1e5a147415992c124922b0a069c02909e6039c28e84b705660a5c34892c31d9a420489c9225105620b4417834f00d60474796880d104e40e436f86e3156a120c2c283c1231a2ae421b922d156d015639180ad23d100a628e84b725822c2427b850b0a3a0acc55d882b1e5a00a4270810702a100a628e84b701ce238447192c116120acc55d86bb020e20ac4168297105e209c8338ed10d161a3c86d858720920494091837f0052402432880d710461fe43c48357104201543af841122f62c2c281832101de034c17b922f0c9a09921abc02908ae03ba06bc51d25822c2427b82b31576041c25b87050bc2035c22b8aeb005203bc3c887f706ae327c65583ff1925035e01488e311c220843b9805501ae03bc3c481450eb10dfe014880709ee179c1bf83e706b61fb43f988230f1a1c14077845701ae1dca1bfc4db07960f3441087fb00aa0e02073c0e706fd0fa6318882286ff4b0458484f70a3a12dc285882b1e5a0acc9248aba81cf147425b82b3052e069c2798ecd105a20bc77c8ff3104e039c34891050dbe119423486e3118e232c24386b50d7203a41bf839722050dfe2a285971082210c41187ef0e0a0d642f1872281cf3b344178827105a201c41590091e5a115428e84b725820acc14b81a715861aec0838ed121b6208434980e706fe124483c8b1f072b1c4c7f0437f86f2161427992cb072a2b92073c56d162e23ec47f84f3072a2b942cb843f088a210457f8af306fe413407480e708c61d6405383e8872b0e5488152cb878a01ac3ce52c98b2e4b1e3ee87b28a3b0b04960815f057e0acc14b89bd137226dc4d689bf250a1aec348851d0dbd4b162778406a587147476852c185823caa95fc5310d594af635e9094a23f13cc88f504d89e612ac82652bba4160d62795c2f706721c3479552b98c2a1cda95bc425089d4ad61e58416a5671a2414652b18c161cda957c10d11894ab630e8eb0a55712bc25c89e4a55318bc5e652a79632162c57350278a62186a53ec3dd09e11f2e7ea87ca82b329f40ac480989f20d444044ec5821a409c76251a786f6469a952c7110ead4a8e7988776a54317bc394529f8d222c0a94ed29d253e37fc1028d12a53f07e40fd8d1aa53b36dc68281ff1b55)))) (q (q (ReplayFast.packedGroup 6 0x12bc348846507c21dca89bc351226d4ed62b186a884db09b458653b1886210d41c18452a54b156c96792a50c2d09b69d8826ca767140c3898f1f05cd4ec64dd8fbd020a12d48da8b18a75f17bc39240838106013a9d1c69116090f861f0872284db09b425a84fd0a1620bc82493a3275e039486689baa75f4e8c27e84b50a1620bc413882d100e20ac8048abf0d76415c36f86890d222c1458c82f708b211ec2818713029a4eae1a784f1014a0f2476153a580b6069202acff3100e13f42f7805484db09b458b5311a3de1aa413082e496933d1423d426d82b609b2556c4c526dd282e11180ba84db282c1368a97274909b65058a9704da2fac5a88aad1d7d09b63868105097a0c1435b93ab16920a8c45a831b04da3b1412b80e505d24c440a653ad81ca047c90e4a0b94162c348478b1927573afc4159009274f1adc18e93a69417282c27a908f142a1adc25a93a98a1620ac7969009275111ce2608472a7530c748428740a74f31543a053a5941628541f489cca74726ec1518abea7434404866539f863a41ac842c4e302a91dae34890848dc30aa44d84587862643a4897423b86223f3c1998481090e043408587df0fc61f9479687bf104e1e0c0aa86e120d2033406781450b1a161c05680ab00f61dac3da87bb25ea090c11d862703d94e7618a8701225e222444688911fe642cc3f487230cb21b64199539b8c5e4e5c3b38654a6271adc31683132625023e1ec808f01794e6631793970ece44a29cbc62f2569427e84f8330a72b002400580bca727131c21e8ff49f9f0c447e78156a7230f2c0a8938fa30a1052868d0d10dc14e3608282a91109400618a8fd109c63ffa762c10702463b143c984e3201240028f4c4d723d1422e07b80ff0045221635b83150666422c3ef84e311094e2e8ab84e321d94e26066877d270f3cb4804815509c6455a6bccdbd2536380a6accad50d222b326a1cd791a8607e46ac53858696116c2534a7d8036117c53e538399aa1314892936ea703043c071537f822201a29becae10c562b6a9bdc3d901454de60b8816d05214dde1e283bf0aae3d7a9bac0570076022a3b9c45509f21dca36ec6dd08fe1b8a9b9c6b726e318ac3a290712569421627c84af0b160d4484286e2a69b12bc9a6536f81f640ca95fc521257d3fb635b83151fd94db636686c704c94b6e10492da955f12f4557515189664542911c4bd2445458e08691629fe312b47f8536b862240ba999c5d12665221e35e8886a46f151c91b527da50a49f289cc4ab2271496e2b0925aa60b1c048014aa5838a2a92969c34126094aae03292d2a0eb00fc83a50cf897a4aaa12cc4c9219d05e6281825882c7058c0bc53698d0614c429586490d0a1d5a7fdc4ab09e63fea9b3c4bf08e94d962248648a6c7142441890b30cb13dd622c8f74a6c313c48aac09f22a90e9e02e83a7071d4d7e03a80cea6a30d2429b852526a12556472869112012306261902a916f22dc2f385ef118122de4aa85e9116d4d7617b8321245d3a9e2db920d1d4d4d6e44493599fe61c8a9abc4bf205534be1a885ef1a5d4d560568808a6a70d2429b8525098a4d46354902aa69f12b425c8964a69b1a4440f534b8a024cfa9a4c64708694d1e0e68188a41b48344b75345890e054a9a1c073220505ce0b98d07040e34329a0c70d0e6d4cd63669334a67f0d3422d933d8e1a13c2921c43b06920d349214db189aa105a66ac4c51b61330e6618cd51b7606ac6f2523586920d2c91a533b839e4c3a99cc4c308e94cde268845b06961b1499ac113094d22c64588152a667084430d53318232129a997cf47048a3d8a996c95b12a20d444b6532b85521fca994d2cf0c2e17343a7481f89f6207c234486f887e21ba92dc47106e9472e35090428e5716848e5434789921b041a347258e4a135c395504f8bd2195262ac4d709c6413a623cc2f180e026492d8c64985f315461781f9188d319662a8c2f040e31921bbc0470aba0dda993cc4d03f232228d4c50109fe46a2992c06b01a132be28084ff194632bc8d48c16a64732bc644820718754c8698e82e6a63f05c40b782e8a63b026492d531b8d0e14f298cc5dd0a794c5e04c82e8a62b14a40fa531386663f343a25311813249728a6c04522994c3e2ac804503114c362bb819ea6170c9c1724c07980e30bc1028c54a60b13fc63bc13902c130f661e8c8c8edf1dbc3d84c738a52186a630c66904a930f663d832b191130c66288c2f035230f25fdc1a718e630c40d481b7036a2fea621c63317a130de6218c77035230da620c061033917d62e285f497f72fec6204bf7985e31440d481b5034e318461e930517ed4c2602d81a097f7067c0ce857700b62fea983c05b03394c1602d93038aee0682980c4e925614bfe18e831714794bf62818326a5f712cc1bf52f983360a4297bc1c500b615f40d052f580a60592979c5010a06192a978c56b0b2d4bbe300853ca5d7175c97552ed86120b9a975c57d0c9d4ba602b80bea5cf194432552e5806205d2971c09d00c2031a630cc6118a14b8626886fa98c331840db8c2ea5bf00ac75a52dd8ba208447ce52db8a964b6479985f4a59315ac2a392c925b300c475a52d787623d1296ac6330e854b4e252874f0ea215f414381a4a5a314ac34d8ed8a59f172c30b52cd89861a8481552cb8c7a0e2421652c387a2) (ReplayFast.packedGroup 6 0x399c9e68e6aa5a348bc9d9817100453ca636983df0ca24f342298adf25a23ca21c0c03907014f8e2e88616a7c314a430b52d18aaa4b4435453df809204029eec71f1d512466249849105224de448c47f386521fca9edc38701020f0a146c10505194f5e29085310d514f3675f875ea6b7015c04352ad8e024d6a4f6ca0906a227b2471c15f11c527de25784bd1405238e4fb93cd11c60d0494f8e4891c74f3419480790bce27dc47183df27ae4ab29ecc21d0c394f5e38c929f1cd63ac430e93d5848a0d4a956d2ad27a70d0c94f8e6b27a30c7c4f1435386a626e24f1c9e313714e960f093a503d14f3e36986aaa55b1c64180929f25594f36369871913ee1aaa9e5c20f24ed4f262b080471ebd491e75f9246a4cb1b4c38c86aa93ef057c4fb4283850a0a0c25349f7865201e42f389f707be238c93293c9068239129e4c7191d8a185c2e885cd06720b9a9add35b225d4f1e111861ca4cb0ca403c85e708b2238c38c83df0da6499475f8ec50c2e1aa42e785cd20664f1624684f0a4cb0f7c6d18e671372047c7508cf308a60ec47e2504b8cfe4ed2762c55b0aba11ea75fc5230a62185a4fbc32900f2179c471871907be0c0430e833f1c89278e1518abc91c70ca432887f382be01e2347c9f72106278a1f0c387078901e603c88e307c203943f9826724ca1a3a3f9c10d1d7e0a8c82587f287c326e4136807911c60f8408686bb01ca12f415193c71d8a4f129e3c26724c94f169e28bf0a4cb0bdc1909264a7871b1c75b53bd8abe3d1a1f0c9b901ca0f7c9de82f7054612f494f845907c22c4c762c31b1d894ef635d82a3021a0a32471c07904da4ef447189ad04da01e49de88e3096a354c9d4c6b7275149de04c80ba9aa73ef44e049d381ee03fc118822d030207c40f793c32115238e75f882b2012238c6a98ac3152e274a6a9c2f724ed238e25a80e51d7e20bc82490cd05560a5c6a982f7096a287c125891d11c5354e25a80e51d7e20bc82490cd052e20b477c84f5211a041409082ab100e20ac4068f2d11c2354a929c1ef05cd354e17b831f10463ef4035810509ea24245198b0b049601d457384c10b66079c92981951602030c84583cb236e055c1f6823714e207bc6a953bda77a26e29e1cf4f0d923d329dec26d07be0bdc9de826d00f2487458993c315794f168e4828ca78703949e1829705562c44515824b24994f0e08284bd02464f063c98f399e5a214a5eec5631ec5224e8408bdc86a70aac515407980f20d4c449826c96933ce45a452478ab61a9a449c9b911260c842f6863f248d224e9e08b131126209c768868920862c429e0c2f707be48749dec395092e0f82449c7a311254e7e1c58434a62f182c9125269a0ea371a03cc35313720d4c1369269157a3ef408286d305ee0c7c5888b13273e1adc4d29317145601e456f5269a4d22af29d3c50107063dd219ec33d206549a67de921d952a2c4a8b0c10522d13bae1e5918692330654011435386a612d43e8c4f50fa117b61908eea86a709b41a985ed123144ee89d81e8923312d427a850b10563cb44d6916124d227022f6c26d0bda0d4c48c516187be0c8c36687550c7e112c87ac0c31b11246617b814d014a3ef475f88370f0e246403a80d092333afc4158f2d096a13d49348ae68bdb0d4c2f68ebf105e4124400882b201220347968105156a2334464807523ae458455c891915860c1487a89d3a74e2b1248ccebf106e1e1c416805514ba0c0490e45ed8bda246455d43538da6274c1a993179e723f141b29316a7771adc25a93a989ea4ea2990c31d225d4c5e17b831f029a4c44386932086a7274c98b8353096a13d43698fbd273e286c35b93a8a73f0c7c17b90430e1a1cdc172860304c21ab21a9cfbd13820d4c4db531785ee274c93bcebf105e41244159009020a4e9c7de831f155e269451952698d6e4e7a4e9c3910bda26b417b8f391f8a0d3c1b2924f09ea12d4285882d100e20ac79683df029a274c34e870d0e6e182c93b8aa1262d274e36986a923de19fc0a682e5014a0c2487684e11d8517b627a86d3218617b44e493bb13a212d4285882b1e5a2a5c4e99269273d4eee27a84b50a1620b438c93bd2776266419093bf86022a0612483428bdb17b4561830509ea12d4285882b20124e9c54045ed89ea12d4285905305ee17b2829c691157517b64168ff3096a13d454087010e4617bc2f64a818da6430c5629053157517b62f68a80a36317ec29e4f3f89223cfa89dd1b101110f8628183210e263bac9d984f10c6e18fc1ee435389ea12d4285882d1fe644ec1f0915106a54c869908736923301d448c505389ea12d4285882b101a3cb4416891d20a60924348805501950d4e27a84b50a161a4489c835315014ef63488054950320bc413882d1fe620ac80486b70e023f2c36f86db0e7e0bc4155856b1501485e90b90eca2771a442f7913aa777274c4e883e18d220f82881c4ef0e9d43d631f87070e9e43d439b43ed8bde02b41f6505386422a5c77589d10c4618fc08291b7167d24761908342923312d427a850b105e4124400913706a2414c1cd86d9090a440a3c5c919123a008a1f0c701096a13d428591391fba20b41aa8ef91fe60f848468723028617bc178878b01d54ee6260879084db2b440ad826ca76f07ac17347eb8aba4a223b9c7eb106d0f867f98ef909fa)) (q (ReplayFast.packedGroup 6 0xa343fc83df1dde3ee4888c2a315653ee6263810515661e443d192ae9ddf1c4c27f845909e2131c36683251dde1d5c9d982e70bae0f72404c77d019d1fe63fc828d098e0414289843d159645ac56b47f9a85a0a323b5c6b715ad199e2ef83ea851b0a34a1786670ca243ac1468713263e13fc1ef86d30ed63ef499f82cb20861cdc63c8e630ab613c422685cf20fa44c23b5c76b0ccf0a34a1790eb051a1c4c98f84ff07be1b4c3338fbd267e0b2c821873718f2156c27885cf20fa1d3c9b08d768ccf0a3487584bd07be199ca1980e5158e2b4403a941f22222b2a333c28d0da61aac6ac8fbd059639aa146d0eb020a12f41ef9405051a0a5c1558a21158e2b5c35b866715a2162c03a87f9159a0d441d087fd063a4e2a3fcc4bd2866039409087990ed2200c43a83a128321b6a333cac70e1a0f7c82187370d12177c3058a5f015a2024566943301fe45c49b9866b0cce44ea146c105231a1fe48c690eb280a1c3408283df286603fc0728fb916ca1adc146518da80a1c348758ad1158e410c39b86890bbe182c8c68a5f26aa2b328c6c4bd07be463435b943301ca03fc146c28d0d124d5c9008738a31b04145c68b6500ea45c409284410f262ddc796880d06f64632a19c14d097e0d5c62850eb85f60f7c17f90eb0ca2187452f85eb04a23912a18c0ad1a791dae0828ad5158e1dac7dc8acca1d743aca16d07315a143aea1690eb285f0a8c7de8ab2a1d750b408284bd15a22b1ca0f807521d62b2aa16c2ff280b041456a8a8f15ad4ad68719404a0031adc800516b8c564ad440b88130f5222340a884e322d52a6621e8383098e2a649c9542b8aba154c1de47f9958e2b341a887f8a8531f8c19954278f06033a718c2a9097a1adc18a8e30a84b02c408a542385525032a10cf2f0199507e31f8441283b3c4c289541b8d9a1d3a7dcc7f91f7250661a7868926ad3ee625e80750b1604947dc86dca1d70dec87554179e3e20eaa0ac6bb053a1b7aa09c315061a2d3aa08c6910e4d21ee3f084e310f5503e8c292b4a81b04147e7411d8e1a0bfc08e540b82460582a04c6a50c221ce29c5cf2d20124e2aa03c6a50c061ce2a02c7370e6a1a7476a540390262072a00c04517b947e628f91f8a257045489553ff89d610d29fec58103454f8628f93e0a7f7149c29785b6a7f3149429685b69edb077c7b681e8a7ef2c7c9fac69116154d26296834b0a660d349a44fb1812e3ec405e412382b6048a9f9c09724394fc618b8b4ea7df0c7458953eb842218729e8c21b20e9487602b80bc8247057c091498f80ee263a8e2d0b9141138be02691c48703331c1b74123824638bc1c086d31e562c42860d0c1019d46062ad93329e5317ac32c4e2fa7de4fac7178f2907020ca403c921d0ca20f7c386831d27a20b9c8c082110e6d46063868c8d191646029f7d3eb1c5e0c7419d8e56a7db02b406653eb9e522a5c5894e2f93723ca41948079020a2a5c71792671c4e0a8c5a79143863a18b48a14e318dbe21a47969009212643b2717cf29152e0ca403c83df063e2c4c328862d063a358471792b71c614fa605693888247057c09153e7808e0532091c1230d12410c79453d384c2174430881ef1d894f3e36786c91da9048e0af8122a6e74a4c7a29356a5a347bc2785265833a067c032858098a312fc819912526cd27e60d08065051d278e1d8886706e50fc62f580ad1a3d048e1f880f713c63ca4091870d05ee0ce481f8f9905c9048e7948a9713c60a5c1f880e5065201e415989b9097a041414681230d6e1da452a88752445278e17b83f101ee0ca403c865107be3ca438689e313f20ba4173831f1f3240fa4fcc70d05ee40fc39b86a52665278e79489f9249a278a4fcc32900f20fc47948a970e1a0bdc07b80e508b249344fc82e51f3238924fcd26706120a346288e2109e2357c20f89f8a43b0c14588512b870e3dd2813c523204d27e6508937313f10fc617b832900f20e041f8934116213b160b8825f1e9d28061a4933f091a11d21f8c2f7029a19441ef8ec516221c34500861b0446085c1738339063e278c71343eb87d613541f8511781ae0532794c3811621293e2c58e9c9403173c38585df0ca211640528caf09e11fce248849305210e060af87f3253e0e023f9c15f0fe5238e794855d09e21c5c30b4893875e445a3f9c8e301ee03fc22c83810d121fcc2f380e5137223b444982f706424b445008321137212f40388a4f219a44ac4f14a4f88b2140c38984f10792179c27e87950f32201c3c183e7069e40ac260935f15bd2806515858d020a2abc32c90b30f31224e90e89b88703057c1c0487f895e42321c0c38111c61fcc2f380e509fa1b4c500887f0e02293c14b90c31f7a224c5084a4f8e324f3c1a98e6a94030e043f985e724ca3ac447187f3070249940a486510e320f7c30e824500524f4a43fd34d0e462804527887f104e488a988c71305cd0e060af83809e5315742e786168703238c07f84610fe6179c1ef86d31e5201c41668149063e4f9c32887190da61bf49e68bdd26223a546eb85551d52162c2c68380a7cf0d0472453e58e260b9c9d9883a9e531fcc2f386510e320f7c36993e513c60d4c7948eb10c3a0c049f34f2991c61b4c1ef87190fe619442f393e506a6069c4f184610dfa4f3474a81491e520e441c08dd725264f9e122907ea7cb) (q (ReplayFast.packedGroup 6 0xa74076c30d066503660b480d90f8e1d8c07680eb006e44e2a19c36908f54d8e27b85e926c544ee89d882ca85f07bc174542d85de0cc2a09c55102f9502e75e83dc90cf018405e404f86ce219c1ab8ecb009d403e8078152a80712d446253e989f621fa9f3c35f19a94ebe24a84f0a7370d7c1e0538b86be19348b2912aa6e720cc198519fa33e20ba895d24f2256422a9b8d41510d221cc796902920763b3a9b7c60d0172102a7e9c4b51fa51d9e32b8767083142d685a8874a2fb12048be44218842129a8f4c315212908ee2f780ad23d208ea440d0b3110146fe1bc91bea5430c44199528f853a2aea941c29d055226b2936d09927e9494625a829d24a1048e31f89cc818b03140ae8122a38b0dec40e4e9b86a22b1a1ccc4f906a2162c1cc4e5988c63962371cfbd1579048e09186e3238a1b8c0918e9b157943463d4880a8dc73ef437149c9a19e13c2371cb1302461b8c8e286e30246221455e486b99aa4e0c07d93e68dc7048c868886b054e048c06283df14562b7c4e484b916061b8c58882ff24d947260428feea1a3031426791c921a21a249b7885c90d721ac09151c9a3924342442c10d1109443e367910ea1a3048c06290d109024a0c8e28885162520761e5881ca50712bc2408b03162603ec3478a2b054e2212868c12321a2499ca099283238a1b7a941c8691e5a4a0c5a7810d02ad4a0e9c38868a38b0a7455e4a37854e0a7451b50d1818a434407d8b0321a20394091928310322c4c18a9386a1a3048c062868f21a145ae1099276a1a32c4c51586b7062a0a9c78b50a383ee45ca71fc6fd20852a6618e9386941313149c189f790ce05024f6c2fb0299273636683250ea9272626280fb2706219c4e3439989720e624e3c113057205024e1cfc105cd2176581869116211a3e089808505723bf21c0c2ff0299048e0918ace847713f417792a0818b048ca05828d0d1e4e2c06283810e0e21744e48fbd04760a744e189cd05fe131c4e3423b847627dc50449c78a261cdc21e85df2736271a42ec68f07024e2c14689ed10ba0a747de89ac90bb12e43838fbd1412162c42e8333061a500a504c9cd20861aec18686891e2d27b6146938b0702507c71f4381818a4e2c347828d07be0e044f689c10d6e0c544dd937113620bfc38689b51532161485c4a03a14609024f6c28d0702272683989b0870303149c5868f051a0e0417f89c1062a49b4501858b2389268618a928e870312e4062938b0d1e0a341c0844105fe1c3482192b10d12272418a916b062a4fa44d0438187220f7c17f8381275e3a424e4c391141213e44f640c5a7160a3406290d1136241cc7de89c9053a26b2868d0d1018a4e2c14689b1138226d483986b7062a4dc44dd50d1818a0a348b8843d1361031625f938b0d1e0a341ef8391018a43442268512a1a30a34347938b22e20f7c1c880c508b213fc17f870d09e24ac439b94330b9e0f744cb93730cd6051ca1640c589720e4425f9435286e1c1c8b880c52872162ca17885d06660cd418482ed20de1cdc35985df21a150be38386d3053a26b4366942ea87350d44dd54379376162c4e08315217150d62209170a85f1d3c32184250b6e362a54cc383087a131c54c83bd0ac250ac39c542d81424a729d7c351136d49b618a916ba70e206427c84af24da45ac9c452ad89b2135c0aa8edf22ad21ae18a8333270e1f7a40ed38f02ad1a3e146868f137d0e66232881d1df2200c43583988d1f0a349d7868f255950662c686dc8d1f3bc43474f179e2e1b7aa01c23b13994ebe839868ea55b26d49cc89baa19f1c4c9d982e71fdb176c1ee49c9847626ea392c3c709e11a3e9c5828d0e4a1a3c4d846e38d2213f418a92ad2132222477c846507ca4e22347c6e31fda433c27e868f213227b47de89c906a2119440c8f2d101a4e8c95789c6939327249cec29d1d3704347e7468f9112223477c881327461a3a4f6ca0913fe27b49d1940308c91b8e74d8fed0dc626ea84cc315225d3a6ea0f8e9b1fdb1a444db4e9ba19e13f44db89c106a24eba42dc2fb13551c969c5828d0e4a26c4146885b1c7f1b4c7de80c3059626b414e8d7690b726d44e093a3062a41c48974725851a26c422c938b09fa0a3427f8e3f0bce162c9ce865910b2201c371868926ae0d3c4e083e70e264262371c5e70b16196442d882710b23fcc42b8f2d097213f439287230dc6138c737c32b02a938fe14689bb1d3612fc1ef941f088238fc344871f0e364d5c81989c100960dcc0a486b7062a155c7ff86d91ce538fe220941f1d3617bc1ef8e6f05da50cc4e08997062a44bc44887e921aa4e244c483e5048e38fc37e8e349cdf17bc27e83df1fda26ac17d8e7728661bf40a38e6f07ca349274dc9bb097e0f7ca0f844128321a249ab903300960dcc4e085570aba3a6c36c8586a833507c27e89c1255b0c54956509fa13e1ca2a02c7e906614ebe18a912f103611929d1c3cb22954e2e14689aea6ab12fc819521ba7462c5a8cec4c7070610f41df4f8586963e1289dcff30e490fbe26f83ee851b508c14650eb85de29c2777c2ef275d3bae82487e306691fe62ef8724851b43ac14684c70ff21c4c777913b20861cdc289855b087a041436986ad159619ec775518d900e3fcc8ce516b81ca486a89dceef0ff21b4c3558d591f7a0b2c8888e6a9f731e1c4054eefa1d6) (ReplayFast.packedGroup 6 0x479c0fa4a15852e430c9d080e50679274e124891c8107056c25a808313a6482450a924f863a2a6441592ad0a1548263cf89d301062c62882c3d1086e51ea87bc07521ed274e041815b13a612d4287882b1532270282dc31d0c5a09024e9c08313a6416c08284b5118a20ac80488791f8712d4462882f104e2b148828fc305462c2c9dc8ae6a0b7274c04184b5118a20ac804887909ee041490484b5118a20c485988370f0e20bc8248801104e20ac4068f2d14660acc927905b15ce0bdc18f8343048a4bb40668a7116020294056915915e9493e27b8105241228cc15984b5118a20dc3c387190da64fd43558b0b106a39ac08f80ce93a7020c4e981051d8220ac79684b5236a46b69578ac493a712d408293c31d8220bc41388012092416c55788370f0e020c8d691b5063e0bdc4118b1f1466242457a8ae70e1a0acc92782e705ca033405280ad070229c412293d313a546b625a81051d8220bc41388012092416c41890b31056203479691b529122b9a82dc07520b646b409054898c9a051c976915916011e7e35b8105096a1e7a959c64d2062039495953c3820a020c25a93c3291246d458554899d8220dc3c390430d1220d4072943f87024fa605280cca787041425a91b5163d48662e8931d03ea4a341c051ff9cf21c7c75051b788060ff4216512b9e5a2a6a410c3f709e1176e30a91e70adb03940a391ff1ff5115625080688107056c04185db13750e4e27b84b508aa423489c8821006e15142b683930b2e0d64768c7ef1085176e04184b5291223144158f2d02b6522c2ed92af1359176e25a8713118a056c41890b32836188c89489b283074abc4e2408382b60ca4282948b287e5234a4584b529122314417882705ee0c84917815b0652141404185db27d2060c0528623029a4f0c3aa45db9da22ada041c08308b20c8417b93b30e260b9c28184f10bb60f741a684b5118a20bc413880120b648bc98f86cd28360984311920303062b6489583651f89020e25a88c5105e209c76880831576020c389941b0c46060c5754083896a231441788271002416c7689049020a2abc4168ff31df220ac79684f7211a44e4072834f0106486455b4083896a1c4c19088c5105e209ca478831216620ac4068f2d05ee0b9c917931f02b60ca4366941b04c2097c31191b7209e032c0f78183144a3d34a488082830712d44628831216644a2041c8db15b22ba401192030306020aa48c3290a0a029405a93e911b6008aa47c2970dbe1acc3a8548da916056c1948505287e5224344948b096a231441890b3106e1e1c416880709ee1c4c281948d291e116427883c91f7a2adc2f383e7069e40ac260935f1569523e348871320a62baca0d86232251523625a8478a9171c4c19082f705ce140c3a98751092e1b2c84e8f0aa9132a5c0ad84b52912143c4158f2d1f7a4abc4e854899f7a2a5ca4392af1585521e796882b1d81416e03a905aa2b30f4421b8f2b0816188c8ac52ed8c5e46e291dc4850831406e9d681209e570f4421b91ec993f0f443219062976f1e9479688131056406c20a4b398a024b2c8314603820a1404182870d0e6e182c25a86d3167213d4285882b1e5a180c2758c9e8c07140499f83050e1a1cdc2fb8603263e13c4831845925963cac335923b06852ce60828501060a1c3439b860b0da62ce42758bb7193f505c9768156976f0c143869005096a3cb4415850b09b2327a59cc501267e0c1438687370bee180c98f900509e2418c22c92cb1e562edc335924d1d9a189459c4c198e1a0c1427383dd14fa028417482e7063e3e62525c3050e1a401408280c318320544957815709b22ce41849209134a292a60cc7a31e5a41244158aaf1d9a292c5db824b08b230642785485973a19345e64c9f896a04140a88f2d1056327c28554838e9e1d44311830928f2055426c84e10a1652068e18416a8fb13d4285882b1e5a2034a3e52c3a7ce2b1a392d2c30e4945be21d83d1259614041c1916f20c618141b08ee6a0c714f41e39062a8ff0b04a3c882b20760542160cf2d101a055c16091b6a8fb0f2c8e0547b86be19340a38408a8f31e947968813105640e245cc3d1087622e298bd043267e4c7c98b873728ee180c295845d0cfe505c78254778e6e1cd430186aca8eb11a4072814ca8e71264088905ea8e30e24253546f8e0e4012a36c55d1ebd0aae4d782ab144151ae0c28f5701fe11eaa34c54b02ed519e14e82a913955196025925aa8730654034486990d250e4439546395ea4774585528b90564902880d28b219a1364880546188ea44948194eff86f64904415880d1dfd291e0628a46a3e347c43f3545f80920612a2ec2a705522622a2cc4b528b1516e086830d02ad013e26780fd009d51663ef87e7287340248149438a8af05c40b68294a8ab03145765011a0224a82a29c69d239d51466638f5ea89f01245ee50af8e0e42ba3b5c76b0db542960868317214951362ae855b20551d9e3178766902f205c3d48150a897157430c544990321192a23c31d1719511618e8b64a88714a430c5441a0fa129a9f4c4f7096a01e42f3850b231a20b240dd12f10364fa2a1fc07915dd50f629a86189f43018c7d053a189ee4e821ccc691073150ee082810d13a150e69439156a3b347642045437891e3c3a91bd2371f2a064a3e3c4b5118a1d8e41b87e902d3))))) (q (q (q (ReplayFast.packedGroup 6 0x209c40091570dbe138c14b815302821214035839aa37712d435b8315212a4f9c572515b8702410c072868924fd3f2e4828725160132be07289ec80fb12d403e850e9403231456a47f98af619223b5c40d081e0f4422840d98dba39ac1cb813919ed01f61508fbd01b21c3417f87f9106242cc03c807d0e6e177c8ad8ad0816f177c05283fd080632bc65084f080fb036438682ff0ff20e44947882d1df220ac4068079096a182439c868900fa0e0407280fb01f2496c93f840d1dce2dbc1e4914a80fb036438682ff0c121ce4344931f0ff20e44947882f104e0a8403c84b50da6051c05980b9016e393c52f8a011e76008c2e08ee700fa1dac2c88a2080fb044c5c6807d032a123c9164f3b8a4a14dc3564a019c9e02dc05c80b305fe1c34304931f098a2804a038a4b00463d1c632824d171b01f44e340d985423ef43fc928f105e209c4168ff31df220ac80482a104ce01e425a8f3b01b22e346ac8fcb01ca49fc5688b7f170213dc9134b8d896a2ab407d91eb0d1205342c582ed17163e145c64f3b80f24a3c4168ff31df220ac150826701b23cec6ac8fcb00f2356425a80e524fe2a645c04fcb829a0bb456b8ad51f0b13dc7e54f3b8da62ab426280fb26a61a2419e814d0a720bb4392932b15322e4a06cc6d3023649443558d5901b22b526d2c45d0d591fe61508fbd0ff120862be91151dae14f41e887390ac210323fcc7f905fe1c3498f8079105620dc3c3928f104220bc41384b50da646ec1c0813101f203cc09a8da50e6e410c68b8615277a1ab452f852b08ba14dc33f8f0504a2301ca0b4da585fe1c3498f86090e721a246d28f3b088a3e141e285850ed546ee3fc82ff0e1a20dc3c3928f10421b4c05990431a2e1ab433f925c9c9f097c9c04da595322d92410c0fb287d1fe603c8ad505423ef43698079054220ac4168ff3251e4b0c3558d590ff232d465b84f702363be413380d910420f4427886ff0e463f742ef82ed0816053421b8da4904313dc4068f2d00f212d499582ed029a03948468b8116f646ec5b740d989ee208437f80d90e45270e0a580b913851fe6369807909ee0a844168ff3251e4b0c6ac86ab0236099c3fc86ff09de1c8c7ee85df05da0364205814d088a36962b68b5a81b31bfc7ee81470172369452f80d90402393c1708e1c8ff31b4c03c882d251e4b0c3558d5910421fe2995c4f71f963f743018b768ff32b1c3fc8acca51f01e42828160a3d7200441384c523d51fe622287f880ff01fc77e47f989e63fcc77c84b50d2244e4a3a834f05da1fe42074e258c2a1ce2150c4b50a1e18941504c19853a12d40868e2496a3041499542a185420afc150850500f2058407280fb02921c3455d88350d121cd215fc2ff096a143c41b878727d20532150c2a100f2141460c816105f62d448f342a180f20a842828c1902c20afc5a8c6d301ca03ec09986ab271239ac41a928e857f12d455f850f106242cc41b87e916a20534176833106120c545618a5d158a0afc8274b51896a143c41590090da64944355938910421bfc3898b51062a455a9c4d0531585208665b8cb510423a92928c45919aa2ab41b4840107f647bc65184f0a41313cc23251c187a24ebc21a513b84a2392287bc70d1f2209446344b5196ae2d4454188c505de17a489d42a1896a0a8430490f7238249449b882ed0d121c3439c51c185420bfca378ac50542141403c81610c121c3417f873928de47041c080f31f324c2a8e0d0f7014a0c549c450f780f2306415083e905fe51bc56b42a180f212d41508ad5213b2b0c086829d1c4b0c3481e833285430a843e384b5118a0a8441b87e9105a3be427b850500f2058484e82fb1c4a479a84eca5d1f870bbc3264e2581ca03ec43f8aba8c9b0c4419842a180f20a8435d8ab2854312d4462882b101a3cb4282807902c219441ef86d3183204341508acd26a603ec32688cf158e1c948eb8aca983301e45594a4b88b23e3466a439382360582182d0290a1d01e6090807883073b3454c882a824312d49274083944e475c51140798a0a056c19480830ca201e40908183060a0e4c80389f487272a5c0c1c1210a0a056c19480830ca201e425a839313ea27cc462882b1e5a3ef40c1472588b214041e8843b25961c92150c4b5118a20bc413882d1df220ac34882a0872704840ad839313812476280909c8c07203479684e309be47021b5c36b08e90e4e2818fbd05ee1c4c190922f072a0b9c24b86c7282e3adc8f342a185420e4c36d41218a0a056c19480830ca201e448e8121060a3894301870d20861cdc52585f718313896090808317630c148034a159ca2399c1008e088243247409081051f862c7a090c91d0a0a056c19480830ca201e457a82f7020a12d448e8b1f118a20dc3c38083142a0484072864d275a43dc5734121820a12d4462882f20922abc090806b00ea28cc57384450b664e6a50ac083123a2c7c08284b5118a20bc8248aaf106e1e1c4168ef909ee1b4c35593f5142a28cc072824b056605340528e25023e032250ad08d161517e628083d108764b2c77386050bf2418a48eca971f7a020c282815b0652194403c84b50da62ec417b871306420e542f6922f05ce1244363863704ca285400d891d049207d25d8c105096a0bdc3898321072a17b491782e70d8e188c31f863704ca3adca3f801b1762) (ReplayFast.packedGroup 6 0x101a041c10510562034796808315fe13dc80d4e5b8822475c0618e5b14c1442658e87631379406e25b8105106e1e1c417904900e6406c9a15101a20220ac884810d1d8226fc4e091118d7a2a1a884cac307de26b2880cf2d255e26b454d831d15894356287850d096e13dc4df50d18e02423618e92d4973f45bc3928b9ea0231c5c31c81829e77006400f834b017a10ba761c5a50de9396e0668d891af6082c3358d8c90d32034796815702aa12148844763863a2a6a1f7c4b71189060e28083d108764ebc358407d87de1f1c0c1807d1f7a1c6425a886909ea142c41588370ec63cb43f48787118e232c18880cd066205540ab80ab015a029c17981430216001a434cc19156d047617f8707263e140c99f811d262d0fbe3e3818300fa01e494783ef159a3b34333c82b1e5a3ef48c143ef8e0e140c22c8cd501f60fbc278834f07020f240528ac915663b0c86892ae87df140c383845909e20bfc98f933f064a1b34a0d82e72766433ca299203281220ea15fd111135d0a9e2798aea8307396c3e3807d00f212d4369870d05fe199c947818320861cdc2ad82a7057e2bd435684f50cfe409c28582e9105a085c77c915b16150afe07d82be854f12d436990430d124dc438682ff0e6e156c2ef84cf263e1adc18a88690dbe0a5c1538f3b0d5a117433d867f204e0ba4172933303de085c1938c6b0702044c14884a700ce3fe2153c4b519aa03ec1a78381211a029427a850b105620b4804880707de455a0c1c4b500fa396c94781830cce0a9c57a84f52022142a84ec83709bf1e1c06642a7899e12d4153829d15ea2b1451984f5010a16cc7f7868f0a162c0407280fb105620b41e58b0b101a3be420a91bf08cd060e25a807d0f8e396c947866709be4ea40c144df862a21a41f486b7096a2ab466a80fb0d120d3c1c080a50dbe423427a850b105620b4804880722ae137c7614869896a21a2846c2a7156e1a3c5124a99855226ca333c7c700fa4a3c17f886b211a12d427a850b105a201c4158a990ccd423617f886b03072bd40c18aea8ccf13d417f870d16162b9ca318351226e039434483810e7202943334e5b80f2354e03e8ac927762b5a5dace5b072e39925a8c04522d528267968807242d1f1e3e38a0901ca01f403c8ad516a203ec84e8fbd096a43542858ecd09ea2ed25a8c9bf096a44023e3c4b514120394462882f209220ac804914b0f8e42645a8908d1aa626b2846ca0922961f1c27b84b501ca23144168ef9211a20ac80480fb15763ef484c8b0aa29701e450484f7096a0394462882d1df24234282816101f62b3289cc31102ad414e2498294941301f403c850502c2452c504909d1f7a12d482984f50a1643564158a99163d414e25a924f178928268a590531f7a044c25a88c51056402484c88370fd20c4486a833315ea28cc14b868f15ce28248a88b0aa0a7452c25a88c51056402484c88370f0e1fa44168ff3100e3cb43e384f7062250b40aa8ab7158a2974271917d019a414c55d872307ca44e23bac0cd019e009c3ba514ba3763ef425a914b10562a6456b51bb896a452c4158f2d23074abc559517d8e26140c22c8cd5275627b284ec4b52139452e462850b09ea2db2880c2a90622440286bd405106d208636693790e0e0c94a0d82e505ce098414985d7104142564e1838085430f54051407d85423ef403e464d85da19327eec31102a9270e36683250e26270c3aa4bd3898a0cf2542c615045d253e22d8a8490ff07fc702439b871a466203ec07d07361b4c06cc70d05fe410c39b8d170bfa1854356845d0cfe0ba40fa9417013a307a03ec39b251e01f415084b501b246ec5e9882b105a20bc8048ef9104e2c7c93684f716162c644a7887f254e2b9c072936314e239be05c89ec929f2c2c58c887f129e03943478a32929f0a9ca0c40d9873601f48dd93f7129e12d41cd807d251e1b4c8dd8bd3105e209c4168ef910561aac58f8ea50876203479684b516162c04904860301b2452c7ee84e11cdd253e1cd807d23764fdc4a74bd3918a3b345f2494f80fa0e6c8dd86d30d562b9c2228ea487370a84947807d096a253c28793e7155a1a241cd811317a62b9c66a834f105e435c58c4bd399aa0d3c556868901f6131425a831517a6143c18a922697a712d428786b727ce03ec415900922ae1d1437f937d0a02292e5258380873712d484a850f098a03ec9f38aad0d1233541a7839b0ac21164369882b105e3cb4406917d21ae2f4c28083d125a1425626280fb27ce2ab43448cd5069e0e6c5734ba7814a4c921cdc4b50a1e12d435b8315212a044c415882f1e5a4024413880122ae1d1436f84e3052e054c0a0848500d60e6c3168ba6929f12d428782a100fa4a3c4a791bb19aa0d3c1a48aad0ac21a249f380fb08b220ac4178f2d101a2b9c8be8b010a020f4421d92cb120a460a8bec801104e131408984b506f60e6c0358141052e45f488551bb896a143c18a93871055253e25a850f00fa4a3c07d93e7155a1a2466a8349054246ec4a7834f098a1b4c916814d067a0bb429c8725160220bc400882b098a12d41bd91eb0736164403589c714b6180c7ee522d906e2e763c393e8929f12d45d6894f118a20ac3928b9d0c063f7417682ef23ce2a228ddccd5069e2ab434480fb098a044c25a83152376143c913c4b50d6e20ac4178f2d2012)) (q (ReplayFast.packedGroup 6 0xc54493cfcb10d2435441593e724822ea2461c3d1087640442fc8b390b4a18142b0840b0cee1bd405c82c504990dfe041815b00fa0dfc08988c3124e2c7426886c5057a29e47f586f726f21a2480d84ab1d9a447c41b80e50fd2452c7e18a9c924f044c27b892709ee467c5c848c381060dfc089815b00fa25ac46186c5057a29e47f5937922962e5c54e91e91189230e03e808302b60dfc4b587011186258c4158f2d2012260418a93809303056c569496b822613dc392892789a21b1415e90dd14f21bdc2d29215051e0c247e5472589ee4034569437f8106056c03e892715221c941bf898112d620ac54182fb1cde0c9c09988232296134c5a0496b9d9a23145a38bcd09020c341e8901112d52a0e41588371e5a1fa4188942d255e2a0a4c0cb7708762cb437f8ca112390dfe22c837f0dfe24745804725930626045aa8bd70e4a18944b14a9188222a445cf80c31af92e7e27b93e727552a4627b93d31f95249e041815b00fa1c048c18a9106fe249c18a870123d22314240847f1dc1249e38089269523460c46189631056431c56049639d9a23144b28963179212cc5cf48c388c22ab407d93530d1239bc4978ffd05de2a444618724975b044c5d693f717c9467e1888fca975b335407d93e7069e05045d6806b09660dec8cf9240a2df169437c495da70a14044ae5015890211fc92c4949857a1b14089937909a2335407d93e706920d3c0a0872500d62bfc4a48fc7062a3f2c26c84d710120c5480a4fc7a4822d8a4a4c82b105e20044a48b6309663f1a48fc91f22de2f944d48b56a2df2d14938882b1d9a259c4b48bcb22de4a2e9208ba0a4e33cb480490c716560c540aa815709c63bb25a2d1bf10563b345a2927126c546fe8638b2b12930c54434491f99aa4f9c1a491bf2516247c863882b173649044a44b9ba4822e6a48fc91f0e4a2cfa945d28b062a21a441593b39f96135c8b192fba4822cc2945cb2b16c6431c9454fc3857a1b14089937909a239bc54983d10876404479d92fa95273f0c549501b92da406c5e652fb9672169430286f90ac23b9a8f4c3150e0220ac79690092701406e28083d10876404496590630b4a181480d86f8a01b0c547e5d3df0a1929e615e86c502264de427b84d108c22ab466a80fb27ce1a241a48e6f02821c940358603153a2d647fe8a7929092d661778a64953b13dc5ac8b770a121c04a02460389ee4ebc8c1850d105620b47f990eb0c0525ae4b5896d179a45bc21d8ba3167212cc302903d081650b405c8a9c965b249c49bcb2d13522e02493c4f7276624dc8068927125245bc97d4937a80e2c8a1bfcaad19aa03ec9f38689069247a41bf917d1f950dfe9dd893709ee0dfc2598ac6a77724343928b20a3d313dca0493ab22fb45f405c91e8a7572b9c9d58ac4a3d33ff49dd82ef23d212cc530540995ae458c55954079d9a50169c3882a9afb0c9c27b91831afa4fde76693b990560c444344d7d968e4ee418684451af94fd69ef8ecca7674ecc5b753df90d220aa9e9c31d062e2cb29e1cb81218e2c8a9ddc315090e11fc35e903d285a29725cbc4b309562e5a9dccb4727562e8a9d9d00d16414bee59192fb16b54ebe8c18ad68c07180c39353ad829a100423a49499292252c39253ab821a442e259850906f620ac5db880d22154da69b48eb69fa33f44197912789c6449c3f053a98b621bea9a2cf2d20121d0c3a284e326894e862b186aea50f0c543ef87e7207a402481492871dd94e7e15d86f89ecb08b47b28228a70f4024796831d27033bb4429537d8d861bea9b8c0770b1e33c29b1d16310d2135c995c82b0a194c9695790170a194c5e0618d7aa5ab0dd420752d181be4f7a961c70d2571290e03a8a42a54f167c37d528f8ab61aba93fd29128663d1a936c7150e2e1cac1e386c30df149761a6834908193b161308ec4a4b71c043944937926e1c945bb492f925e2df43928b72a3070c748c1525197ea02dc5a9524f88be117413252278c82190c7eb52199f7a2afa90bc83f134947ae2818713129e102c204855d20c5475e43c8b1ca3870a6419951bfa2b62c7a041c505010646ee1948160a3071c0496a9141111e120481488c4a283450496a517d829a269417686891ff943463c990491e5a20bc868515b8e1a0bfc8025151a386105281cc633207144d61e8939ea2131df426c91348107020c03e850502c22a5c7f18b1b137a13dc283882b1e5a4abc880cfbd1581435627b84f317c10a7e039829e98ab0c743168c550e86223c8148fd521a3141c26c90ec816f12dc082831b0d7a0dfc62a84d92121020e041807d21a21c3417f9005137a472c39b89b7016e12ac77dcecd1df6456a868c0830e1a0bfc282816100fa43448e5903f0e6e185490c80cb05ce0ba418f833b1f320634635845f1f224a72868d4872211396e35e9090934b130c8194083810626944df89c1137613dc286882b201221e24d2c1051d8220ac41b88311e5a20343c390b3134a214c97680cd26be2c04052915915cd26964298b188ff717a482787230c52189c3fd429f853e04923fdc68d0d2a1fea041c50502c201f488090d505ee0c7c411882b1e5a402488482b70d8a26941a18feb0492452c04189bf138243444da4083906e1e1c415880d1e5a041472d8082a29714041e8843b2596404479d90630b4a181437a901b8ac2) (q (ReplayFast.packedGroup 6 0x8fc041815906fe01f416084150c861904389891d09320f443608243064a270ca2b91eb084a0c4460d42438e26247422e8459092a0f442688503129e090c766924112ce2e84901843706c250ac20342438622090a20ac713123a1164360941b0eaa3cac18482431d9a4a2a121c82b1e5a055c0868ac282b3020c1bf815900fa0b0411f8603082a188c36085030e26253c3128113064a0af4a2b8293031e15f488a82e70292485c121850d0a1e3b3426c84d509021d5c5e54625882a188c38986250a1a143c76684d909aa12043938757902e105a312c6230d8220ac4068757167e0c3431247579b62170220ac6c10e26506c3aa83090c4a20ac286850f1d9a136426a848108fa054c3d28813082a1c9e5cd93e7179518967968869255e2cfa301c23f010601f40ad837f02b20b0426887131716180c5ba83d1123a126422c8b7f1d9a20ac41b88311e5a1e1c85986250c464abc59580cf057a01ac0a086550bbe15b2312c713123a11645bf84f30d82506c595810d0bc1180e36087130c06188c2e08a8309aa5202301c6c10eaa0c249ef8a828bc31d541848726847f13dc1bf807d01060b043608713047e1784089832528360af43118293031e1434121c82b0f7e0c4412145e189ee4c941bf87130c06247422c823f09ee01f4041815905821b0431286230eae1434415883710621efc3f487872166413c32b86550bc20c4495080cd0486090406780530362064c04987bd03d91d5e1ef891b122e2d0c1888ecd105620dc79687e90f0e055c0aa942d021604240a287748c4b13dc1ef87550612143441588371e5a1fa43c3815702aa50b40858109028a03340678027015e1ddc46388cb0eb9180e1bf871300fa020c16086c109ee17049928ab8847f13dc1bf807d0106056c0ac82c10d821c4c3018113064a506c15e86230526063c286882b10621efc8598ad1209e297c11f82fb276d180e31286028e4f268c286462589ee4c92301c37f0e2601f4041815b02b20b0436084f70b820f7c5908b27121a243c485891d08b21434591882b105a20dc4188f2d1fe61e1c85986030eaa0c240aa80cd02ae138c0a281430216033c3ba80270ec21fea301c4f70a1a20c48598713123a11741e88503129e188c901904f14be39bc309856c8b833f2c286830910561d5c796880d074f188c8dc42c19f7a0b045a9862512c50b0616085c1220226a458342c189ee1c4c7e5850d061220ac3a9880d0582188c91d415986fe1c4c041815b00fa060c1d387270d8247448ef8fbd0c461d441848159167e180c52647278e26060c5ea8b8f0622249a301c7c1255d05663a883092906120423e918709c205621d3c37f074e020c2818713129e1b043a8830923a218ec8ef84d109ee060c0ad8fcb0c061c9c05c860d1cde03e409991d51fd6169433092d48e4f030c1268d6a8c072ab446e883e874f13dc1d3837f0e26060c03e88c315f9060e31f81828b831c4c22c891d15f90e9e1bf87130106056c1d386c123a2462c8ef8fbd0c7618fc0cf80c306123f2c51f8b21032235421d3c37f0106056c03e83a71f7a2ca21d3c07d0106056c1bf85030e26253c08683a713522df21d3c46127ce24bc8858b6086ff020c0ad807d06fe0e9c58f808300fa056c1bf872709a20e9c56b895d02261b1415e90dd0dee155434485c1242a1abc148845d0e2a247453c45c189ee03ec73786030a1a03ec7378459105a20dc7f987e90b82247c549495d89ee14344158f2d2359247e37f891c918713dc8cf4727874e2c722e0caad01f61a2473790eb0e4d0e9e2e088c309a2247c54e8aa702261b1415e90dd12ba1bdc2aa83a7242a1abc148852b08ba14c438a89850c8e2474723862d17a10e9e089937908b2335407d8e6f0282094463584a725020e9c1e3891c954f2a9c5618b41a18e20ac7668b08954f11649f38aa7123a1bfc18a8b4125f6043435e9091168b13642864b419056431c5614aa7967e2a9c5cd4a9d97162a0c4158831218e42cc59590dd0b0a42b2541cecd1f8e4f9c5bf491f89a22a0c08986c5057a43749bc86f70aaa1a2454e8ffd05da247c90a82910aee26146359337078e1abc22e891d165b030c6b5491f89a203ec9d6891e953b134454186c5057a1bdc86e855502262a7490a82910aee261426886c5057a1bdc86e855502264de4380940716de24a41e38c6912392a76089937908b233549f38349153a140448e9281078d2a0e5418b2d0e02501c27b850d1056431c55d4b2d955a03ec9f3868922f92a469e1932a950713dc286882b218e2aca461c8c31635258e766924117c24f9c5d448c38b822b4c4618b071d9a20ac58a900923ad230e55680fb11861a247378b591ff9230e22c8aad19aa24741b491ee8e4b431c99545c18a0a10442e084d10e4a230c08986c5057a437437b855512c648541488a79818635ac4c2c1c704a5258e20880fb0d26247e73782511c81230e8df8b4510564f9c7e3831527651c9627b900d275d1706392896286ff020c0ad807d06fe17044c2898717ea230c48f8bd893030dec5db491f97ea13445c9891f057a2eb22e0c5c106fe252603e8b1a8b83020c268837f02b6247c4a481130d8a0af486e91df0dee4de47f5859b0b4a485414881a10026006402d80670b820f1c0a0814702920ba4357845d0a62129c0fa84e712d718342064963971e) (ReplayFast.packedGroup 6 0x306e73e8dc703fa383a5fac12701ba04025f2c70d05fa1cda5f1c315268a43925ebc5530de90d161a2923097a31b043aa4bcd88b6117427584ed2631290e5e6807314852f364c789e4979707dc30d4bc988c63e047ad8696975b124c13e8bac976f171c0f64bad9e06068c03284a6974308846304b9f8026002c0434b9b9a0e343410582011a052e6601a80391b412e5e37883b70b7d05ee2a7803502f52e0631f907d11652dfe25d906c96f7133c9bb4b73862a0dfc8534b6599ce0e5c7384b5b870a0f0a5acc01f002202ea5a3c01d001e02ea5a2c56123551b962aa86e50d512d0e1eb8434967f005400d80c0967b0f9496d4b3ba7c23eda593cf571ec615641e14b23815a2c8684e8ec8895f12bc25a8b02954f0f4421d936e953b075c09c8086947f002c06049f9947e27e24e4c7130a0627221cfc481090a0e7a549d24f18dd2a4636186bf0a7a3f5c7614a838ba217341734431885a10c41c580bc94f3134437b4a4d8d5e4ce43544a4b807e062a017ccff005e33f401b8d08805f00bc0198d94947f28fc68f820520f128fe10382091a3527e66de8d05041641e24e1c7070e6926a619492831d8d09be35e826e93471c344c2c2ff0e6d259e22c8966930343cc9d3896788ba1aba4b1c31321911d1e85d82ca8833106420b848322e91056461882b168a105220dc15702aa121424384e109c6106c838874692bb20ac46349398e261d3a49bc0270a820f9449ac39706b124be10a93bc924f0c3c8439304923f1b048ef491b85fe1c34919491780b607140d0490f851614ac36489f8921b044c36282bd26f1242e80e90ae919716a42cf9036918f055c0aa84812075230e4068f2d237122c63d29479102611f420c44158a1a143c26a841490ab13dc28643a79e5a20344348309074e1d52410c3150ebb21a4415875c902f005c00e80bc8fff1a8c26188548ff7430c16547bd895648223c8c6c9239d1dd615187908ec34a5c8fd475b897a48aa3abc5012261188625687fe82cf059c3104603a89610222f2c59f0de5178625989808bb71c7c66c456d9d9a119e415837f863a1ef2121c4f715c9056624791788153140c64f408382b202a4281933f05fe51bc041837f0486044c84a89c3026620821bfc503267e0bfca37870d263e056c36090430e6e1a6430a8ed71fbe4b8409990f70701090e0ac80a90a064cfc38682ff263e020c03e8243123a11741bf8d1724050dfe0ac870d00fa020c0548243123a125c281823f160e13cc2f0810d1581090e281823f0e1a090c58384f31d9a170441584d31679090e281933f0e1a0bfc98f921e847f1c3407d8a4a8153090c311815905fe1c34041815b06fe044c054900505821b1415e864b047e2474184856d08ce3b34920850d17be2e8c26c843702aa31743d28251216602e48ac446782b2090c041815b06fe0bfc38680a9200a0b0436282bd0c96044c11f8309123a0f4426885e50bb6094462e843708cd179641890b3106e1e1c0ac82430c46020c1bf82ff0e1a02a480282c10d8a0af43258113047e0c242b683d109a22f7c3b084668adb4d144158816815305643ad80a886ff02a40ac870d05fe020c0ad807d0eae0b0430140d987a21c3498f85e48153090c0ac82ff0e1a020c0ad807d0ada044c06c900505820dfc36282bd07a2247411f83090eea1ef45c08ecd0bb602a4128843718b91dd63be882b10ae3b349208b7b16b61d8606680a522b108fe17382930afa3efa06cc70d1722036411f45e58c1210ec80885f90e72158459c456d8486188c0ac808302b601f42b682c127a624dc2f2882b1d9a2a4459184d909ae1c9e0868e5a8bcb40249e187430e8a138c24388b08adb1c345c88b29047e431c48e882b08b23b345be424382b20bfc386808302b6090c3b084d1200a0b043ba81130d8a0af43fd850107a23cac8e087270612119c76692410a1a143c80a8ba288cf020c089882b105a20dc4188f2d20123be43c390b302ae055424084d909c63bb45858b19019e2b9c035814101ca15b423385df0bc91fee16087fb1d9a0c443ae8bcd102f143480a850e8ff720ac9dc8b010f830c443decf2d210a4e1a3bac2c105fe1c34301c6030eea3b343de875d179a2cec35e810d24b214323dec30d062a2d1a3bac82b2772134c55c4761848605643adc70d0eb6036648e845901b11d6e041807d0eb63b349208775062a1d823bacbe327ce2eaa3adc07d27722bf23abc2ff0e1a1d6c3ab86038c0624723abc75710563b3492087618eba2e649f38bc88ebb3f2c28784d909aa11f49c781548eaf21a43ab475b861a0c545aa475797ae431c59e424382b20bfc386808302b601f4121900505820dfc28083d1123a3cac8e08499092e180c15e8727061202a4766924116b502a6133808302b6056417f811b00fa20ac41b8f2d20121e1c0aa815709c605140a1848702161d0449c893517022d942ed80cd14be094406780a9189e01dc3ad87cf05611c9e17382930c4b02744334603a49e4c2a1bfc2c105fe1c34802837f10563b342868b7b17022dbc26c84d50c56143c20ac4810ead0dfe796900906fe2ddc5b8831d210a41921bfc80d1e5a21a49769446858303ec23b424385fe1c345c8823f123a3cac24a845916c21ac45be87370966100c77d423f847e3b349208b7d27ce2d8211fcb7310560c7443441598c06)))) (q (q (ReplayFast.packedGroup 6 0x57c0a740c7834a23e40a780c711be1e2c328864f12111e2e27f93371f7a22944be923525ea254445682a52349069647c814f09fe031c46f81a50f16226c99f897a913713fc99b923520aa4e3c451895925aa252a3c5c701062a053c47c80c7270a040c8a088de834b106446f40c791f2053c46f80110042007c00c80c7034a1e2c32784191241193e47c85330a5a10563608649127106960d293a91241069682a8915246a24441bd909302ba226a063c30d0652053c9d480190a5a069400f80c7029e237c299864f064e22ac6bf8d4b0c5e08d40c893a712fa35846aa88ad048e3c220a7c8ed010623e446f93c327ba053c3118414829f053c9ef88b1130d053e45884f727be256c49d875d062e248492289510966442c0a7947c927724ec188875ca7bf1b0449c53dd8032007c05f8c1f267d4f0e282844f0032007c05f8d88a77713341e148b18c660c74458841aa77333540b053b789664af29d9c7130a06253a455c633063235fa454c69112bd1646454858b0b2222aa454c9450b1a22a24b6c96d0d22261a9d7c9610d2225ea89bc691129535ce06289529adb375c69e81fb1c31359e9b3929326ad355e25f935092d70d241a680b912d535366ab8d4d046a361a6a7c4ab226d2e6e451807512950cde6bf8b9b066e359a5cdcd6d1ae609a46a7417382e62e6a91ac449246941562649054a7570d241a68406a7531c4c9d3c4ff129d4e163629384a71f13fc99f538589fe13249c24a4b83aa292a799c4ed09d2129a2f9c5c50a9617cc79992dea13b4274285538785ee0b8a5bbc62f16ed4a8608292a0a363181c8d853818a860e5c7c0536f89921bca910c20d23bd42ee0e88bdca0d341a41a492cca14b231423f912ca0d3130c8524f15a4c207d4298826483d3077c91081e8997f0a6c0764871820e21c24d3c29b053a269a401c15f1006057452f8a5d132e21ce14d940c90e301d425d829b217604920b4c6bb053a41a478a8168900732fc7de8a708f3709446b5439f80ea162c834887110e6200c3cd839ea6c70aa45364e238352388a9a3c4f107ee45ca65fccbf2689055676f8154a68b05744cb4cbfa66a4e34537933502360ca4536913d268a29ac97a824d197d4d1639e84ff0ca218b41288e4718d2192c21c9190a66b057c52f52f58d8a0aec97a532b8d8a16c498cc2bb0df54bee26280fb067922d63c98b7e84df043445a826ea03f0d4480f50a7861e431c14d90a6a5eb13249d44419862a18ac20c841a89bb421c3a1448989b6122426e8150a5db1a24a2452db89ba1222828c4bb20a14b561bd9092a34b0dec08291a516fd4ac67659290a54312ec03a91a2a5370eec229529785d219fca3b495d8816025c218446989f611a22f0c5e110d22572945c6c30b361bea6f1ce211b7206a46f15023807a4d6a66cc4c30d42408a12dc02d04b5047666c811c97a3130c37d479785361e5c5bf4469895a11a21bec6c117a20df43a84cbf8882030c65f515380960dc214fc107053d429696686a1198e454a3e5d0a50f964aba943c43f23d94a0e08689988c4313e431048c391862022938c85128d532fe50e9073011a42f465f50c180ea43045bf52598aa6196c30c523b8b96197c30d52338802224a7c6c0471f1a45ca918c4c5205548ae022921f83ee06127c0c0371f01486e0fb8f0082cb014c2b781b302c9485e0fb803f030948260fb9074a3e301640978086a0c3071c83047718fee1dc403d476d80f61db43b887ef0fba0d642f585969f6b19a47da51df807e4d1a8ebc0412401473e25086f2a38314c435751bf83961bd28dcc5310c3d46b61c88088873f0e7c5bf47c78e321f1a3bac1070ee9467e9c1837088331ea444887a5102618ac20c51838aa20d6c8bed20b02c53c8e0268f22a2f30c0c9584781819e1df43c08f2d10020e7c0ab5175862a406a8acc37f1011455e07d84c50281452e05685ef07d50fb61e583eca28b13cc27b8b08a2630a74a2c8332a1f71a4435b90fa98cf314c38f8c66a23f1adc4b151018c2a2f9287bc6c1231543ce37986f70e560b1a0aac31d02a943ae84e850ca1cb094c10681e49ea33d444d150c38baa0f7285dd049285142be24088c4a12b155c37949358a3e15c435786f28a331334879428b82e205b4145425b8a8a24d2002c005000609a412d851902c9424e18a81051039424667a8eab072e3a5a842c6b70e8934263168d092541182e3058be4a0f301f406250718aa6185a836c35f080d419673f8e0f207708d46f7501b8e020bbc8439156a033493c75b868509e140564aa88f8a02313f41f64f379e6e02ba806c50326693ffe088885e9ffb502c2784fcb840636aa7e3c51f288535666ac8ad29f87486c58a47f9894e174c3fc4fb7821e51ca7d7c5d3083a0f727cac2df282d16ee2dd85b90d8a3eba6dbcdb7253637fa67fc66319fd3d6e9ee8eac9e073a0436c8e7a9df7073c7a14ee1a4a6008a310c3510c413b5e31c91ec9d87198467f4e5b827a04b42534df180564bd47ca8eb49b63086483a4d958a96082496c4a8186062a026becc8b24ca37c268bc701203134368f883309a134d143ef4d07a28a14f2681c067034133fe7ed870f23a133f629586ae99b340748214c9f83023c12419c7df250e20cc8048c6f88fe424a182c4b30cb20c144304c618e6a1bd437b857321c5313e35b82a91ffd) (q (ReplayFast.packedGroup 6 0x19a4336866312ba268c9ca81611c460f64213921d011e2dec19d83990cc6388c06186690cda268c4ae83d9243a02f402f808f129e093417d87a70ede3fb45e68a371dae3b340728837173a27b251bd079161d1e9e0b0832727be24e47f68bcd05921244359814101ca3b5c5888b0f146e1e9a76bcffb106a47fc6f24a37959e28dc5874e2381860e64331866d06760584218809d012e19a44ae9395250e4e0c4d1894f0316093417d822e99ff21745874bcd960601f4583495d87a225725c0c33b073219a433689a3122a155435586af0a7233fc3b78326811f4e54280845922e205849c18aad099e4a1c372808e8edf0e64331866d0cd23e8c19d80c30b4a166c6ef913d0ede058490a86ed02260a424a7c5b10b3a169c355876f922a246405e8431002e0f5c3b74919803a027404f83c70bba1dbe5c0853d0f220c9a1ccc33b04a20bec1cc4761802a006c05e43998676094c0ec82511f464e5406185010ede0c9c1cc816f0422027416f82db03e202f44a7801500be246414884970ae636d4278841f0a26388a1ccc33b0ede0c9c1cc8761028e094c0e781d904a23e8c9ca80c30a0208bc2a98bcd1dae05840938efd09e23d3c16e8f3b09420a4277eccb1189608d46224ed7828e057482e833b04a6073c128822f0aa614042788f4f08723cec48a8431071200741e34bcd86760c9c9ca80c30a0213ac1a684ef07b20f5c213931f05d204546da80df050604d40b08f1102011dbe3b081470676094c0e7825101860c94389876f045e0ba49318bcd07a20f5c8219070979b140480c476f8e263f7c04e80bd00be018c19d825103e20844389931f018614043b0894f0732094c5e684eb083e1dbc0b081352882388e1e885230b56155c2aa85ad1ed64ee47f68ea51f8644346f28e908edf017c0318f130edd2f36280871309e21efe24b893887331d840a3833b04a6073c12880c30a020c243119089085215c448a88df0e961904278931f23d6418c24585ab0aa616b47f38e23045e07ac22c8fed073232ac03e87bf09562c1a46fc6471f7e3e923b0c33b0ec2122c12981d903b612640a08161092e237c1938e231271237e3b0833b04a205341078175017a005c245825303b2076c24c814102c2088c8f380c306120c9446f85a10b562f34844913c9bcb2c241a88ae491bf0584282848b0b0a144c21e8f8920f2402a3b0c33b04a6073c0ec81db04a23e8c9ca88df02c23bf46f283271cde044c4e3868f270612443b0829120860b6c76b80a51fda2c841cc4ed79dae08ba77ec33b04a607640ed8161239a073c12880c30b5616d48f280bd23ce025c04e809f08a60e0411792cf0859379619d88df02c2094c0e781d903b609446f285ad1dfa129402f8e6f017a025c04e8381265208ba7f6caf315da1f1c57847bf8732142c41587bf04810e665868adf16062c3c1cc8b109bcb1c4c19d82511cde237c061850126c20cec128939502c21c4c9fd93f904a607640ed80c30a0227b47db8141092224e246fcfed098e1324288849102ea0574282833b04a2161406183091cde379421489391f12237c805cf811f122bd49c68ac89fdb05d405e805f00c6006400b815d0676094c12885850186140418484a72502377c73789ed041e1dbc19382831e0a16b47c488df15ea42e45774f899e4e1e045714f8193663bce06289bc8edf3bcc20f851282eb025c0a6407b805605d43b7807a9ed7006400b84ef07ae14f42aa87389e9f13c43868f549e773cac19d82510a0210b421c8161026a049c25392811bbe20f276bc4d1026a133c1c091e727c220f2711d0890a25379628084310ae213c42e98f6a9bbf1b1436083269b770b7c2784db58d923e22684c3151a110dbe1b791f72129369e90191d29aff13dc25a900b22d935d60108d69888244f26aad34b0041353e33292b690670c544194bad894a2eb2458c03911610fb627e83ec9a97027490e4d178976469a5e8c0392305242e4a0890a979313d46a741678406059a1aec55106b92a56360936e930f172c92c497787ae3b5a2a6c54d1f011b9633d86e4922b0d3448a496da69200824acc4eb22a9255601f90ba92a3086c99d494b844e4532050c0a11fd92506921802081531904054493b8976457a495c28b1e9d036692180d892430be496141678b8e059a48acf3b00410aaea2e82aa86bb00e41ae4911862a24447e6912c92230c54a1649098a3e14ac36185a117a21aba46fc505018923463be87831e5a20c446347918e2a1e42458c5512576058a456cea91bae06e467948ab8a963ad2454d2071c9122962a68bc8914722944518db5036236ea452cda71bbe06dc6f248a3835a388a44ecce50356370244dc521238122562a592de8f1734dc75082091ba50e3e1c8838e8c9f0c4c68b40c7915225d203cce9d1d42194c751402180424f74063815f02b64ecc03c8975113e2a544bb4021a7ba031c3698537003e149400c864f004224cc4958d570d4e24a434880bf1b21008632788ed0c9e031c062815d274e1c4c06386d327ba355c01093dd018e237c00f8019017e1e2c44d88a522ea225244dc2a90a6e1b4c29286a7069200441a58019234a4e344ad896d12a235d42638443077e2a746b4478b930e4e34451402185f6004401089550202479c4ad8e311139193e03e80c6834b44dc4a0414f8a064cfa063c0c711a2) (ReplayFast.packedGroup 6 0x19ac4d19395087e10ec1b8841f08464224280813d049a466415c83d9171a271c05e81cd003e1aac2b38918827b0cec19381130186140412389ed26ea04f40a083d98916124450584f0827b0cec193811304e209ec09e806282eb0cec193809f011e094412982fb07b20584288842913da05d49f9821b10ce02f40f2805f04e209ec03144298ec24e5408043d98676094417d8327013e023c0ae90dd07b2114c213c083161d0f6619d82530572094406184232112023c9ca8f2b010a1a3c26783c3028e38bca36822f0c4a352a196c33b064e030c04f84232112023c196843d087e3cac0b0825321ba133c042868f17222e0c1e186fd07b10cb619d8327013e023c061832d084e094c214816113be14446ef93188853057486e845301062e0a213c441087619ac0b089a321ba2df45b08b6b1ab22f245c1432d8676027c3b0939501860c2408d810502c2055c22087a504a21e0c08093e913d9027e19d809f065a058489e8ad306760cb40b085130916030c2808427283a10a43a584f0884f0cec19681610a2645c43b093950186109c080895c884f0cec193832d02c2144c26384a909261244245913d22e2027c48a808f01862b5c21389e116c6041442987a320922dfc14b8b80884f0cec19380c3061244bc44790791faa055c08289db13ae206c87d891d01ca0a5c505432d82ba0c24061833b272a023c04f832d064e43742138b9102ba2e0c04188d1019e01ac2b68b7d270613147fa43d9955a15b45be432d813e023c9ca80c3067605741ec84290c7e10ac1298e6109420cb4213815d0e920c245c188d1019a029451b8083270528de2598b7d23b2467c5b583510fa2323c8068b288943057426884c5084e2e0c5be8ecd10563cb495783251651109e03e8ace87b3030c1ec848f0922440c21643d981860f645ce893887b30cec04f815d011e388c06184a10e9224543b093950a0213ac27783d107b20f5c213900d0e9e4e0c8cf80bd22f61b2c363936d002e0e643558bcd0cde46c452f9173146e01f42598b6b0fa22ca251bcb6716f202b48fe474996ba01f45b044a18e9247b204fc08f0676030c04f8da1283a058425091ed099e1d267fa83d92439128619d808f013e36847118761272a030c76b84a10d9a1d249b68b9d0d620e641ec83d72706467c05e917b0d5628dc5e6c25104a60bec0c08e590acd28de061809f1dae2e741ec80bd002e0cec3b0936d0732023c6d0939509421ac49c183d722f6219c90e87490d8e1b2c0ae89150cde4b748d8855f05d2093417681e5052e0c247118bcd1fda404c51b4ed7813e368449c4e239bbe24e26d0c09f011e0cec061863f0e9a094c6d081611cc2388c16292e09cc3133c0428ff49c470cec6d081610186027c31f8251272a388c9c180fb1cdd388e19d80c3013e18fc1288429272a388c05c91d89c47027c192833b018618fc1288da102c2094c320874b0c8610a448a808f272a14048cf8e229cb34b7475f826505d1352e19d825304a2023c1178d4b03c9388e17d931f09e2418c927818107320ba435592dd0acd3686061809f0e9610a42808513091613c25cec4a10e9a10b2196c2c51bbe1bea04fc915011e0cec0618327065a027c0b09171227a144c2638b81892612449bc848f09161d849ca850102022574355879114163c74278891d26c2219c1eb83710b060a4429e82d3029a45cc111821b0acd282e16e82d5052205d4433495d89161c344d183811e3a2474505494f929e3a4204fc33b064e030c280809f05ba257409a8a6119420a0a5bdc167189529862808495084e13c24aec33b064e044c19680c3011e027c169895d05ba0a049ca85010282122c0ba814d123a4d8405d8223043619bc530495da7e61dbe098814c813f0cec1938113065a023c06185010ede25745bd921d27e604c404f89ed09e2093424b81c505212dee089850102820524174809d25ba219c1488497123a4d8441d866f21c929860f2825292bb0cec193832d0ede0e64089808f21ba4e5406184ef05aa1e9c0a380fb02623fd48ec86ab233e3a441a783c11cc633b4752895d1d39290e6918d391a7e32f44aec3970db22b8a4a7cea107ca34da3d3c14102ea48723b7c113092204d414888671e3a0b540ba432d86760c9c138827904f60cb40b0813d057204cc126806385f639bc9ca89ed02ea4f2c05e82e900c63cca196c33b064e09c42898399098e0cb21ccc70d13460bfc96e82e8865b0cec0ae8513091e44f48b8832704e20a5c3b0939501860c24196825105f604040a68e6f27960ba419986ff09de1f7c21690090c461d0c1cc8b1c865b0cec0ae8513091e122c89e9171011e0cb4061466386663f343a1432d864e09c414b850106120b441238f95065a19bc3118399281a26f21ccc399281a27021ccd0e921090cb62ef865f085a1ac41e484ef05d20bb419687e1100e0e643b787a70cc6299c8088b088f4f298c579917515e91dbe5308ae720362b92331c4f906a20f9a1ccca6d15c62bc458d8b0706a2452a047c0c30732198c336808f0a26123c21683d9243a12a49ca833b0cd225748b88ef106e2507c89e815d134616143b08309129e2e0408087a70ede2b2457a8af113660aa478c47a7936e2c1c5668a431dc91dbe3b78da106a22b9c5718ac7271a26c23b7c2d119da3c9c1558e591cc1023e061833b0732))) (q (ReplayFast.packedGroup 6 0x19de12386769abb3cf42ff907c831708ac0c5822c894312846ae507ba4e61cce34f8732a03b14ac80e505da06e474282dc299145540762988648a0370c2c19850198bce427a33bc6070b4e19da809c7190c16200a0aac31d02a91d9e1bd8766a0230f5c2ee500d890646825efc4671d912f1e5ef86330c5a2f1a5efd2a917bd402e36092732651400e27782e49fdb13bc39a46bf8dea1afc35746c98876492c66386c882ab05548644fcb9c5a0cec7364f21896a3c827d2c2bd0d8a29e27cfd0d70a193e7627784089f2f185491248e1896a238268dc2fd1a353e562ac85630df13e266938f6ba63a36aa21ac43500413d3e20082309e771a7c9994f21a0f6143a78ece37072e336a442c29d1109202643488089e330dfc41590a5118a223c2408fd510a53c4e801829b21d13c361188229289a4f8a5b0c0a11b7528e625f91fb16c228e25ecc62d0c5e2f6277ec0a109e10d768be835c915f05bc94e8229115d062e022818a9dd7339c6e381b91cf50aae1558ec6813f0aac4de809f15a52d165a28cd49dcb38046dc81f91c513b769de92910e7536f624784910b0536de38682e890ff38b443f8d209b5738b493c8dbe885b0d2c1a6842d004135e66db8d791b7a08046d54d799b6e081c6bc4ed783a64c3a75dc4f908593ad624791ce89f3212c45e842e85f30be49a042dd89f20b7272cc7090d3a1cd2715c31d14211b2627792cb21c51a1e6ec82371b65098e29c86c90046098c3434a9189a24a2c7eb8a9114f138962628e029c4702dc5194e039e024ac48154d138d8a42c41494d059c0636fa32dc5cb0cb63e7a4d3c9a71a0a08247e54d059a0a07f468945bda50216f2701ce0503f634826ffc563117521b64368ec09b433b7c4294d4b86fe18b442b86549a3f0b8c7cb82e69a371c347124c9f863a295264ec7a91122221a64dc1eb20b5323e389911894ff3f8c166407f822201fa520c4ef0e9610d23ded01d14811b6e4178827105a3be425987bd072e1b6a175c71305d5269e6de8e0303f6347a4c6d087225d262e4c6898b191d26664cc89a714fd323e1528299139d290626686c121f928e69ab8edd26a928d677581248beb194c2fa49938a9200cc1ac498d946a26344c58992946b28e451a82a3148128e614d898b147131ce2af821d23be0ffc10e878f1e6a073c1e24bcd8a8e06e475a4b9d8eee3cc47b74b958a3e31ca22dc45b08592e462ab8f0d094e16dc2618374971b05bc16d931a9703130c2534b7d84f2129a5bdd27d250a12ac2588a0c82a742bc0a94a8da89e2a325bcc19705252dae2618b610d461bca5b1cef70e452d862ab855520552d7636084c904b22ca62aa86fa953b12fc19e4a8d9eae158c52646038c061872521c139011928de1d8914893330aa44d3899894171c7c65a49df83c2228c50e49db99361c7c64e417d8a9e05f24aec4990916051c0a0491983a6062a488c04128d9206e2a381ad0ade165a40ac3910119116e2b8845a8f4f117422c85550dda1ab222dc45d08b6154c91c47618cbe1d262e586488e8319b437d413d8e6204f2254c1db04a5128613488c88857309408f8bf88853122c9e24399873210a468982011a3510a610582031bfd0e6668f8e0303fe38aa16ad44f205505d63169128827b156c4b3413b820a2a1a04fc2a5145d023e28f85210c8d018e19d8063064e027c8448939092e1c4c061841f0a0213c2031c063017a025c19d80c30a02027c20f813b027a1104128828902ba0bec214814c80c704ec0618501013e107c09e833b011e1104128825309e2125c24c82890a22018402b815d05f610a40a68063043609c40f2413d813e04ec0ba86d30186107c2808289027a410c1cc8f2113450a2622c84f0827b05d42158175013e04ec36980c3083e140427886ab196904ee0ba80c3013e107c21190890a020cec276813b049a094c220843f02c2044c6dd83250e1a04f40998131026a3ccc14482d4827704ec0de81cb039a05ac047809f2112030c211919909da05d420f84930a020cec6dd870d078e0604128844102c2044c16a44938032007c05e42d58da605848ab86ab05aa10ae03e885c85ab3acc70e82351bf904ee061809f0846023c09d82d50856079414382891e650b5604f833b0922124c2888161057204d4505413b813e4e5419d80c300ae128409d80c306764e5404f8057094204c40898a9d05aa1e9a250c161087a02220bac09f211205d449c81750186027c20f8501092e20521ecc4ab0fa10b76256908282eb0cec19380c3013e107c2119089011e4e54280817508b236ec27886ff0e1a0b7416a83d902c2110425f843d04a2094c8cc842b09421bec2539351022e0a1c05e8089003a327c0f244a186121acc6ef84a10e822c72250c88d0f063c9c067442b84f209ec79943d9822603ec2628f3304f61e9a196c467248105d619d83270186027c2119089011e4e541968175088210ec21f866b02c20dc44d190dd02260f640728147026604c409a86ab0ec210ac2508af5172a292403b915889432c1c58791dd15c510ae32883270a02091c8cc842b037a3aec7ce84a1094e1acc3a484a88ec3290c69847498e920f947088df3046a3a5a3a4ce191d5e08d46fc44a995ea2f044888a8c8943325460a8b7b195910ae0f2856710ce007c48c43d986760c9c061809f08820584089808f21ba) (q (ReplayFast.packedGroup 6 0x1dba3a9c5f319ce34a40198593072239f42a483e513261fd43fb88470ef61d4c0fb82031c1e3d046f7876f10ce39ec0d9856f0b2e35ec329884b1cfd219e33681cf049d1dbe1a78efb07811d4e0b38505015e35ec0498e791c1e353c0318f411cfe39b411c8dee8be734a42c983910be639f4345ce7902ce14146bd8d4f25ba39fc7078063046e39b22f9cdc719ce0f9410488b11dd606ac6f785f19f4635ea2c9c5931c5917160fb93bc8b27219c3a988670ca2164c69481670a0a39f473c866d0cca112c73d8e7f0b8a17cc6e382090be239c4020919f224a02348c79195048e092c0eb8df114be394490289988be707343b7808c8be334a459e81b7034e290c72845939a52219c4f3865102ce141473c866d0cca39fc2c984110895164e2e28e7b0ad6150467381670b2639c47a28dc71dd6082444a85f325921eac3d99249104a1f7441586350b2a402499045938b8a15ac2a0802707ca0e5c49b893d0fda1fd41a28825109e211c31a85f10b2e164c35b84f703761a2c7e9486782ce14148bb426b8aba46aa12fc3e51cf20ec4738419384d6064a0b3c8fb04be059c716815f0499059e47d825f123638b43a9824902ba41cc04686511cfa219c5458e0f02ce339c0ae8dc71dd606d43368e51227a0b42545c20d15163baa433ce7d02ba41cc0468ce70ca22a7c707886702cf086c7a28d2902ce39c2433ce0f045e02c46bd806310ce39b41198dee953f39f40fb9073041a083c6e38d29029a22543d887f5151639ec49b8e7122a645c42209316951719b473c491b9c5a057c129425f91f6246c12f4a39812e35ea48dce2d190e3224123824b1f9645b448d8a391cfa19ac541861f22e244f42ad8be89473297c51c8e0f040635ec7d88d289473321c644883b013a35ea4f3ce7d0ea719ac73c425f9c5a23ec5458fcb11f6057c12881f70ea6099c4f38fbd02ba321c6448a9f1cda208c12f84f10e1a1c5438b8d7b09264e548c78a391cf6433c5b29444a19f394489286f51e062b4a51cc72b147247ec5f4cd591d01097e0af8be904a20574277900305ce097c107814d1af64e5420f917102013f2e8b6917c8dc31b845714df184ce069c0288117032a0e2c6f7806903b6073473d92371b8d1d4e47d8df11f962a2c3a94fcb864e4f4c736475397d223ec6438c890e2613c454f87130ea537c60ae8c871912469c38984f11f963bc48678b6105d237c48e885b5152a430c00d8f989f97321c64491a70e2613c45f48fcb0ea71d4c8c5841d0922144a7e5cbe9234e0ca40ae8c871f95469e194832722fb0c447364fcb9be244f46ef87569be30ca416589a91ca1279e0eb81cb03b2070c6738dc71cf637bc2a3856f1be123ee4f388fa970f0b7456f49e79c5a2e1c125815b1f96279c8be8fbd248a0c748d0517d863a0c5c5a78fe32305424e2128f0a91f738b447d8b87a2da39b4188831d22fa43dc5c348fb9c5a056c84988fb191209141a08fcb13ce39441c18d7b272a4d6c67391a7193e06bc0dd8def1f4639ea8d3c3950bda1c4c248908912b20a249bb48fb990e32248c888fa979f07dc05d49e793ce02346738a4580e629124f3c08d1322279c673462f8c5a18bc5e75093889e39e2800c4832125294608280c50552400457a4a47948e29428d0cbbd018a2fba8c1cb33018a2d2a8becb67018a2e0a522c0751489279e03b89e691f7187447d8e7ca2ef114c73c516d80c635ea5f4c44d1cf12a7e6bd80631c592a2e778931691f72a2c5f488fb177527be4f780c514192a2e8b68a9f0bce2a2a8b9c5230a6218628b7c1f704a145b62f485ef1771435ea2690d697ef2fdc6814b8b8a4646e25b6c5eb1a792da65b485e90bd62db25b4cb8b0bde2da274dce9b1591457e2f78d3ca0db394419c8e6c8e4f13143934bd380460f1c929472797a640ca18dc31b0e4d087e110821f21052296316863316e1222e1e8906c90730f1c45247c991161f2441c507f85ea41fa8aac62d0c662bea5bcc6cf16f145360c085a6a2970604118514183de07c44955137a40208c2790c29d1e4144c6029807aa16b08441734faf85fa2f944118ed48dbf42d436f4a0392c618b450148a5a4ae0b9a137c31b04dd00de01b88a49be306ac6f84bcd89d63eba457c16b115d17d62a085f493170ca44c54bad89322eb2015c02b1799264e1f2899286d713141b54d7d808e48ca4bbc43f12ed256627389588c7718ec31b863f004214f2646cc8d1af9438618991309f6f127c7db428d82360a32867c4eb219d3d4638b8f5097a719fc5e94f0189721b7a1cec39d21c20cc26b3cf011acd29261528a489c9f03d472751198c7207c4808510b8a021b3ca3844358846129a11ec34b069a10d20c7c18f0479440e1af840e8cc319848ea50fd89861a8c8b7436b81fa0daa872c31126e53c4e1878f12824b01cc15281249f9b18fc8e84d07878e341a443c44521c903b64438fcd01d943ee22c944d1ea943a62178020a1cb16bc9cd50d79ea61862864c1f103de14f401186cf25f134361888d0ca177133c8e4505ba0b62af285cc1fd1a7942c61898330a1530a948544f078af63c1a1b0d087081e102c1b09176a14b10e43584d03894e16046814f738dee3dcc37d509fa85e0452037c06f0f9a0aba649c62319254256a1387e4a10f184c97750858616470a2d3c51f0b4e4e92841c43921fd) (ReplayFast.packedGroup 6 0x9fa48dc45d0e1e22cc3a848fb93ba0a8c59248b38a0636ea44ac34b069a43a2433c013241d217e3869416875341f41d4484f8ab62f5a426c6111ab9212e1048d288fef1fdc98648478cf64ed23fbc5772606019c3fb41c583720712252c1f703e9115625284548de30e4422946e980b2217a045c6e90de247c4878808a908b466c39b482584ea129a0c2c187030a148492f47f780ca16ea215c42b18e104a62b2804d1ec6091c7a340dd81ba04a4080476f8ede39d23f8c19d033e004c98a477b8d8a09dc37d477788b22e023b7ce0b03fa370a2f9c5d7235d0d1e02280b90be61d2c1a38ed725222a523b2c5d31ff916562b785948e373f1476c847a8dd71a0436846d58dd6129a31ac52b0af224d226dc4db1535186e0a38967149a19f427845f583c215f49d245f3808a02e49a345f18576465a2e3c1150521164e852848f21b5152e36282c680bf02fc02f8f608753160c45943739c5e0ebc8b8408b811602342688ffe80bf017c05f425f990a31f42318c2484070e4422641c5872e22c20b3c39106e5058e0fd81628087172c32f8211282e1c34389808f0c3100ae0158d7b211239e201ac1d90682094a015ce2d006a00ac6bd92dd20c900ae7168035005608740de81c4805700d471680431b8e00ac6bd92dd02cd071673c866b049d059e70781fb02ce34a2015cdc7006a010c1ef82031cf6151c12f8e0f005637bc0d681671a52034e0b192a325b100ae01a802b19ce39fc0698e2d038a28740db8e511af608dc1d48c408057010c1ef802b0f621de43fa816304b6152a12fcdc70406034c12f80348a9739c42028d2884bf371c73d804307be4c747a48d29012200c45ce80ae8407371c06980351c5a19a4101825f034e093a12fca1d038e4192101c0351c5a4b746bd4167880639e2069c0351cfe38b402183df03ee088c108860d1a52383c0b187771e62419411b8d7b1cda3e8c73d854725b2069c0db8f871ca100d67168e7d006a07dc06981671c1e07f4934416783ee41d40fb8e7d190e32246e382090b8e34a2069c03503ee39fc73e8e2d00860f7c0b3825f1c1e080c694804512a239ec2a0854b0daa034a2a5cf35037a40ea12fcd7b1c5a321c644875282cf371c73e803503fa383c1048d2903ee322464385c681a7339c0b38e70806b39fc73e8e2d00860f7c12f8e7b0bea21343f8803501a6339c2a59065039a488410685630aca3a047388f6928be36722a5c03f039a321c644805b1af63d649ad808b260e044c267858081a700d473f804307be17d44278779109a1fc46438c8904b639c40698def1cf2419411c83f31b7639b2069ce2d00860f7c0de8f411e6a383c10d8d290126009c05740359cfe010c1ef85f5109e1de44268f311c5a371c0158ce7006a383c6bd81631a52034c81d416380623e0a069c1c500ae034c7959374806b010c1ef85f5109a3cc46e3802b19ce2114329816f0a9637bc0d6881b1b2a22ac0b183911a5200d46bd8e710132367402b83491ff246522a5cdc70056339c71681c51f7610447b88d288823083c555425f9cfe104412f8dee882338b411c8d7b00c639b212fc5f11c59059e5b2825b1da21a2a09fc3af1e89010e0b3825f027e38b41118043007617ca021ce2d0446010c4a5855f037a48ec022916b20c9010e73c8dc71c5a088c282866b0b26113c9e38b950086172c91d855b0e6a1c1c323404399ce4f1c2088e7b0446152c2ad8cc71d021cd473884ef2762025c05d80431b3a05ec90593808a97088c6438c891ea6186a208c223190e32247a98fb4875309dc736413f84be059c2088e2d27a214146e3854b1cf2069c01d8c87191218d473d81b7035a39446f791f1154a016c09f808b27fa0ea413fc27f094d152e73e85051cf200ec9e58e0f03fa152c31a8e7b0e360e441d88e710ef6058c73f87b30fba1a2a38dc4530e364dd46bd471b8076091c2f946358cda4a6a208c25f082218d471646d5834e061231ac21b008a17ce51c80ba8823097c0b38e2d1b8e39f46438c89082207dc0fe8e0f0b8f026441d44119b8e152c67385051cf2164c44a85f30f561ecc6be8047104a1d943ee8e7b2796383c20883910edd10462e38e790a0a4494229844b1d02194433284111db639fc27b871b0ad61a2c2ca8635096608dc36a906a8b27371c6738c871912069c77581ab036a19b46f78e51089e114c2bb8b97175a0e0c2c984a68edf1dbc345c65325e117ce7388e790a0a339c2a581630f661f742f9845307222f449168ecc8be7194433686651cf639fc1cb92f08b2709fc932425f84be1a2c716425f84be39c42c985f3076239e22f9ce7d1c5a097c7388d290b2617cc0b38505190e322473c8d7b1a9e39fc3a98e0f046a37bc0de8f568ea7083404e883a8be738b46e382090722059c2828e79075e39ec7758d7b1a9e39fc32992c884bf38b43a985f304be39f42af821d23bd097e3a985f30b260e44694825f1cf20eec73d920913261fd442781670a0a17d43b7c77b1cfd1d4e7168d290b2617cc3a98e7d02ce14146438c891cf219ac1dc876f1c1e1dec73f8d7b190e322411a8def046e07147ac8c411cda0a1c2c0477b9a9e35ea3b7c21123224faa1acc0331e6e0d623a9cdc700660e4412f899304121fdc3bd80af012248746bd45f39c5a164c6438c890be61d4c10e876f0cd646449ec476f843a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc0a4833d0a5614c4363870f0e9e13c420e8bcd00164d94a304487890e1aac0ae80bf1f7a137407482fb0c3a057405f8fbd059626a454488ff1ccd13766ac87fa890f41cc05f941f02ba03a42828fbd09ba26a424389bd15c6469457e4487818a121a26ec2bf13cd121e56c89b309f62ba2232c51f2529104e69084dd1c8902fe0af80be87db20141f340bf85fe02fa1bccc95195a0f9460a433590d21df49f6421f86f2207205fc0bf066a087c0a5815d01d20fb417d8a1b0c3a14e44d543ed843e104c39f83ec8827052c074841287db05744df421f843e44f40a5815d07da286c35a885a87db44f4220907302ba119424389d513b24e8c407880705f60fb452f4487a27a1104839814b02ba1ad418a82fb1336121c4cf446593c227ac4fe831510d20dec3be881d06c650ec97a899487d702b42f581fd819a3ee41f540bf866a02fc0a580e903fa104e17d8a5f0c3a2da4a1841fd817e07f417d814b01d21874209853914e1104e4018bf3015a2db20fec0bf01d20bec30e814b0e7e200c0568d3d0bd62c5a05fc0bf043e44f4220814b01d213fc17d81fd08b2359c3f086b914e107f630186b514e102fe232821f227a1104839814b029203a427f82fb14be02b460a87e11a32104c6b38c511a1e002400581fd017e35ac3358d3c8827046c563841315991b5e6758cbd07ca33ca35cc0ad1a0a343c68c866b21711ad605685390cd63482301c44120e603a427f8803015a305469087e10cd6346469e81fd1a1e3d146f28d308a7302b48af44dd87ca38da25cc1ad19950cd6074833508ca2bd2244c15d1365087e0af815d043d121e1bd93a3103a204c243888d2259087e10f8ad3043e26bc10f828d0669104e1a8807514be02b4209915d23c233aa209c07506a232f48a48d30843f087c2328b1c866b03a4564421f81d20bb410f85051485087e2828a5081d30574074416986f612e408686bb09122042074c15f02d203a44d7416985fe03a4209816909ba44f421c865105f6087c19a89c0843f1b7c50d416981d226f477480e90826087c4d88fbd0f361aac4d482cb1cd605a49c4421f8826194407482ed0a72087c35a89fa843f10e4720821f0c051ad64fe89ff062a263229cc4191381137689e84390d82415426484ff05f61c4c49c82510a7218d4634911c882703a44dd86d705b3111c87a40e985fe1374264913d087203a47748ac705b21b0454f8aca85b33ba435a80e909ba44f421c84c9158e01d4461814b0ca213fc17682fb14be17a420985391ace266416c8d6c89bb0bfc0748ee909ba01d440686b911121aac6ac8cf710ce4ba46c847fb8ff60afc735480d9dd210e41e8917119da052c204804123b11ae635a80e909ba1ae417682fb14be104c3cdc53902921c5454e46b980ea45645c944dd9dd22b1a074c0e90d6a44f421c865105f6030c3cd433585f60bb426e40e981d21ad417686b9066a041440689359f7a3b1a444c53902921c3c54e46b985da0cd403a86b91639203603a84bb14691ae618a880c866b01d425d82a9066914e627f9171097e052414483f308e903a617d8ee90d6a1b8407486511f7a0b2c35c40e985fe0bec7748ae509fe0bb40749171097e052454e84750a4614ac29c853107e64d4483140e9954a03a235acee90d6a222449a8b5f0dae2dc48d284fb25420a5c5c485850992475249ac8890d6a24d489e84390d8213247748ae115f62a7e8d2902125411e5e082830d0f2d2a2617f8fbd0d563f0c16589a91cd524d64448ee905da2b8403a89351629222622386b5283e3ba45448ac700ea2222544c6b520aa111c7de82cb1352398a444cced1b12219c97446b58d6a415458c86b520aa222235ac6b516321ad4444c2ed151222245684a8985fe2c5a4a6d38d16291ad654f84471dd20bec8b882ed0d6a2b5c0748075126a2c72074ca8917462eac4a680e88d6b119435a4aa58e022b8c18a8c4e953f3ba417682ff15ca01d454f8ad48daf436c2478f0f087245c41e88ee9272a052c8ec44fb86f612f408291a52542204436b8488873f01d46764335866a0e7c2c5900d0fc50d1627d83448d6b2b4c17686b491872e4c5ba862b1185180e21c86028dbb1b7450b4a9f926a2c6a545caf5018a2c72526d2c70b31203684a83308c07052c301473f85da222202ec05900ba3c4226ac03d24dd104e56b87010bd218b4827885710b220348048ff30e7e496c24184d509f6104c5b74a43818a26ca51cc0c513e90afe15f8ec69327264c56948a5914a2dda4f3cac7159646944d7499988b2435a43dc5e9285a403c26c887a9297041427e83112032138c80746b1857a43ba301c4ff07a2420c30185cb0d623d4a49ec15d13811f8616c8efc89bb0c54380833109ba1f7c3f0862b1e5a3fcc53289b521da17a426c925a91130c5419887df1e5a4024896848702ad1ac624a86b08dbf284c27f82ed08322f8c4fe862308720f44852894b029612547a9860284f709ec5be46dd818a27ca35cc2511c4d1ad618e888888cb0bb449b434589fa2baa074c2a9210203a427d8691097a0cd449a86df0fc21f8c35c86b51df23fcc4138465127a3bbc36e8545072e1c141a24889a25e1c044448ff3127a2b324c9c0c51591252e0a59082927b13eca08493786fe1f7c8584935897a0aa40828a348a3b02c40a3851c84ff11c40a6427d84fa) (ReplayFast.packedGroup 6 0xab218cc4531c810bd66f68ccb036a36a2156c2ad05ea0c6417a815b055a284c27b8a35096e23144158479146d0c665a5810d17da44445f742f5855a2c3c0ad82ad26ba0bd41908aab0632285c25b8a06863313dc54442ad8eea01f4933815b15d2283c08382a30eea01f493385e3055a20945f892b3218e22d45d242ad941e01f43ba815b020e0a8c9338301063241b41568b130e3a45a2507c77500fa499c0ad8a0f14220434543477580fa2af403e80c502b6178c4dc810705460c040398b3d04920d0c18481570f4635dc824877501862dfc2608aa715b12cf603e80c526ba0c845558aec95d32d345a7813b13952abe3e88bc28bc7178c0ad8b7b155e2c3c0ad8b7b0bc62abc42e82ad96222af44dc82ad16252abe03e90d50a1620ac8048b1b1582415c58e45e382b601cc9ae82f506422aac19086ab155e27bc8c18b0f10ba0a8c2f18e54955f0a9c03e8a889557493c3898e6f123a4da2552c5e716c63f82544d325158129fe18e8d6094b716849be46bf8d7e1bea52cccb5192a118c6144a5786960d241de43e181020f824f5d14b13d52946411818102fe2f4a521c44522052646039907e85eb0bd44c84a3d8d8613349534a398352331250cc29318b2315c68149d39baa39940da8cf0932301cc4e9431986324fc2153c4f5054d17962ff8ed5208a17924a0d455161d20960628bba8f33488c8de8bea8c23012c4a0407386720d043cc80730e1a0bd498f8d5524a60b9c172867f04ea268c7d78611042e0e0475b82b7279e1ab422c908b08de0e3463584a68f33410c0394317a49e2092166c38507121132039c15f00e509be51c8a1881930ffc7a74073867209bc0388a2b062e0b347de82b704de01c41a0811b01920c740398cd11ac22e7c90e40c9820a046c5f78073155e1e643c180c9014a27b40728a511ad50b3618b834104de046c03882cd1fc64fbc719419d833e06742958f7e862f09bc18b82b506823ef47158e32862f09bc038815b0682264418b89ca94772eec0628bec85870b0c4f648e180fa28623e4c0b923ce0b0e7b28049045109be16187c904de0adc038829701063ef408284b711c2295c8da8a5a91c304144708a3d178123860828a3d155e2f1418e90d085871f2413782b700e20a5c161810509ee141c4158f2d2012290c470885314b123869908a328f9309bc15a89bf04de0adc15a808305861f24764882b06fe27023e4c9f511c227c2161cfbd04df01c414b87c904de0b0c51d810501062cdc51ec4f526850b0e13787c90586020c4e1c4b7138602dc27a8bc4858709bc08d807114fd09be3e4826f02b62742137c7c9147a01c414b8a89058626541378a1a947b01c47f18a888f93439c7f187c9154a01c414b84b7118a20ac27b921100e60dfc51e4aa58f9211e625b84788f93439c16187c913590c5e0c883171bc231046b047c9a1ce0b0c038898905863f8c14b87c913812a260ad82cc94a3336c8118d9a84df064413747c9821a1f2482b4a4389ee484a51bc37f16a928d650c8725139d284e9288a16940f2d4c3e88bc09407124c4b649ff904606040bf904b108e47bc84f828e921f098448749eb904608b411881ef03e205fc29e811516f1279e4118ee093c7369c57d49d586fe2c624e1c50b10563cb4957837f16ad26ae15b924c9353194c71e4999997a348c0dd8d38931b1334830486d80e621b24a5cf151a3d25067a29136921334e469186d91a7d23ee7818e50914b194445248c3a8ce23ea444c31314051b26364900490b7278c51b42bf93520afa419c45f09e11a2e2a0868a86e70dcc7a2480f822e50e2406c717223104766aa811c86db1a941b6426b880a09aa402c0bf13851fee0b790c88fc3175c5c646c992821b22191c323191d1e6e264907a84c714dc131479798e638ba39fc90923f119d65ec8c4317e50db61b6847a89130c542444487862a121a27dc57d0ce9122619884878fbe20cc796900909b2135c7f24153a0523f540a943eb89861bca1d3c4f5015a427211dcec91dee3b24416880704750cd62f78d3a81d32bac3488af0817f057c17f80e9090e122419a84c907d62b241d380bf20162b5456885e70d8213241b78acd1d363a52244c48701d244f41d38335089a02fc36084590ead0fae27d80e907d602fc24386c1066a132489e83a7089a402c24486df0bce32b43ab46df82ba26ea244c4fb01d2122227dc3eb066a0e9c17684fb12962b8435cc0750d6b0c44301c0cf1e5e2a6a27dc48701d244f41d38335089a132405f900b0d8224e4212860287d703a41d3833502ba13ec50389eb142627cc1a883eb05f6200a27dc335017e0bb457287971f7a2b0a19ac4fb1de203a424384c9017e0e9c80580c30c061b0417d918b04a20c2419a85e71c890cd657d833514d5180e17d8aef11fe09446b2453983ae1bea27dc15d137e3bc405f84870d8203a457981050a722bfa1d3c0bf20e6121c0a486c101d20e9c5b5935518a21a6c00784dd8c764f7a1d3d073017e44f40ae80e909ba0d1427d941f00421b044da89b1112e26cc1d389b689f702fc0ae907309ba02fc360913d283e41cc07484c909f60414301814b153e1ad417d8a648c072b6c29cc3cb231113ee56c8a9f15d11376a0f86c1099213721d3c351095a3b0c1d392ed152913765728aff153e26fa243c487017e03a427f845922e2)) (q (ReplayFast.packedGroup 6 0x81c70c406780ce09f2027c113098a116407a823f221e13a40ad804f0572093417e825104222f92128c2e704e236da027c15b047e03d40278e25049a065c04285a303c9013e02780f5047e11642628113221e13a4727815b056a0e14367852d0a56147c17e825105024c0497985830b46094a15ac6cf0a5a044c5bc82930336093417e89e684d733c40d58df6847f056c11f80f5049a0bf402782b484a30bf43fd8db6847f03d408982b916f20cec027823f060e0ad211fc23f05721b3c089819705220b4c5bc423f81ea0944262804f01f6518411f84e9200903f661d8ca90372300207acaad0226116426286cf18d6129c2bd9281221e03d405f910b0e6219c42288e4081eb1b3c0278113098a116407e8e2506320c6c149829106a6443c94084a713be0e3416d852f0a5a131422c929d1af209ac91884750e5a03d482f43538d9e044c22c84c506360a44149910b09fe30c41a98a1d13be16742d1845119450d4e16d8c2e86371b3c2c0819717ee311c50e43198226131422c83190b0209dc13984e905c90c6663582b901fa389408984c508b24a0418c831b13f22874661813702990c6e386804f08b21314089910f0d9e129c1c68aad0a5e14b475e8b45004603d423a83fb10650c660278459098a044c88786cf094e0e34556852f0a5a1cb418c826b1d7a426c23a431981fa0ae422c84c502264a04712814d026e330c6938a1c81fb0c6407e84e90e6d0c660278459098a044c88782b581f6479c9c142619c7226a471d40fd8c2a013c08984c508b231ac8879382809f03f4027836b10d509562438b1c81fb0c1c07e90770e621cbc05f836d08ee013c22c8113098a098415c831b0b7a1a7415a836b0022003c0058289063214f42ea83d7089619bc12a8e408637013c1b5850109fe112c65143198a52442c1ee430387a6102a180c20b1c890986262826084db001c12742099bb63ac41048d3e84c303f44fb41558d361e42039c6f51a2641647f3898c800f001c386815512420c0c039815f2086268c6aa931f0c161a6476a8301147a0cec18c423d892608f20aac15f02a90916871863082ab0554122815b0636001c8478bef141a041442987a521420c0c386831f22f20b9c64d8be6848b001c18d908f02aa020c3cc415580fa0d4c122815b000e0c6c847830300e60ca4386831f22f20b941308453234227bc13686b702a9114e6aa80b90c2a27aa1a9c07d02b601cc1a984530676389a229c0070636423c0ad807d00e62a04229815b1169114e5088beb14aa4684082875b0d12346a1aec4c51eae3b2c5ee923086370d7418d815b08a6057c5a5445382be001c54b89cb24ce0414229435d86ba0c6c0ad815f000e1c3454b810d141a2fbc35e916922f2138c3e98be686bb0c6c1ae86bb021a057c229c0070e1a03148bc9101177a450c5dc435d952e001a18dc15b000e01f418d89cf01062cd4764882b1e5a04144298a9716a90c6e0038a9700fa020c3ba84b7016e2aba180c073216a0d0a161c4d706350ab621b888a851732749574155a2c2138c0aa400782be001a124c85710c24024814917f08fe3f82036d0171535001e03680071621054605a942480db0ab40368249132101b6003815100da0dfc42b847880db054403982ad063e0a2c180806d0646280c36284530236001c0fb83df1cde0b0c122890f0ed2118426187ff01fe3f2437d932f107211c42bb8a3d011a29146628ceb199633940d4835c8ed3046c883928d017a178e18e8d80858739bc05c828b0d8a046c161811b220e4a3405e8a7e85871ffc07b80ff05863d3484589e703de0f5405187170e2a0f1c061872b032e44148b381e6858702e448791410585114e00385e282a3001c1568323162501b60038769161d001e003806d02a20ab418f8073277e020c5ef8c55177d05460038453163d01b6003806d0106056c5ef89f280db001c156832302b6286a003c82508a621d427b850710560ab4039831f277e280c1bf8073063e4efc58c84f70a0e20ac796810502a205140a184e309c20c7c03993bf010620dc3c3882d1fe6201c18081f7065221b406780cd00da02940038b0b13da03fc07b896b048a28ca4b5c4c305161b147868f951ec63d340118a5103de4f84116400795ea241c481800691c32344067487590ea119c42a487588a6056c4e048258106114c3b48799963a2f7c578477582b623845ef89f08ed31da403e8b108ed31da403e94548ed3209473780ff055a0c7c03e80b902b61b4c180807313861da4124860d12d608c4521877513fe1e444f5477586a62f74522808d19c2337438f8ce28ed3270c25e8e6f01ca0ab418f882508a601f40ad8073132209141a990cd1cae1da464f88750f321a2481887751619270e229807d02b60ab450888b5863e01cc4c88245063a0d4c72b482580fa0ab436986ab10ba056c039899127aa39aa3bac6d30b7e023452283531b8a337a2f1c15b1371114e7de82ac84db09b45dc42ad82be0ab21aacee320a10ab61aa8453055a2d340418b3717be2d5a229c355157a13dc1aa84530bc61ca625b84670a15178e0ad8bdf01062712229c355055a2b121aac45306aa2c4223ccaed02ea2c321aac3550e02458a1aac2ad08a62c4a003c4f30bce1ca41f382f106aa001a229c453055a020c23c89c288a70ab40ad808313822f7c4d942ad9fc6) (q (ReplayFast.packedGroup 6 0x3f74957805502ad02264dd815d161a0ca436988f311de094c0d3831101062bbc7648b21105620dc05380ab1e5a1fa47ee92af02ae0ccc02ac143055e042c3e6402185f6023200fcaad27ce1a247808ade8033004439d884f09923182008cd55003e00440a793531aae0582008c021000e007c0a78349002214cc2968525003233549a88d570412227c260821f128605cc04486190b6e483403a8cee804301f40a788f8803f007c01093a91405008600f83990041007e6aa814f00420d3400f80550176031c4998931125224943488bc9124608840bc92870c460692110cd55003e031c499814f126224a434880bb124a14dc29286a70a66185c823892c834b02ec02a814f1aaa14dc29286a700420d2474c8ea51afe10fc99640c788a601543e380bb00aa053c6aa896512fe255c25580c712f23f8441890b32252188c11e40c780aa053c4b284ab0176255c6aa897f00420d34462882b2012031c9438947202a2f22063c14f0042188c31f89830e020c4c3a140bb8042031c21d93ab1aaa053c80a80ba818f14cc2928d55018e18641ef814f01720fec0d288f90a6e053c2928d550d4e14b42db8ead1a7e015411084b50b22142c0d3882d1df208bc4bd8961128a32bc234422f86923a642a281f70b160d6445880931bb639241068e1c8443355427984f712d1031e0a78d55202a053c00f8d550a6e1494353842d227501560a78d550a6e1494353897112ea031c02a822f12de08842168eb10bd20232110c14f1aaa08bc4b880c70a6e14943538e4900aa14cc29686190446084411083fb107a4834756422f80aa053c4b88d55018e00841a480bb1dcd01560a78d5512be25c406385370a4a1a9c4a9805500420d2474c83511d4a10fc4a140bb829e355429b85250d4e08bc724405592a6053c4b88d55018e25d429b85250d4e14cc4b78617208d007e6aa80550412053c4b880c7000e14dc29286a7004214cc296801f02e618649d584371d4d007e02a8d550412053c4b880c7000e023429b85250d4e0044299801f12a602ec30f80ad1a7508264ba8007011a17a42f7896f02e6254a0d2cd55029e405202ac0070a6614946aa80550c32114c04693b3041214cc2928d550c3214dc0a786a70042497405293ab086e06946aa814f0bd225f44bc8961128a1adc9d78ecd0db61dca104c8b70a6e053c2928d550d4e069680a8eb080ab114c29b85250a76015431d85ec80ab001c0468537029e14946aa86a700420044299801f00aa10fc0fa81730176187c225841b12ae2bac12586910312082202ac173034a001c0468d55002214cc00f85250176187c02a814f069225941ec895680ab001c00f80110176053c9a784f7011a14dc2928d550d4e0064285882d1fe60154575895b0d221c0435b8f850db61c8c1058cbb02b6022202ac0071aaa02340a7901500a90696003808d0a6e053c2928d550d4e0044299801f128e06940b980bb0c3e24fc056833488a73554480444b8692253a0b9c17300410f660568d2e8733110448a421f829e35cc4b8414f843e23b46ba814e843f14141cc414f829e0f6444c414f9406053c1cc8a0300420f6424984c921b623d41a4844b233a087c8058453124624cc49280750bce3302229c45308f22e6c35a44798bce3632229c6b9127d112e26483d90042004400c8087011210f42da8a56885b02e492e43fb80420d241a680b924f50e661ec821f02c10d2e1038dbe845f19ac32f842c843f087c7f183fb043e001c6aa8fe3045e2d64127802106920d2c773865f236d08be17b8007069200441a685330a4a0fec0c483990c3e18643358408843f001c0088533003e08bc10f80bb03ea106e003808d002214947a389a6843f3f8c10f422f9aaa001c01085330696007c29280190c3e186445c80bd045d0fee1258a0287b3008428093370692057466a83fb11da233447283d911b50fee0ae808311d90c1e183808c873314cc00f81f5019508b61cc822d01190f76177892687af38b470282011c890db6153850c845f00844b6843b1129087e0108a0302e710ec48a40cb845e05cc046c0cb05fe29bc04684f70196087c0ad8a5f05da0db43448aad14ce12ac686436d811a13dc065821f06da29740ad8a5f05da406c89390e486a70c347e8421f811a032c17f8a6f09ee0bdc52f82ed132e12dc68640cb8196265c1a9808d06da087c5338ecd10563cb49578a5c843f140c22c8cd501f61c4c10f436d9f7a0d4a1b5c5a32331032e046850501960e4a18cc2cb03cd032e194811b0632032c53884590a060c849f24353863229c218dc70d1f1a0e0218cc08d01062f7c53142ad8c120ab217ec4ab09e62a92046ca69266a0c645368a69268a29a417e808d14d60bf45348803062a2a6c3d488910c9d087e7c6814c811b132418a84ff02ba415489e844120e60c6c362932b143a02341a98105247e0a945ff8ce919ca09e42538a63043e29921a9ca1d133e42f4404431b862a0c6c941899d133e47144cd431b863629d453b92d514e50c6e40187011e250bf617e8a708633508c9a28a6885fb29a40ae899714d20bf4360913d12720c648448c1c863329a417e913d0d8213fc389875709e20f24082918714c90bf617e8a5f26c6503217ec15f14d10b4e6c8871f1b190ad684682519dbe106a11fc0b9150903d660d80f51bae08046d940f583f2) (ReplayFast.packedGroup 6 0x23230cc1f70c3118560fb883a83df07bc04645c78c2a0232239d171097e02fc23b86a1259a396433781910e76012c38583ff2402171c2394245848a0232337c0bf198e1a949ab463b9346410c5ca90270ba2156c18b4631a82a47cca2d46099e5a1f7c842423f847e02322fcc5330df117be6258c5303f230b22f6ca2b00fa28ba2f2cce7199a07fc65e41f5800e17b431b81f482a3175c18b4011802205422eac01125690916008824486c300441b045c78022179228ec0110a390ea600883a8868f00441a345bd8022171a2dbc01120b916460088d068a7b0044843453b8022213229bc011152114ce00890448a5f00443de452d80221f82292c0111b6913ce0088da689c3004486f44db802233621bec01106f912c60088fb689430044465449380224e2a054c011015111e600885f888d3004493644538022418a225c011167110ee0088ec4885b004484541158022045220dc0110e5502560088094882f004491e43fb8022480a1ecc01121c50f1e0088ff8873300447eb4393802220fa1a6c0111fb50d26008907c867f004481b4337802224aa19ac011078d0cc60088f04863f004476a4317802214f2011c01100450bee293943c8357081c0d58ce1035233220d5c1b5035637aa0dbc9d305f606dc0dc8ce485f743146e042f991623a6217ac4d10df10bae62d888318410ade69f8d3108c63402157ce1d1b32118c708423d8afa1d82117c2f5113a06bc51c422b8456371c687820b1bad08ae115884b1cf908ae10382051a79088629893d726721aba10fc1c70fed08266198c3509e1069627884290512125c4b38b290d55064605f8734818f0044879801d803a233c063816f02e202dc47e8191120a053c17582ed061202ec1984191818e020c46b8bdf018d02de17f80b6818f23a406380bf029f1c4c98f40c7803a233c4748905029e23dc9c680c6829f053c89e890d112e064402a841911ba10f40b988d2832341546b4913d02ba112446b88dd112e4b54469414f9192429c063413b845635e404640c782ba225a00ec01d067e00740a5816b000e02340b78d04816f1c3498f401d816e007400b80bd1046031c05b8055000e023429a816f02d6149c47e86190bd2350a063c30900aa14d40b6852f02e22a5c18f89050c8e23243168336816f001c046801d02e2005c411831f119202f405b8191114e01c412584a11abd02de0b7816b02da351c6a481f91a81015602a8b0d0dbe02dc56880c71632253405b8ad100aa2c340638b19062a04ec5708ef11dd22bec57783cb15361e944099155082d04ee0a78055161a132405b8ad1020a031c58c8315097604ec57790db09b62bea09dc07502762c5c02a8b0d020a02fc47881a50f421e8c77c8801209224ec5bf8b05052e0b743448018834b04ec58b80b715a2031c58c831521da410c8e589a309b213843448b050bbe0d4489982dc829f04ec58b8055161a132408280c716321acc23f8483029e2b8454f8afb21b62bbc79c80750ffa1e4c80f893b160904ee0638b190276120c0a78ae102e701d48ac414f816e2b440828055161a031c58c83151de23ba457d881d15dd04ee063813b1631031e02a8b0d02ba057c4dd8ad1029e031c65f8325157d053e02a8b0d018e02fc27f815d029e2c6418a8173162e50b40468c8b1cda0694747871f1d16082473793551b3e238c92a8b04841326ec0828055161a03941048afb1de22b84828837f0f25069602a8b0d02ba26ec0a78b1902e62c5c18a80c7285a023438081050d1238c458a84c9034a03940a38d2b04122bec77890db15c2519457790511d0613f43ca83e526b1082618a8055161a345c54d8ae10f523ba44488aef200244b20d2c055161a132464580bf09fe39bc0a680b1016a069477891631b022afc362805e834b2bbc02a8b0d15c244946288e8306a22c120b9c9a302e605e62ad904282e700440a78b1900aa2c340ae89bb020a02fc478817320861a243968e31162a1a643508b0509620b94541853d2782015458684c909fe04945168a5b052e0aec18b8b7f070a2b820b9d0430022125c02a8b0d09fe23c43448e31162a3d44822414f80aa2c340ae89bb21ee508c58a40c7818e02dc1888ad0818f1f7c79680c7153626ea063c05502ba2c3205bc05502be2c32044c7e320921f7c8048f2d21da31bc86640738a3e210202ac055016e2a5c58c807301122afa039c14f0652472c0398b04816f015458b84f7018e2c640ad87291375022605b8088818f01547f1814e80ab01540638b0480ab2b440b98b1709ee05e458c8055020a141c4158f2d227105e60418bdf15dd05ce282817302c1031e0a784ab018e2c5c462882b13aa2b44282839300a9031e0088ad111e2031c90c830d20864fd434c869f13c5031e2b68b1880e72b4418f82b705ee031c38689ab05ce01cc0418f3b05f1031e5688fe3163212ac58b8467118902264dd8089162e031c5688a9716320fa458a91cb15522c12063c01111e20c340638b1902e62c149fa8afb273a2c548e99227208505ce160814f80fa2c52063c3e915522c541608b04811326ec27b815b15a201543928b1880ab26ec0ae8b0d0f8e2c5404484d10d820c4405d833300aa0a5c14c81a7157e044c1928a1881771f7c3f38f2d205242bc0ab405586221f1c47988ef0666020c5778ec9164220ac05380ab1e5a)))) (q (q (ReplayFast.packedGroup 6 0x35a40ae816f0c4a10c42eb8dbb089613c417085130cee0bd40c7432f8882122c28942ab8f32185424a8832811311040448799065e10ba044c089091e1104289418f86220aaa044c4410a26110404483111d0d0226220843305b60ca4a0f832706120d34787913d0996188c28281eb011209bc36e87010e86198c44682972142063c3f94089861202fca0f84411e1e10cc89e84c7097e35ac32f820f048e05340729153129e2bd404482a9149102260448332869b1104289834d091e13e480943aba41615321d0ce3b040e36e21cec3d10c0a112a1a9c3890b3a4662155c00705920aac70f434d88660cbe247851285ff025c030802285eb124482941518ae205420e8c1d1242d0bb636282f485af107486142cb9e5a20ac3d288131fc211f4891428f858e16c41654277869224e209bc2c9059604dc0f141a9834e228c6618137058d0426377846f0d5503ae2808420805f09dc16340219cb6058200fc021017e142417b8acf06a60a5c00f88b51372134417691d50d75008605f850905ee2b3c1a98297003e22d44dc84d105da16140108b0319aa03ec1a7802f00aa0bfc0818481090a04340a08abd029601ac1da828f073a2b7a017c01f0a1202fc45a89b905ee2b3c0108b03155a1a6c00e82ed069a1aea010c585017e142417b8acf06a60a5c00f88b51372134423081a901ca0b5c02a85b10b5e28ac82d8adf02260cbc03b84ad0282052c52592c1005e03ac8d18af9004204245768351015a0e8486990d88213007423c40eb817e142417b8acf116a23ac47382ed0216042407587890eb2051481742d78352039423080bf0a120bdc5678353052e007c45a89b909a223ac47382ed05fe040c085810d0212050455e814b14964b0401780eb0f121d640a2902f051f007c3628a4b06a60a5c28480bf05ee2b3c1848315051e0a4c58982d70aee245c4e691130756008217fc509017e0bdc567802106220bfa1d5c7e1134d0bfe05f850905ee2b3c176887b0c9906a605f850905ee2b3c1a9801f05da06a455e905b061a04342d882ff00a906a60a480bf0a12007c1d585b1145616bc56f80770b361b1445a89b9022611842c28353052e134417b81410296292c96081a90cda2e8453c840f0d12188457641a986a60a5c28480bf116a26e400f84d1028228ac6118c211b263ffc0d481a11b2d0eae28480bf116a26e408984610b0a0d4c14b801f09a205240a0814b00d64b043b583ab15be0cbc3c043ab86a60a5c28480bf116a26e4089801f09a2050434783ab0b3e1f8c6118c210b751f8e17b82528ed7161400f8509017e16a42a98adf0ed63fc457643538a1202fc17b8acf05da0d4c7de86bb926e2c4a1a9c509017e2af408682f71f9e2b3a17fc2ff004221ec588401f86a61f7c8048509017e007c55e8fbd0a1202fc58782f7159e2c4c84c864d85fe2c421a9c509017e0bdc3268ace865f142405f82f706222b3a00fc509017e2c3c17b8acf05da0c3414e88b513720cbc28480bf161e1aec17b8acf053a043417687df0fc63cb44138ecf09b20bfc58883531282007c94f48b5823602fc17b81608a130bdc45a82ff15aa13dc45c85091d92141c7668ac7159226bc9f38acc917322d417b88b908ce2b5a45cc8b505ee22e456982ff15aa199ca0145c18b822b2a45cc8b505ee22e417f8ad491731b0445a82f70e2613dc2e08acb1f9a01549928855156620c44e690b30c46413c01048b7a4361032297c6c1003a474c7ec890b0a5e188c5658ac91dfe2b1a071c0e3004522d618882ed26d613647cf48a7895612dc4db489f8e1a0bfc173489d8a8215bc0d985969133157c30c47778a661dda36fc6df081d225e90d84068c77436c59641f783ee18ea18dc1f7063522560fb8b8a85f707dc17d408d83ee49c2008c011011917562ea808c86c30d8404646118c220232445d14d01191f263e4808c819303240464883a4a60232003c007011921d60fb894a90db07dc7e3451d8a3a02320c2c1f70309217e0fb885e8fe307dc3f8485183ee3ec2426cf970119212e0fb9172901b2034046484183ee359a29ec53d011914ee29d808c907f07dc7a4418b8316023233bc677011920f695c808c907707dc76e483983ee3b5a27cc1f709f120ce0fb8eba905b07dc5ca482583ee37fa404c1f71c05200e0fb902c9003237c04647fd83ee517a3fdc1f71e851f9e0fb91b28fc307dc4c3460b8c1602323e9c1f71df51f360fb88508f7b07dc45d47a3954e02323ccc1f711791e560fb8b468f2707dc93f477583ee451a3b9c1f724c11da6737808c8ec327b4046475b83ee505a398c1f71d711cbe0fb92768e57479c046472983ee23fa36fc1f720cd115e0fb84568db707dc94946bd83ee2a8235cc1f723211ad60fb8fc0831b07dc0c646a183ee3c2218fc31f01191806300808c8bff17fc0464227844e023210ec21d011905fe0bf808c8cdf07dc7a3421984320232112c2250119084e109808c8437086c04642238446023210bc217011902e605c808c816b02d40464215842a0232106c20d01190846108808c841f083c04641f183e202320f9c1f3011902c6058808c830f07dc0c3418983ee0622126c1f70499093e0fb824e8bf717ec0464247848e0232306c60d011918760fb861c8c3f07dc30f423184620232309c613011906060c0808c8c0f181c04642298452) (ReplayFast.packedGroup 6 0x2aec766882b06fe2b1206cc06d0112041c095812501b212cc2558b0b15ba208412885af088a2bdc7308a2881b3022406c8107228a142c41b87e910564024095806d01120364083829f061a4c14a1687a3058d04ae0368089020e04ac5858ecd10563cb4a2d412b81b208ea092c1250111041e0448107024b14148dd4107811201b406c801f020e04945628b1f15ce0b1c08684b3061a40f41a941258112007c18a8487104204940958ac306a750b43d1886a8257431c4158ec92482020c56c412595722bfc9db8ada820f041c044806d01b200749f3812b058e08ec09242c7958a2c04186875c825716bc2618501070610fc7fa897702561dda11dc08919561c92092c8211571041e044806d01b2041c303855b0aba230411d4107811201b406c801f020e049411dc29f04760bbc041848915e90a7e5618b41163d055604c84a4824b130c40487ff01ea08ac1ab872e820f1694194801f02aa041c8c986a30ffe269446086f5058e091c0a38610820f05542d2808901b24514453850b105620bc41b900920921fa4083829f135a2b0c38083110e863bb431181250ce2091c50f429f861e4af481289be820f0364044914500da0554453850b105e41242d2801f158a2c2c4e0829b020e0a7c5bf879d14662b9c0358247030213347f781e30ce24bac09d415582aa0ad63518aac82ab13442d2853f0a4601b406c86d30652194418883271d123a2c0aa93a10ac2372474182ff0f661f7415a8c8d058a11e215ac1ad0b29055600f8e6d09a2036474786f30dea476c38f86b3052e28c43e58ac281b3182c00f806d06520d4a044c06d0652007c0448b1301b2055415a8abd07ba2c441a9c70d200e410c34c86bd26150ad6044815500da2c4c06c801f003a0ad415e8353085e2c421a9c4d10a6e4a2c290853108610ad604491ba82ab01b40448b13062a036400e8469157a1b143058b110e022dcc1bf82b5052e1f7c57c844b09021164261815521fa0c5c1a9910b1456044c85489b8890302240368b130c162c443808315056a2be43d18aed06fe20645b9829708d22af406c8329160612040b085b105da42ec3448b86890302240368b130c162c443808315056a2be43d18aed06fe20643ef80d908d22af43628a2b215226e42688fa502261a2416e8adf0b5e26042b0886e88d302240368b13255e1ea444893050c162c42128c315218e1f7c8e140d980da02245898b0f0d6e03641288af881b301b40448b0f1626007c4a087a322ea0364588408980da0b640448a8b00da02240ae84c91ad244f44e08b0108922b9c8d28a9f05361b14562428f85962c020c1cf2d0f822a6c4e040bb8276319405d406d80da11a48dd406d88d201b41478b0f003e2504a37818315be4f9c42e84af0c621b8a0c1c46900da0a3c4a0806d08d20a3c587871303062be40b486e288d30a3c036815d05b23e04147815d283e41cc194942315fa2b8c49a91a4851f3ef4147815d123e01b455e8a2b0c124aba147c6c10652007c49c8469051e058436089390c6e43dc3898fcd0a060b6489e8a9514fa19947cc82e918d22d82234c32902c21324330913c873b12dc25a89bc85571df4504877e823b17bc06b839c81774c7404c84a50c2a148415587bd185901b67de811d09020c4438980bb1f9a020c234806d157226d408684b7207a32fa036c311059601b44d9446981761c4c7e6891f06221d7455c8469144d02ee3e38ac101062bc43e382cb15fa0c44a2d80bb1e5a42144158a2f07de49044de90bb15c501b603683ee8903120457f89490c7e4f7a240c2cb15e60c4403e8b1b27ea178446880cf16122b94035888685970f2c18882cb02ae231c242915088d302ec84241fb803a11a2069c1fb01a511f600e85f8844314841104479848e222a183c851000d064e0d88192847f0c1c11f4461800e4bf204ac01d01290bfe01c941282db05b417f415182de0542225c5fb1019047605b811c84534a74114417182e219fc18b434782d60d1a223c01d1091110605a851c83bb1b1c48d408b83ba022a219d3390e350ad631982b486a718f41a9443189c20f6439b4089886241cc0ae82d90a0a022421986dd271a05cc5d440898882022418a82d9017e13fc305870d134619ac2fb8c691c663ff45b0887e88830224289848b227a45c416c84ff267a02842204089811235a4a1a8441817e1c3494b9042886310c4219d13d099235a4061831306522dcc6c08d6b052e377c3a0443182ba0b642828431018a2a642c34431a0e610c40ae8173137908c64fc823081cf0c9c073443185b205745718d6913620c540828adb02ae1e943d4881311222b64891848322590e766258c530402318a16cc2d9088e144c24787a31e1e205c22383d10a26123c41985930c7202fc1e8844b073a11e42b280f484a30c7431982510e8910be1778936884301d430143b580d2008a1a6cf5724561b7a197c57709f50bd633d86a885c330b4155cc53040e318a0c7cce719ee1c7c67940898112027422084ff05561e8c0c7895905ea0b8498e867285c313fc2208089013a0aac3b080bd02ba0b8217ac4410a2635a4194844102ba13fc044809d0556091c0c7806305a213ac3a98625243a507c79f898b1ca608bc97f418f89fe1104044809d0556057405f818f041e053405e82e1a2e2441a0c7c32f09fe1104044809d0556)) (q (ReplayFast.packedGroup 6 0x116422f803f00920404098803f0092125424583c3039e2c9a01fc495091600fc1e183bf0cda1f4c0e7800704a500fe01f8db1029900fe24a848b028e00fc4a8821b24120f0a01fc0d7008a05ac27684eb08ba1254245803f07860efc5938559082e07043de82130bba42240588122807f00fc2458a4b023a08940b580d7008a117c058802327b6500417584ed0e7211646318c67161104765a8814b023900fe0b5845f0916082401f804524561ef42ac93db033900fe10484eb092a122c20685c5007e0f0c3e98c68841305ac27580b9081a007c10a8601043a1cac024872b08ba116422f849509161f2408084171da5021e0e786fa80e3001c0438071001a18748c0904280e30bdc0388007041208ec0a686db208508ee00380711a4d08261048006810f021c038801f10fe001a043c01f00e2001c11d861d04963454043814c84770cec44f422f987230ec278422b91f624241028dc11bb61b646ea407d9c5208146dc407180e20d0403e4209801a187203ed31d01ae001c0a58daa80e3035c038931d003e36ac0034071867601c4003800d0c3a22fc416801d003e1cd41ec815f109e250403e83070bc507de00f834280e308ac396801f000e1e5400681f701ae01c410484f1190e312c0fc8c388413139c8d48c81041207e4624422b828e156c003861f0b9a187444a875f0d5e259c11084c306ae46ac7f5849d214507d6022808f0cdd07a62e28896812f025c05993b0833b02cc0114189811e1f9a0c3cf0b222a3eca0acc39704b600b43b8412b8f3202ac45b41258a421ef2091c499092a117c1da40898ede022410082071b5d022670981f91b9d021e2af8049031101c630e85cf1fda156c5e5406d817e4d0200dc7991b7500561008d3c801b04940368007003e006c06c801b003e048c171800d0d0a0b9a006c06d0682022400f801b02460b8c132800d002a0b9c3898007049604640ce815b00e2021c1174119a43e061c0068f9281b303646d541078a463ada055c83f001624ba00dc12b003501c65158a1f1c46262200dc08900da001c05581070ba220fc009801b023201c43f880890026006c08c8071173e01b4003800b0b8a007c0f48341067619a40ac81b70bd90566334865f003a2a8c42781591f3214cc1728583066907a60368007001617140c2c01f1f1101c60368007001617140098089003e092c03885a7180e07a443385b3274a0784295857f070a3fac7ba86ad251a410c914861e820f02ac0368007020e0614125806d000e06ae00f81839c5a0c046904107815601b400380bb803e08aa055c06d000e1e64044801f263a026435a86a1094a148429887bd0176092c1a0833b0fe21dcc43a924f0d7a005427890f9005602ac0418a2a815706ac5fd8c37047230aa044c125020e060c055812b137204145878b1100da007c0448a8f162502ae036815b020e0e740c1806d064602ac462882b06fe01f20c1c06d211e041c0ad806d000e456c0c1839d074e2bc40908af4830701b40038aed13722c4c05681052842214a083c10700da057c922815b0106060a083c06d02be49140ad810700da001c0568b2103072b7c036801f137201d4301831d01122c4a083cad915da041c4d9412b82b601b2092c15f00d9048e19d806c820f041453d910926bd01b60368123159e04944d784b7003e0074082810715ae214c3d28f2d102620ac7f088c520722b2456a86c91595041e036866700da048c56781070a5e2b5427b81250a0e26ba092c06d024a2b240918083159d0496036801d020e04945668aad056a1a6c26e806d02462b3c5ef8ad6824b01b40918acf09561f440928ab2824701b416c8ac9020e13246b4815d20e62b2c4d78ac7020a0dec25d8a9f10224e4435992da820f01b40838acf05b2264a083c06d15a6041c559806d1aa601b40928ac9003e1b34a378ad509ee048a092c06d17be13d456b86cd02471c4c09185c0820f01b456984b5003e4abc3e883e91e5a2b2456b882b28de280206cc3d701ae21fa055cb1f137e1e7c58d40898e260c849ae839505ce4db400d81f480df06e461c406d80da02ac04483110eba2c04037801f003a1b2457a8b230c1502ae03780d901120c544108b7317be0dfc14b882b24823b3412880ab0476041c57e40ab86fe20ac956904c80df0494044806d02562c7c14e8af5051e02ac044806d053a2bd412a88370f0e1fa44158f2d120e240c36980d904ce0c44067806f030601ac57384d11fed02ae044806d053a2bd412a88370f0e1fa44158f2d120e240c36980d904ce0a7c21f8ae7062201be7ee80cd019e0ccc54d836302860514055806e853f01b457a828f01110a76041808884ab3b249208ecd07de2bd45738b0b27ce2702095c0d9024a1b14044801d104204ac57f850108ce3b249208ecd15e62b945848445092504ae18a8f1901110496044806d02562c7412a8b1b062a2084a16812480fb01f458e4251803a1b1426d8feb15b908ee00e8af109b62baa083cae3055a2c1a06cc0d9020e2b04095c07d0111041e083806d01120364095830f0476516412a423b86520f741878333053a0afc58d8aa910422c1c57e845919aa03ec280831a8257306458e410780da02240838ac510422ae43d18bdf156d041e06c806d0112041c41090e1024b2bf45ef87a315e1041e9ce8b1c81b30224036810701b2) (q (ReplayFast.packedGroup 6 0xaf417642c38e4a136416142cd88b23692163c00d00a90ad600f8e7c855b007c694429f83a61fea0c5c3970ade062c2cc4295822a0a5214ec32724c60b92149c83d0b8e466a00cc4c9017e296c00c869904890a4600e869b0d461ddc1c68316851f153c2a88e9285031c7c33a427f82d605bc09d4275874238a203ec07d1a39097e2e5834884b33d4c7c88ffc84a31b1426486fa8483080470e8e170db20902103cc871872081c656424184021c7c1578be083bb399c1058d2281a303443c188311d9106ce6ea8da9036633120e0c6f30a961bd20d2c7b90fba1edc3f7839704b617ac44e418b90861fbc056825a829b2854081ceb10db23aa2045c15f011600743608503029a2dac08183930b6d040e0a6818b0d82040c12f83890eaa47440318a4082070034264818b034a14a4045814d0d822dac05f845903160074006850327be15ec8b7877704ea040c87b85030e960ba43b48b6082071b040a68b6b003a14a428193df0af61ddc081808b0992062c89e8623001a094c04381bf0dda02fc22c814708e22d6c2268713215621f418480cb03d6090489f87c2834b296c129414d829a0704045889b0349070689e84c90316022c00e800d0d8202fc383879b23a645bc9128699109a09141298fdf0af6088c22681bf07861fac1c041a58116069428f8cfc834b05340068414829b1b0449c86c10992436c778836f04b20a0489e815d0316022c00e800d017e190420e8253010e06945ae82bb0e261b040a641a58a06186c1fd81dd0195053634485030eae0694927829704a2053407281c106f226ca0e0c10503822c2493a8af283830d147f481c084bf022c00e86c116d61a6c1fd40878396021a0dfc1db0a71062e12f82810116007426480bf0a2631a40c58231027602649ef827f0c6a06fc16b88b321ed09fe09d82310d82140c5b5869b07f643dc5b083f71b7506fe9ef825f017e062c09d84c9001a436c785418b8992144c12f82810116007400686c1017e158c0c586fb04fe47442db84ef0e1e1c443578a8d108206fc1d482cd04aa11c49d6427f811613242b1851304be0a0400e80bf0a0609fc86d843d07f610747a281dd0c3608b213fc08b0992062c634851304be0a0400680bf0a060a3c226827f045a1c4c3b2427f8d821bec4aa85630bae2d4480e86490d5e09fc5ad428f899218ea0c5c08b0ac631a4264851304be0a0400e800d017e140c1be818b0b4216d42db828f045a35f4148834708990a4620e861a851f17cc20e88b28317022c2b1801d0dda132412f8281001a1b0405f8a8d0f9a062c29585b71ee63bc42f94281817e489212fcb2d04b3132436092730116007400690db20161a642794205820a0d5454d40c7980a314c1028c2c8117096454a801d017e097c04581d30b4216ac2db80c704d3175c2e5813a818f007454a808b0b4216ac2db837d04b2074c12f8805001a132405f841b0c9240d486d82db201604ea045c15d01162a5400686c109921c4c8e88f5d1fc63ef42908523018d097e12c8a95006b003401a425581721032045c259152a007400685a90b6a0df47c386c1001a2a542d4859f003a12841be85b70a5a13244028ee9201602fc116800d152a007425085b504b216a41be833904a6167c2db84c9100a3ba480586c1017e140c296813b06e6011401f808b233a1d9211dc01f1c1d052e00f8e2c8293268c5d88070827b007c09e823b09da117422f849709320cec17382e51e820a4c132413d84aa086c90482550296095411d895d027a116412a821b12a20114052823b02d6125c24c848b028e097c0a4820118963d0404c8b510246018c066829322de1e0c16c86fb10622dec2878c7911862f6a0a4c255028e25440a4813d0476116401f878f192231d46528bfd184e0e5c08f89e484bf04f411d8459007e1e3c63e8bf90856320c1cb89e484ab00fc22c878f029204f422c84eb081a07061bc8aea8293007c0e09116827b097c0a48255027a116401f878f14b1097e12a9117029109560a481c18e6208720a4c23b02d6117422c845f092e12640e08255009204041328149028e04c412f8f4105b60a4a12fc4ed09d60b9c14080630146048a12ac01f195a116401f878f023a086c12687bd04be1484100841118950936412821a838332b427681c11e82089600f82e883830a7c0a484ed044a0a7c24b849904760a442758459007e1e3c126840d09da0954147829d0db609a439c81c1041631f41f28ab68383116401f878f181e070459b835116610a7e126811c853b302c1058c70851f31b41058c0884ab30fc1058c02849b05ac276804527a2007c17482e51e8202640318122847708ec10d81cb06820932128c4ed08220ba211dc01f08b2117c0a680491f35086627685630e6e259a01fc23b0e3200fc22c856508ba12542458c690f2e0864357802b141632b210cd21b043108ee00f8459007e159422e825104761abc01f84591c5e13b441e4251807e486c01f8251009a1164717845f1f361caa128c251092e122c37c825509da1ce463c8ca7196a1b6458d4255807e486c24a848b04a200fc22c8e2f07fe0f141bb804d08be095404281010ec109567ab803e84a300fc1d784591c5e05ac22e921b1eae168c05c83608477486c01f4225841a0ba2104c0b100450706606871f182506760518022823b007c0a6403f98d2) (ReplayFast.packedGroup 6 0x14c00a8071000e05942e8800d10061dd41158426803701c400a8007263a069400e800d10da006c0928096803701c40038803024a006a0a6c14b06963912092c125002a001c0fb824f0166001c93580f508060df2092c015000e0b7c19d83a080370054003801b001a093c6348c6b0eb60e8202ac00d049d006e0598007003614a402a824b03c212940ee832e80ab14a4003886d094a03d200dc007024a006c20880f507fa015200dc00703ee31a4635801b07410496003809787a614c429080550ba20d8c103859080ab062c0dd84f080a7014c02a8125000e092c04b886d05f6213c19a83230359014e0068125012e00540294125802a001c06bc0f501760d8c1038314815b1044044409780aa00544d1800700e217f40d2816f207e0ca4245848d10bd015600a800700aa025c10089a320864c741ce8380812f01540068015000e07dc02982e108d2006c09d4053800e025c038931d0806101402984cb08f23eb204bc2290462213c1914055801a09b2029c84f0c3100a600380bb002b00a400a402b80560ad200ac00724560052014c02900a6001c02a8c6b18d2006a02ac241047e014e19d802880570634329842e8053001c015824b03ee0a7c0c180d70ce21ad401493868057005402a8007024a02b4022815f00561cbc5e789a3095e026c0a6809700a505360fa8006824b4c74173889f0e2e2262056c00712a220e40fb402b800e047c17180ad005207dc0e683dd028e056c02282e709de227c90d88250f2607a4190814d086e3c9c0154029856600a2056c007015a047e04c8125094902b6173889f0e26192c029c0c3000e014c2f48d8c80a72f646c7402d866a1c5420d8dbd03f500560168015011a001a00ac183000e48241ee921b00a602b43988014805b060c003920907ba1f4c90d8241023e07ac01640538306001c90483dd0fa6486c029411f823e04740ad92d0823f0cec9c34053839606f40d38007015a07ac0ff801509760fbc1f48d111a4634040388053023e0d1200fc01f10890bde00f82f6861f007c18740bf803e02fa10cc01f043109fe00f827e85c3007c1704207803e081a26dc01f28a108ae00f822a8527007c1494269803e09a214ec01f0539063e00f818e8113007c04440e7803e039a26cc01f1075132e00f85ee84eb007c13a44bb803e17920a7c01f029d12de00f88ae8967007c2ea4245803e0912257c01f2621032600f80c88957007c44144a1803e272224ec01f2005126600f887e8927007c400422d803e08b2248c01f1dc9122600f9068890f007c5414485803e4c7a118c01f0461120e00f91fe8903007c411447b803e21aa23cc01f185d11a600f8c6488cf007c61e444d803e3f9a114c01f0451112e00f922e8663007c1984435803e39da218c01f0e7510be00f8e7e8197007c065413b803e04ea215c01f18fd105600f8c8685cf007c17342e5803e0b921fbc01f1ce50f5e00f8e28871b007c6924389803e370a1b0c01f199d0b8e00f82e28547007c705425b803e39e20c6c01f1cf5046600f8e80820f007c6bd4029800e486c0c6811900523c8c23d81070cdd060e00f80070306090600f800700e21cc484b85c481b3007c06c4201803e04ec0d28070829b007c0a6402b803e001c0158ccd040233ca105ce3b003e38a41058d1c847f007c1eb8006829b05341208a1483f318bc02a41dd803e08a4201813a834b007c11f81a5001a45bc6d541a58e1a26140d2801f035a08a20d2c23f07fa06940ddc01f264e08ba0d6c01f06760b9a0d2c23f07fa13c400f84031896321c0fc8c3283170e246254165803e34520acc38d094e01942c140ed853603b2081c547035a3e2a016c0ad000e00b47a08360805b0d0400381dd005a266410581bb19e500b6003818b005a082c3e68102815b001c0d381cf037a072c0b281dd031600b41058cf31d2a3aa46fc8053015a0562016cd311a7a34e465e8d110a920e5c01680530ade1db20c5c0070316082c6988d39197a344402981a503260cec695418b99e6040c08f86db1b450596003807107be04ac00f85e51a3238447048ddd07d2096c029818b0fda05643da82a302c90fbe69881ff1c210fa670b81ff1a710f7600f802a877f007c91243b5806244821d4c39128c90e9e00f8d26873b007c36d839d1a4d01f600f807c8743007c6d5439d803e1b6c7b54395803a0c5a1c4c01f187207e4643437d803e374c73c81f91c290dce2f482c686df007c1eb4363803e4c8a07ac01f01e90d8670c820b1a3100560ff801486ab13141ab84b08313062448e864a86a719048084347872e385a081ccf31d2a3aa469e8df90206062a0ddc1bb1d510d161ef815886870d0c72142d787ee0b5a1a1ce450ca6391a19cc049123102fe29385350c2e09fa00cc0bf0576031c7f3801884a3268c108889e832316ac2b340c785760942036c06d0672003400e80c7227a13fc1a18403092e1ae2063c3390ba244f400681910d3e2f2c1fa80ab02be02fc27f933d22de031a0c8c70d03210d0e89e834313461a7c2e8840317950d0e89e84c9017e1cec0c8840324e620b41ec4339801a057c8b780bf01b10ca652d83988647174430c4321839e46fa18dc26100a90c5604c8614861f38a41008e00860f38040ff8d1c860302648a742f785c2319430a42ed89864e7a175c5010869062e2a2818a85d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1334036431fa5e64472122c01504890bbe1778468803f005405c85c7003e3ba43b4946508610c6e00a853b077d0a062578225064a3ada13cc131023909ae6ed8dd90502375a0f9c4b519d906ce0d9826b037212e20d1c5df0bce420c1904197892a4ffa0a0c5b500d9006600e8018825b1124036401b8e92006a04ac44300d901fe717809502d6068c239807f02c1025603f8161025a13fc04a8e2f009a15947ab81cb12323d14260803f02d60f5c0a08f8f07c2358c1ec811d1e3610b20a0c4ff1c5e3d142608095002a01fc3a3803f07460f5c026856512324e4c8398f5702d612cc8cc86cf221e09e4837864a825b0f5c2b28e2f1e8a013403f809512323d5c0e5812d002a089c1df939320e613fc3a384c1007e05ac00884a707463c1c18d412d802a1d1c0b586cf0965025604a85651e8a38bc0b580151eae168c25941259bd2381c11a8e5e812b025403f8e2f0aca05ac1eb80150966049482084e91c5e2d247a284c1007e3d5c0f3819703324a642c04125802a1bf44d182270239025600a821d012a1bf42184095802a025203fc01508d601fc04ac21b023901fe1eb804d007e38bc7a2856508d604945a4869d08ee0d74260816b002a04b40a0807f093e043c0118095037608b204ac0151e3e07cc04a841703ce15f4241412d87ae00fc7178f450aca11ac08e8015042604b41ae84c1138e05ac25984c1070a132c208412596921a740b58015063e0e141ae85ff082e1cb410a821d098205ac6358e05099e04942c044cf98d6079c6f38e5b046a15e472344cb8a061b2c253446b81f638ba1ebc3d70262268c00a83d70082467c08e83b1044639021ebc04109b6132c2b0846b10b60f5a265c43123ae0ec448883d7a2e20582183c4ff02c1052618383d6802b052423d8014898f13ac01f84068293131c0a48099107e268a0a4c4c7001a052470689a2829311ec0a444c788f6126402284d8878302746b543ab878201b41d58cd289770ffca3644b59d3a0e5c748440188023d7a258cea9095333cc1cb8e9487fb34b465c8d3307820ff2187c30f1c7510f621e806c8177187405d40ab81560852252c82503551236267806c89174eec03644798a0611e2241c343058d060e0c18cca88ff2ed467243ab9c6a0e5c71c42d789863e84216409b81360b5a0bdc3ab02f511ee00681ac88d300340d6814a87870f0c03642e185c211a423d41e989ce07a223dc615027511e6389887c888b1114036443b9de201b2217cf570461109e118855b07dd0b3616685e70581098613082c68823098c44f43fd872e01b2092c4b102490fee05c85c704610fbe11893e304510206040806c87d3087420742fd8e061a3417e4383870601b21cec51900d90e66263806c86fb0efc2ef88050d123c5c19986b30fca324c79e436b83e207bc21d41f983f23fec5e34363a106030a12fc3bf100a156c837825f2235001e0038992853b001c14e434b800e12a204fc007013d04de00381368353001c0d440e7800e039a1a2c00718ed00be003802e8043001c01042bf800e0afa1a0c00711490cee0038b68866f001c6ef432f800e3562146c00705190b2600382c884a7001c1294327800e2caa190c00715910c660038b66862b001c5654313800e2762180c00716e90bee0038b8485a3001c5c742cf800e2882166c00713ad0b0600389e08567001c4ee42a5800e0b4214fc00715a909ce0038acc84db001c5c94263800e0c9a127c00715ad092e0038b8280cb001c5924059800e016403281110631090e35582628483120c752423fa43608c201fc459007e1e3a115c729058d08261e0806c840313bc4c241e1873241020e0ce411d0e018c6c44085810a01b2041c22d0452157c30b406d80da07840e0808304022b7c0ae808b273a27a2100c0830402090c992420183c2020c186875d15b63c84036809715c5020e0418ab4838307840e08adf1d8220ac79681fb86222a6a0e0c1e1284601b404581e1010621cc59740839f7a01b6573806d03f607840368083136101b616381e10626070431680ed0412193c3a1896309c6135c23f822b106e142c56f8d09023608040368ae484571ea48764209911e3f543b142079b42193a100c1e1003a26c455a8ae5054a006451141c1858e078457181c102ba0784370931303c107fe072876883f705744d841f790a618cca0741e1800e2b1a041cadf010607848f48ecc83eb193c16341e183c22b92041cadf15ba020c23d41e183c207d41608adc83eb070457141e18ada2b7a0e0c2c715be12d4287882b2012447a0ddc0b5041106b6003916e82c3001c0b041a5800e2b4a0d1c01d0911066e2ed83608317001c0cc819b059d06260b88330830b09cc7bf81a2830737dc1cb8df282cb001c0e0415f94fa4cc20adc007159d05261d3812b01b10496093811c81eb140c3df874f1ea60d2204bd1d30e0e0efc820855b0d3200741fd4071a51a0472029c3d9208100a60e381c30df5006e78580ca802b06140a6400780360d0400a8007074e006c1a08015000e053498e80150036001c1a083a080370054003801b01ea00a400a801b0132001c1b182070c2900a6014801b82be014c00d8071002a001c08e8097152e1c340a490430c1e17f40d2839d06760b9406f92630cfe05c416686ad123a03fc23883370602432c127818908a2126c1b540978036) (ReplayFast.packedGroup 6 0x3d5c01f816b07fe0fcc21c84f100b607340ea805d06861a040fc405b817205ac59681cf037a0d8c22a87130c96056419a4055809a02e42b2811d00aa0dd423681e700b605ac02680b90aca047402a8375085a0ffc0f3809f02d6013405c8565023a01541ba842d078208b204fc0b9041a0a841b1816080ab079c1fd8055043a390202ac04d0172159408e835f001a079c038807f1eae015487f8f67020208240e781411232090c04f4209858e407459f820083cf159402684c100fe3d5c01f816b03ce38bc0b380fb155a02144e3811d042602c408781bb0e4e211c07182e308c213820f3c565009a02e40f384f706e9079e0b58f57017209e42b2804d09820d7c0f3821d041a073c0de811d01e609d41e3844704120a8213ac38726fe01b4104c4370185079e05c87691eae09e40998d6b1c820ffc1d78437045a4b8c0f3405580aa102c1e9839483ff110408e41f98ba615e418b41a985b2094a0cdc53b00da098419f8383022d062e0ff81f882ff094c6b541558336335a03fc0dd00fd04de00e824481ff094c1358391034e22c40fc8e9681c31a1c6e440d983e60822059c00d1d7d02ae2a380d2813f0afc71040899cce39943298e688087010c23680fb00b7144c0b04043811203ec22c80550a56007420488c126ae45947ce902b09ce0f4421683e10166016c6de809f0c9602ac021828081570a040558fbd026e06a42fa85ec813f0154306865f08ae036202dc1990316016c04f847e81670154294851f0aee15c472080ad8cd2132c1088df51c2a08d4751408981fe015429585290a3e037400e875f08e210248b28f9d09ce10b414880e1022a02242b880f50966098c743408988e2459400e80ff0a52102427380dd00aa14ac3af842d0522038422c86c308de0b5c7ce81591ac6010c11240558a56147c06e80550d5e0224207847102390226294851f01721ef4056827480ab015420792c50a3e02e420387bd09d6139c3ad808880ab05fc05985750a56015400e8529083615cc234851f05c207640ed81550172032c205811d03de13ac273804b06ea2ab4216846d1f42203c15f8d7082ab14a404481550f150b861188275017105fe059852b00aa0074294841b08d2147c90d84c7039e074c0bf8e2106ea02e4556840b057e1da427383d508da045494040b38166486c02a817f098e147c05c8f67081643fc3b484e705c215e42bd842f08da130408092d10ac62cfc6b14563841a0892217c513094e0d36093816085c302cc02a84c7243605fc05c840b09ce0f543b4851f003a09840de81cd1b7a14ec1a68375155a0b82059c0b3008e0fae025811c8167037428f80b306ea2ab417082c707d6293c1208b1a87b308c40a680b885c314a428f801d0a661b3c3a382bf1cc502ce05980550a3e0b841ec816085c313040b040b38a3e02cc05c811d009606b62898399097e0dd2059c00d035a02cc23d82e0835b06b41184055801a0154129842e8767012c1e283b325020d7c5fa434d8096147c2c181590ac5015605c834d016601541704563870a10b41ba442f885e103a100cd871b06194c6c240dd81ba114400a80b90402102a1ecc0850a75037606e83d907f702540b043d987b215bc00a80b90752047206ec56f07f6158c1ec804d01ba130624684c506e9037600a876907f60f647ab804d0ade158c23883a901b90fee00a80b905260fec2b78561098215b423883a900960eb406e44c1802a02e408e856f0752111412943d9802a1144100825486530e1423483c281bb130400e870b0e120f643568329070a1b0c06e456f88a210c206ec0dd1e6515b600a876881c3007407081151f31153e01e91ac8a971944129439f8a260e7c1cc44e18222138211ec2470e9208f47d9410f8222043a0ddd1e5238e043e08781ba8a9300349e3453b870a01b229cc651035914de31583148a5f157c19182148a5b0c24257451d83da0bcc2e187190c2d14661c386e900d9000617987d90faa3cc43dd8f6f00022eda287c00d04a5142e1c18509801a192225cc00d09710616291851f030907861ec81e08a0f179c16344fb887a135a1ebc11b02c10ef61de83d700d90b567ab82d508e90aae18882ab019913e61cc80950a2513de07d811c89e7134435844e9872e0f0a270c387094d137605c816689b7194c16342bd89fa0af436282c70bce437453c85850d121964440872289b31c1c82042d788b20b5a26bc38300d90a16142868304c9133e27e918c86d70b6c1b544b386120b9217bc83f05ed045e24d8f068177005405d4059822e0162176c6c505d9094600a8250891300542594401808e10021fdc01507f508ae00a822a86a71c441a942a181660a8200cc01500310c8e00a8322851f151c1474293802a0a4a239c48908e5133600a88988677005419d44cb802a1862260c451130912e600a861c896b0054436449f802a212a23bc0150bfd114600a85c687230e44228437587220dd21b8c39106e10f161c885be80db0f1403643bd877a01b21b3c36700d910de21b806c887f10fc03643af875e01b21d8c3b100d90d7e1af806c87670ecc03643a5874a01b21d1c3a300d911ae2d9806c88d3168c036436586ca01b2224c5ad00d9110e2cf806c882f16a403643b7876e01b21ddc3bb00d90eb61d6806c87730ee403643e1898201b21c3c38700d90e161c2806c86bb)) (q (ReplayFast.packedGroup 6 0x144523400b82c200b41d7802105d20024200851f00f6067c293810f016202e4023809b00de0e8c1d883ad0026003422782530a0203049bf81230882129c00586c125fe38ca03dc0090802149c05c80a5005a0ec40b0814703762504028c2a721d500260168051001210dc076400980a200241a7844f00f6140c979818b196501ee0288009089e0fcc016807b07460eb408e84f1069a3ccc34080e280a300343b08013013608c412980cb005a0ebc1d88051013a02f4030816102660792028c5230026026c1188253019605bc010802d075e0e8c1d881ef02c2362c07983c700a2203c13240e381c64a243b040e3805a026c004801300f6032c0b783af075a10dc3b480c3058e362c6c68653183e363c1a681f90ff101ee051843701863072010c0e30cfe19f42b080090026026c200823104a60b94010807a81c71584200809f0dfa0e0435740218a06004c04d80cb02de158401683af07460ec41d681f105be09dc1a49089183a129c955802103c901ee009809b0ac21004004823104a600b41d783ad04c6268c2f886aa80a3026c0098051058e375c3298dd921123512028c54700a201ec071820f00c60b8a071c02d001a0144129809b075e0ec400980cb013a02f403081e5023a04cc0b0407b813601bc1ee82d30f5a05da028c09b00de00b41d88013046209fc02380b1028e05dc3d787db02c2046c08780e300a201ec1b0815505e5030616384250685002e16d813a801300b421f84450ca2026c03783af002610047af82310012002c0128665048e03046c58d4522421ecc3ee881b01ee151c2cb856b1d5d03de2a085970d1615a40d08dfa813700b409f843f07fe15741d1809b06ee12ec004800b017a03dc050861681ef172c5a1409b8136088c06ec4f702c1026e016836708b204fc21f850107fe15741d183ad0026056410b809b083e04940af816d01ee3d54144872d2065026e10b84590a02051c4148f5520661cb400e8289013603740afce051bce08d472340dd88b203740b04159805a04fc21f83ff0aba004c05083ee827f0ffc227866b165904a60878160824b4adc6a7865d027504067448e8d0ca63a2a076d2890802047206ec4f7155a0d542c084a70cf60c5a037c02d075e0ec400981b3005a0ebc1d183b1075a004c0d381b701fa0374653806f17fd037613e92648193059415240a388b24a2408e40a19c7e1d8204fc0dd0d5d00b6006802d00260e4437883ff0192004c05c80cb02de094c0f787610096027c0508161078e13dc09983750a46155c0f28061032a44d475b844b011d02861e8850100c630746dd409f817201c613c816080b703ec0b0402d805a15741ff803f02ce012c3b0404d8912190c18d402d805a15841d48761007f011c26e402d809a057427f8013005a00fc065807108621d840258101220e0dd41b8845f017a147c2ab83f305b210e4278831f1b760b1c129871300563c940d38d8104d63df41888f7a807f011c05c8370805b0134009800d007e02e41f9836900b6032c1b4843907e6007422c815d09fe094c10f81d9013e022c32582890bb200b204fc585058e02063b38afd136a508c18a405b887213fc14480b90196037425f903302ba094c38982df0c9600740f7833500b60e6c216405b858e3c94015801d03de0cd42168199010100fe026800d058e12fc819804b003a057400981671126147c02d808b08e600fc0658fbf04a60bb437a802b1e4a098c0e1808181121c7c0408eaf047237e2044c9bf053e2c7c0768ac281031c7c745403f897e00fa02dc4bf2066051c00984bf2066012c026800d1126032c0f58203058e12fc81980f701ca007422c815d0a0a07bc129842d071601fc7de8757057e4db40ae84ff0a0a016c225874d011101fe0038a8b0622268410289bc80b7001c00e874704f6070c7de829515161acc444404d80260324118804706e212fc0b38561007f051c8194013801a020404f82c70026086c1138565009a01540b38e2f007e022c03f843d00b501fe1f08512807f01547178565009a059c1f0803f25ae144a01fc4ff013e004c10d822700aa38bc2b2804d02ce0f8401f816b00fe09840cd806d07061d9203fc03f0aca01fc02680551c5e059c009822704360b1c04f843d09fe0d0c0a3876523de2d2204fc0130aca013402a8167075e086c7204013802602060f381608027004c03f80550aca00fc00684ff1ea9016628180a11b761282009c1e702c23d5c02c81cf010201547178565009a059c1f0801309f6030a009c055009a15940b58f571c5e059c0408059041a072c0e781bd025204fc04f811d0dfa13fc1f080a307b611f405183db09de4dec02a804d0aca004c08e86fd1c5e04fc0b383e103ce00fc2558225050a0564251838507461fe41ca8791057e04920acc28302bd04fe07b811c813f13fc1f08023070e01b421e80c3101e11543b080e70e261d3c861828880b3020402a8e2f0aca01340b383e103ce3d5c116809f070e0564163816103aa358c09f843d0686445403480590116192a0eac0551c5e1594026816707c2030c21e851282b311ac036812d02c1027e11680551c5e05ac08e83c10859020602a8e2f0aca01340b38f5702d60734040822d023a07bc216405580aa1da202dc64b0685015602a81e7220e11b40b0851303ce05841838055220e11b400682c70aca) (q (ReplayFast.packedGroup 6 0x19447aa40878ca241c2040c651167501ee32893e080d3194447140618ca24f6202ec651279900a63289246804b1944322401f8ca2191a007cf5b031900360228009001a02540ae8025001e00a400f860107a60952014c00d012a10e40ae80250052205416c82c7008a184c0c080730462076c00bcd8d1b16194c6c7400f802e003c8d6401f801a14440128045003e00f43b4401f801a02540ae8025102a01840ed81cd034e007c27f804500120f7c8d68069042202040df807b00ba117462586a71872305414780d28103003416c84390692192c00f8533092e018402280690422177c012809502ba20540e68029034e13fc00483df0ed2039417a887d20561bfc6c78675178e12b440f869519f635140698d5a80d30094006809502ba46b400f84ff008a00243b4825509d601ec29982f52056441a014c057147e46b2012c00d0872030c006801f004a0b640bf401f803e0032012c069001a0b64163815d0872025402280090186009401480870196027c3258d8d010242443298d8a813f3ef449c8747030d021e0128045001a0184108843900d2030c163815d012a00246a28081024500a600e8061008a1da400684ff092e00a41fa86130c02084423c84530d9e039a014c04500d20094014801d001a10e4061815d012a0b64004825507a6021c1a4864b020e0b4c33a8d8e810f0b1c2b380818b0a0202014c00d0872030c16c82c7012a011400482f50dca184c03990911b16194c2584025803a018403480450ed20034004808704aa0f4c01283370a661b1424e926303210096022800904aa0f4c8fa919b001a022c03085110ed2069c014809f03b2106c37b867f053a16f4012800d0872030c034804507be35146c688ab0f561ec43da87c50ef235dc67d8d511ade0014057409f8116031c14e86f2810f022c00e84ff008a0fd430986010422114c07385a1018d01a60228769001a007c288815d0872025416c84ff008a0024030821d04aa466c1e98069013e021ca278164810f05ac0c08533010d027e006815d003e01840228009043a466c10681a9030208949688f4b26ad01a609e81cf078a156419c804902d614cc37b944f0e7e106c0b8869b17ea441c0584061801a10e4596400d82c20074006804501f21da2006c00d04f21234022800919aa10dc2228069070e04441e1829307ba018412a84eb09ce0f4c25386e5013e02f48bd90bf01e6073c59640f3808a00243b480e507be03fc1ec409f8ab2112412983d880e3105c2994061801a123413c8069008a00241c383c307be184c30080610a6605042218f630a7a1174270811d1802325c61d8133116206d463d4061801a123413c8111008a00241c383c3052633543558769026601840388cb7065e31ac60f806308cd018622e8c1d17fe31e429e806108d231140d785ec80e301143008613094e21f4940852522f61baa034c045001204741e391f507aa03cc006843700d20844061819c80d3003421b8b2c801b00341c88161003a01a4038813501f203cc093804500120f4420686130c020d2404f8d6b183a084407591350339027e21184251e6603d2038c0450ed101a6006804500120e441e8840d00e201a4212842302c2335416381250b0a180430984510bbe0f442808769026a04cc09384530a5615cc940809f0dee32d41828cfe824b1144300861307a2140416393710ed204d409986bf08a617b48cc80e7042208547b6406980d200341c88161058e120413c804500120f442068d6b043a08446a2937b024604941e3811c824b196c89a4069808a0024006839107a210340b086010c2614043b48125026a04c407c80f3024e4dec00e8c1d0046114c1c5858100d104961088c691b75048e1ef8d8b021e16242c780d31a620e5c65e404588f60112087ce11068e3332022c10f0246043c0228499021e0114095410f821e100c1d3410f83ba08c404c810e8247048c08f812a824717141b7408f801a023a087c2f703b903de71b8cdb072e390a076c36b0b79038e00983e8818301cc80e857102a21d24060840e80fb01f4297814881bb13ac20440c18026032a05ec5330ae616e2058c5330b42106c0a091e3071e1b52051c23f081d028616384f901720024050917107d60dd2050c55d0aae0d8c100409b81721804181407b8dd246b2037c03f01b9014625f84c502c100b62ae845906ee028a004c02d001210f40618c1d0012004c01683ad07620e8c1d784ff012a04b421e805100de01ec04589a316c21c4c0658ffd028e1484298833d01d901ee061864b04c6120c13d828316c2094c0f28ef50196203c143844080df00b4004843d018604b404a84ff075a307403780a111c501460168009087a030c096809509fe0ebc0288c1d1ad60944471406f86ee051c12c90330e5a43ea028c2c700a2125c2768cad194e1d44329864b196101462508021858e192c080800b06220d02005c0c31b1d00260058009005a116403783a3076200740b08aad004217b43738e5b183e1404061402181f6455c087811c801700b4004835f0026026c1d683b107460ebc1b2816109ee002c00e810f22ad002e07d89c7155a1164162801d0016083c12386930a02396c33d833d08220d4c1a4400b803a043c07d89c7058a2ab422c813b03c60034227850103e2396c2c0867b06921b42004c07b0016002405c80a500de) (ReplayFast.packedGroup 6 0x119495f8179106a062407282170701013e00e8aad009e1a94244407387ae028403980a300f9005e00b82c6805b01e41634003800600b2010c021058d040608082c681130224163407f800601fc163416d800605b416341e795620b1a0b2c00302ca0b1a0f2c003179d068e0d182c682bf0b1c001815e82b3000c0ac82c682930524163413d827a0b1a098c2c7000604c20f1c2fd058d02ee00180bb058d077e00182cd058d020e0018083058d00ae01582c683bb081c16341db800608aa05fc2c7000602fa08bc117058d001e001800683ab0a2c16341cd800612e20dfc00306d906f60018a3a824f049c16341bb800625020bac175058d06de001826e81d3000c07441b587e20b1a088c111058d03fe00180ff058d03e607c82c6835f000c7fe40f3858e000c07941ad8a6e0b1a073c2c70006039a0d4cd4b058d06865ec82c6817b02f416340b1858e000c058409f813e0b1a04ac2c7000602520cfc419058d021e0018087058d020616380030101067679482c680f70b1c001807a8337000c9e44069800601a41634061858e000c03040b3800602ca02ec2c700060172014c00300520b1a0ccc0030a9106569cc82c683274e5c1634191a2520b1a0c5d10d058d061e85682c6830321e4163417f9e4a0b1a0bbc0030df905c697382c682d718a416341698c4e0b1a0b3c58d058d055631682c682a317ac163414f80063de4163413f80062eca09ac003178104b60018aea8257000c46c412580062352091c00313e1041e00189b281eb000c4e240ed80062cca012c025058d038e32a82c681bf3ddc16340dd8b1e0b1a069c58b058d031e0018a248183000c4fa40b980062bb2056c657058d02ae32c82c68153000c57940a38622180c03a843d0186028c0a080c681470b1c2a58d6a8143508c04dc00315e101ce08d816100060b1c039809b15ea3ef459b8913166a097c15484bd06120df204dc2c7000601cc1eb938d178210645d7915906fe01d442b8399070642b42c283bc80fb000c55b4073823644f40b0405980060c8200fc01f058d0156226869908860912025c3e108e9011624a8bff192a13a46534043823a00f601e9107235901060018af48077000c02c87131f7a008e93182248037000c1bd8169061a043440e89f0801b000c023837102ce15849aa400580060c64062824a80070b1c001854b0089000e00181a700aa00ec011800d07be390403c8d371d3a038c1088dd301563852001c00d1c8200340118e9d00aa34dc00d803b07be038c2a592f703ae374c0d38df51cc600c42a383b501a61eac3d88e150f6a1f143bc80af000600140c98e4d05b63a1a00dc041003600ec3b440418076008c006801301b1006e00680230086010402a80730036012c29d4073801a008c1c1806d009712340b0404380aa008c006804301b2012c1ba855d21fe01ca021c023001a010c03e83a903e501f600e84c30ffe00ec011800d013614cc37940438046003406c8a4f19da11c403a8aad137901060068d890186003402a83d1081200ec8418613008601040d64043814201f401d800d00aa0f4420490830c261da4025804280fb00ec02a90830c02007c03e8211095e00342898063286d0286011800d0732135a03ec03b00aa420c30984b70a7a0cfc22e891c80ab02e401dc47b058e003401d830f0076003401182610d6a015201dc055263a0e8402a800d004610141d5803b025607a462e8fac80ab003403e800d0145008e163802300aa0112037c139102901560ec854a80a31c4c0a780f4809339240a5871f1c8901160068e4080470b1c00680230a72317c62e804509220c3c0b58559020e048c2c84045804614e40068049008a082a024c5530259011604c8023001a14e462e8c5f0c29008e05c80450092084401180a9001a015424282e7044a018c7d3805108120f4406040518aa618042998211044a0fe421480510cfe1bda028c60100a101563008715003a014620d854a8093011401180a90ec2154c00684b7045201247ce8715066a012c0a88443014201bc1ba4049808a12dc024800d1ac5012600680c307a22474530845a80471d84006816b042a087402a8049081203747ce916509ce0b9c11280df1ac6008c1428fa1026a014496840a9808a003405484091f3a0f4405682111f560b9c03180c1801a03046a640ad801a02a420484e701ba01142a980ed027e04946f180ac81db08a400680a91f3a12148b28761008a154c0aa81490ae615dc0ef8279007a388407682be82ab069c056c00d07be36e44588e3481531d8402286010aa60fe40b8801d015205540564171809600340a4804380860dd20aac00d08d2317c22940ad8aa600347bb8c5f18ba0552054c54b008a154c0ed80ad047a02a432d40ad9f5618042a9800d0159011600690ff21e9003602280b9001905be1c383c28037194400d40c18ca2030203ec65100f90086328802082db194495b41658ca21bc20afc651089d0566328851c82ab19441d941498ca236b209fc651078904f6328834a8263194421340bb8ca202ea041c651010504b63288322817f194405f41178ca2045a039c65100e504ae32884cc824f194418f41258ca21fda091c651096904463288432820f194424f40ff8ca2402a07cc651212503ce328833a81cf194487d40bd8ca22e42058c6512549027e3288492812b)))) (q (q (ReplayFast.packedGroup 6 0x240108dcb008e00b401580dd06a228a2016c02d0062057424680a102bd011e0e18d451b52018c1198dc8806300b406482a5091e122a017c297000200340128029006a00f403d82110332007c2a18031182e34dc60a80091a6200e417f87b10f661fd43ee804706b61a4415b8103012a04cc0178d10808f05941cb815d0a2232f40eb80c880630004014800d004a00d401e8211006205f43d887b30fea1f740238e15001201240b2810f02ba075c40a4049806a00040068025005200f410881991c2a00247088c4b189a0a5c03d801f0a860d6c34882af020602540998ddd005f070c0c2802f05c5011e018817d0f661f743d887f50ef21ebc3ed87ab0f760a5c000800d004a00a401a803d00f608440cc801f0126058c3908543052e07b40ac82f10a2e0f342e4855d01c6143c42c8863034e075c0e188070fd20f9c199812d0466060a00fcead031a375469c8e17015600c4049886302fa1fa43d587af0f761f6c0f682f10b8617241998eab0a5a007a01ec00f1d62375c2a182410012008474a803905fe1ec43d987f50fba011c6d18133007a0d6c34881031bf2070c287403d807a12a2023ce9508c6153406e84a903ae28a201ac00100920004006807d004a00a401a82971c9238dc6df803905fe1ebc3d887b30f1a1fd43ee8047028e366c454854d01e203bc06a90c0808f36fc09c8e371c82008402180390296392438e8e430a8615341ad802d269a07240818de6806b003403e807b005200041d58e431c9238dc66d8f1d1b7e150c01c81b925be05ec3d887b31b361fd43ee8147025a08a42b58e4701f235aa014c001005200d42af8c6b007f31a404a403580520122016c13907720322015c35901ba031a012c0010bbe012401280298396143a012c0010bbe003412080490a0e0094014816502ba03240eb818f00ea041a014c001001a177c01280490a1e177c120837300120084024850703ae0ca41e180451d6a0e0c074812702fd00962ef824106e600240108507004a12341ae82a501d2069c17c8dda804b177c120851102c90086815935702ca0f82006c00d000200d402440178252129a006c0870b9a17442a9807b003a0cc4173825704e22a4c04a850304c5000600685550002005c0ec91f901bd005e05f800d0aaa000402e86ab23f21b949eb87a723de037c0a481d307c204c409d83570132005c27f815d0e8e04542538383035d005e00086ab001a15548fc814907c2037c0e9813106ae017409d809903ca1e9c37280bf028e044401483a5194604a405e400d804a000400691710d5500360068017017600240104017801a005c00081cb00ba47e49eb80831ad603e42414021801a04740108017001a04c40eb802502ba141400080e5021200743558747085a3ef403f816e8043003401284ff000200840f780ca804b003408e800100b61aaa006c14700020174006882501ad003600086ab001a005c0148e4103ae03642b08f4b23de0092014c1650012012a012ce41041e0892006c00109fe057400e86ab0e8e2a7422c84bf08ea0d5c33f867b0cfa003475e81e5008e045428c84408043156c01484590129005e00b8001003a017415286ab059203ec0ae8459098a4bec16a81130cfe17b445680fd0366076c03381fe802f04e4152800180420094000819902390006010811d0dda00940108089005a226c37786d3049a066c23d820f00be022c00b80010055005e31a801e800300fc5cc80011d5212c44568eaf0ad6151c5268f6e800300047558e17046e040403180168003136c74b8cf51c3607142838000807f37546ec84db1bad00b600e86ed0dde4ce408e86a308f6002401f853b005a328c1c94089804a075c2874021804a1bb4377817700424b4c6548c97093613a46004021804a11ec010405f813a0362010c17701ca009437686ef00be075c16282bb01b2027404582630112051c09b8021087a12c40d1850706220814083405f8a1e00960128c6b0ab6259c04a402580be0534012807d80123902012ce410dde1bb402f8231090609a403e8117016a0094045815e816b08c405a801d0dce1bbc3768c690906140407586e9025e46b421e8128822f18d40a3933880fb0eac022848301ee0f0c03e83830116045a02fc4a500261bb44aa805f0dde120c23a8635044203dc37684830dde142c1e1405f8432255437686e70dde05dc36d83ab0906017c04ec16500f9017e27f913d028e35ac116809d084a017a09fc55b029d04de07380b3251d011e004804703c904d623b81e0825b0d6c3488598818305540604123a16e064202ac12300a7015420b844300a5048e05483c28183064485b81f481533ad41c2869f0d3204da03ec15f00120e0c24540518706057a027c04f018201441858f210135014605480c100a2013c03e82c3008103d61288e328183014405c407d812e01e60af90f480e70574083405182ba01440278073020e0144027830d053621c485383330fbe44f4434843d027d01ce0208885214e048a028c04f011601449ce813480a30efc0bc85df00a2188c07184d310ad013e03980a9009e01e403e80ed1f7a0302076c15506fe215c07180a38bbe268a050c383078501f60ae80b880f303b40ae80f4809f01f40548073020e0074386804f025a06fc41b878700f24104344883501ca0e045d384f280f3005482189a30d12) (q (ReplayFast.packedGroup 6 0x34011c027000a007c28383111b1a018c061843d1d09003618884210019000e00282ef043a084428781a70002000c011803100660bfc022855b004900ce00282ef043a374a012c0050a1e069c1778211043a0004001802300621eac3dd80450a7e154c01b80391b5e37446858dcd03da00cc0124045800a009c3d787db0f561eec00f84ff05de1c6404a8c4b1822029c0ac4037800a000428781a705de084410e80030046154c01c8e15000a1eac3dd82ef006e07b201cc0270122029c1fe921d19f100de01380390aa213f428385170a361c142e4819110b23fcc39180371d3900c60028027003e13fc177871907120e3421582a305fe154401c80a7012a1eac2a9855b0f760fdc21a81ed004b145c28d803680470014000850f034e0bbc108821d0006007c01280390aa213fc38c82ff0f56008c3dd823b055a1054049809503da154c2ad85170a36063401b8118804b001400f82ef043a1c6403d84ff187202540128dd9024e10740478713045d009600282ef043a084431180e100c63512011c005004e000428781a705de084410e80030f561eec01183cf079a0f8c0f68d188047001401380010a1e069c1778211043a000c08e84fd0046011c0f34023800a009c3d787db0f561eec00f82ef043a084438c807b0a1e069c27f84fd0a0e00cc053802310b221847f98785004a07b40ac85150a2e146c38285c90aa61c8c01b8eab194e00c201bc0270f661f743d887f50f5e2194096835101a61a5a012c01f0e3201ec27f8c4b1b6602542a885530ab6385c70e80251c3600c6093841d011e1c4c27840258f661f743d887f502d604b41cb80ce8047001401380a700661ecc3ee87b10fea1eac3dd82ef0422143c0d3801f02ba00042838191015605a40b585850a8a07b4018855b1c3a04b4087854f00ae356a001c005004e0bbc27e85071b9634c470880a725ca1eac3dd81ed079a172401b83e68003001400f84ff05de1c641a780130012143c0d38045009200042ae8003012900060138005003e13fc17784fd0a0e1c6415a80cb13b63a7c64c80230e3a1eac00087c51cba0cac74282db1b76392c1e48679004a036c12e4049804e0d3c28380a503f9011e26f880a808b001401382ef0a0e1a240bb8761014a133c3bf80cc8077009c2838e94806f201c42c81908063001400f84ff0e32053c2e785cd051201ec29a85d1066205741778223023a135400282ef0012007c2e785cd09fe3d4c21480448057143c010c02d02ca00aa00fc021000a009c00f86c105de141c38c816109a2000497080ff1c8a3a84287813d00610086013801f0e32000401b8027000a141c38c826306223a2c2438020806f009c0028161003e141c15e90dd09c61c0458983110b0a054c43080aa806305940a0809c805f3b2401340239a6a4b946e7400f804e07340234005800a093c018800f0116056a007c00f005e00c436080490076008c0258087004e3b244158f2d006d012e007803b016601240e6802f0e2607c414040238e26073409f80b103e20c94011403b809200bc2828031012e136401d815f194100de282803102c23ea41748001006d012601e811c806f4abc193400f806e03cc0074037804e01242828ec9106242cc41b8787006e00c4002804b04da141c0558585013a01ac067404b80920024282815f0a02059401680310e261b048e8816102da00f4013835d06f2396c37d8d6b0282143a024c027006e062c14f404788f606d2020c02b02c100f601380a5164100de00283bf049d00c60139079034900be002824e805b0594028402b891a021400a402982f21cca00ec029002900160768004800f160c3bd8262800b001c01b802d000e0104018816504ce00ac12d801d034e0ae473180050da60ac43e787d705e100161968004805b009c017803d003e00b409082fa805f011c0138007005e057416081950625011e01e80410062044c86e8fa50d8a105c4b3839c8063011c01882fa808f2f7c0134041804e001c16082b302aa09240ba403d800e00de0ae81df035100ae2878e40804b009c27283ec803b07340798ea0802b01b400483c2800f0f5c003806b0055001e0b98105004a009c1cf843d020a001c0fb8300800f001c2648015227a002400e802b006b01ac03a80548063009c032905702aa048a017c73d02be06b40b88ea2805b009c00f82d080570c74301402780b2013c01580b90256049402c8855106e1e1c4158f2d05de0c444708fdd019a055c0138145028602bc085887680570574083802b0116016408281dd008100ae04d807328460162014c585030d00964298edf03010086427814e803f06ec3e38ec910560dfc00f8ac11f7a2c7200fc4fd2649003e23d8e44801b05742828ef3020d001e2828006800300040068025003e073406b81cd001e072c1b7811f0355003e90d81cd03a212c474a82ef00b2003c7588021059e1ff4046815b02ce368c13981e3006d007e000800d004a00a401a803d00f608440cc802f001200ac01681c307ba007c70e8dfd046a3acc6c885cb084a1422017c0011d4a007c12d402b800200ac0eb81c301b2060c0b2850502ba00bc3a38fbd023a039403f402f821e022c04f8235212100ae010816500de0362010c15d01921324152401f852e00040068025005200d401e807b0422066400f8543005e36cc6878dd30126) (ReplayFast.packedGroup 5 0x2a46c081350a66001a009c0130022006c000913d00124b340ae80f504c6006428788151c6e336c01b898e80270004282815d01da06da006c03b036e01044fd4001800200340b28002801b00040068075001500360ae8505000200ec00f84c9011600941bf915903aa215c03b8017030e008c2c285f08017033c3be8f2d008d00060068021002600040b8800a8027004c0458505007600340158047230a00e2010c01302ba141400680210076010400f808b0049004e022801b009200340af80130a1e069c12d8dd31d4200c4a344045808a00340af8ca1194601a2022c00d02be006c02480131ba63a4412d82ff00631ebc3ed80308027086c030801300890126006815f1c81006e23d81cd03b63912002c01b0009011e0fd8004804f009c1658004800300040d04045929e009a021c2dd004d01060cf8004807f41e4013403d851a009a01dc0c5004d00e60c98026806f0d4401340338796009a018c00105e500ae0008bd4804b000450d402380022652010c00113f9007e0008a16802f00044e8401186220012007c3330009003600b800d000610f41c1800f003e01ec00880050002003c721814b02c20084246801500d604e49848e271bce0cac0d888e114a5007e0138003087a005c0078009001a104c0158160802f0034001843d0706029400b801f004e001400081610042123400a806b068a034471381bd14a60a6486e8b4c803f009c00b81cd02a2391200bc47b0006003421e838300230104287400d804e000c21e801f082e0eec1d7800d001e004400b85010a1e00fc209401f804e000c1d7843d077600340078011002e02042878412802f00040138585034e05040de84f50a1a20c485980ab0bbe0f9420986d7038e073c0b08df31b96046c8984011800610f4008800d0a1e3482008c0010022009a006c0270002000c2c2843d001a067443090291d922c42006c02700020294001843d001a00460a08b210379003628780a50b0a003431180ad10c21e14066400d801a000c1db843d070614040cb8b43007a000405f81bd00e2005a006c005004e00040528003076e161421e80cd16421df43c381bd12e63cb4431945b028206745a680110d8a0bac2878c688007001418881c08003001401387190a0e0bbc00f84ff0002000c0048e3b18ba01a2001c0011c82000c06180011ad5000e013801f02ba000427f85070e3210f42888e4501ce31a47a9808701ee35ac9f980428003001400082ef0006088c0114001800a009c00f80010006051c9b3815d0a0e0bbc11180a509fa00ec1a882ab136d000e0028027003e0304001800d00460c44210893c801b001400f80030116))) (q (ReplayFast.packedGroup 3 0x44f42648009006a002a003c161000b046c001c00d000a001c001802f10560dfc01f80011382025c4de400d800a001c00180271369000e03c801b0002000c0178011106242cc0b2848d0706238403580150b0a028c0554007800a001c00680790002025c0dd400d9626006c001802d02ca0dfc8ac848d10ae01ac00e400782c20016000800d000e0efc0bc815d0a0a00ec04588a1100a1a247de89cf255e00143d089fb1df201340218a04801b000400383bf02ba141401d808b114211dc0bc83490e0e10ec4fd8033230e04347de89ce800f00040ae85050022004c1cc843b018605c400680b70e1a268c029802908ee) (q (ReplayFast.packedGroup 1 0xc05b800b061200f400680050006001c00482bf1f7a2c740b9804108762bf2006c003001e44ac3ef400b800209440088e328013006c00080070006) (ReplayFast.packedGroup 0 0x1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35267 : (runProg 6 (evenMask 217) (s35267,get4 s35267 0) p35267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h24 h26 h40 h64 h78 h79 h80 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1104,Z5042,Z1104,Z1104⟩,⟨Z1982,(R (R Z6028 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2770,(R (R Z7572 u24 24) u40 40),Z2770,Z2770⟩⟩,⟨⟨Z177,Z3877,Z177,Z177⟩,⟨Z1397,Z5452,Z1397,Z1397⟩,⟨(R u43 Z2214 43),(R Z6580 u40 40),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4464 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u78 Z1559 78),(R (R Z5637 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z922,Z4726,Z922,Z922⟩,⟨Z1807,Z5778,Z1807,Z1807⟩,⟨(R u113 Z2617 113),(R (R (R Z7151 u7 7) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,(R (R Z5342 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2028,(R Z6186 u24 24),Z2028,Z2028⟩,⟨Z2786,(R (R Z7646 u24 24) u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1422,Z5500,Z1422,Z1422⟩,⟨(R u107 Z2238 107),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2984,(R (R (R Z7839 u40 40) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z587 u16 16),Z4512,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1602 93),Z5665,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3177⟩,⟨⟨(R Z985 u87 87),Z4960,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1863 u40 40),Z5805,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2663,(R (R Z7277 u64 64) u128 128),Z2663,Z2663⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u23 (R Z1172 u7 7) 23) u24 24),Z5379,(R (R u23 (R Z1172 u7 7) 23) u24 24),(R (R u23 (R Z1172 u7 7) 23) u24 24)⟩,⟨Z2083,Z6372,Z2083,Z2083⟩,⟨Z2827,(R (R (R (R Z7677 u24 24) u40 40) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4356,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1457,(R (R Z5595 u26 26) u90 90),Z1457,Z1457⟩,⟨(R u107 Z2270 107),(R Z6744 u7 7),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z615,Z4600,Z615,Z615⟩,⟨(R u80 Z1668 80),Z5692,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2523 49),(R Z7068 u7 7),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z1019,(R (R Z4990 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1886,Z5835,Z1886,Z1886⟩,⟨Z2680,(R (R Z7452 u64 64) u128 128),Z2680,Z2680⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z5434 u26 26) u90 90),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,(R Z6476 u24 24),Z2155,Z2155⟩,⟨Z2872,(R Z7757 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4445 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1510 93),(R (R Z5621 u26 26) u90 90),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2310 45),Z6844,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z4680,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1769,Z5758,Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R (R Z7110 u7 7) u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩,⟨⟨Z1037,Z5019,Z1037,Z1037⟩,⟨Z1949,Z5860,Z1949,Z1949⟩,⟨Z2736,(R Z7504 u24 24),Z2736,Z2736⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5046,Z1114,Z1114⟩,⟨(R Z1991 u110 110),Z6058,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2774,(R (R Z7596 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R Z189 u72 72),Z3882,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1404,Z5480,Z1404,Z1404⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z6600 u64 64) u128 128),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2946,(R (R Z7811 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z4468 u26 26) u90 90),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1572,(R (R Z5641 u26 26) u90 90),Z1572,Z1572⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6939,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,(R u109 Z3137 109)⟩,⟨⟨Z932,(R (R Z4939 u26 26) u90 90),Z932,Z932⟩,⟨(R u107 Z1827 107),Z5783,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2640,(R (R (R (R Z7162 u7 7) u40 40) u64 64) u128 128),Z2640,Z2640⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R (R Z5346 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2038,(R (R Z6230 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u23 Z2794 23),(R (R Z7654 u24 24) u40 40),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u8 Z259 8),Z4280,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1432,Z5504,Z1432,Z1432⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z2994 u90 90),(R (R Z7845 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z594,Z4568,Z594,Z594⟩,⟨Z1625,Z5669,Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z991,Z4964,Z991,Z991⟩,⟨Z1870,Z5814,Z1870,Z1870⟩,⟨Z2668,(R (R Z7410 u64 64) u128 128),Z2668,Z2668⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1242,Z5394,Z1242,Z1242⟩,⟨Z2092,(R Z6428 u40 40),Z2092,Z2092⟩,⟨(R Z2836 u87 87),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R Z4422 u26 26) u90 90),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24)⟩,⟨(R Z1461 u90 90),(R (R Z5609 u26 26) u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2274 107),Z6802,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4614,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5698,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7086 u7 7),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3250⟩,⟨⟨Z1023,Z4996,Z1023,Z1023⟩,⟨Z1890,Z5840,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨Z1362,(R (R Z5438 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2178,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2178,Z2178⟩,⟨Z2879,(R (R Z7767 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z474,(R (R Z4450 u26 26) u90 90),Z474,Z474⟩,⟨(R u93 (R Z1517 u77 77) 93),(R (R Z5625 u26 26) u90 90),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u109 Z2320 109),(R (R Z6862 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3087⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4688,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,Z5764,Z1774,Z1774⟩,⟨Z2575,(R (R Z7116 u7 7) u24 24),Z2575,Z2575⟩,Z3339⟩,⟨⟨Z1041,Z5026,Z1041,Z1041⟩,⟨(R Z1965 u40 40),Z5864,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2749,(R Z7525 u40 40),Z2749,Z2749⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z5050,Z1125,Z1125⟩,⟨Z1996,(R Z6078 u40 40),Z1996,Z1996⟩,⟨Z2778,(R (R Z7617 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1410,Z5491,Z1410,Z1410⟩,⟨(R u107 Z2229 107),Z6638,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R (R (R Z7822 u40 40) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z547 107),Z4480,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u23 (R u15 Z1580 15) 23),(R (R Z5645 u26 26) u90 90),(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨(R u80 Z2479 80),(R (R Z6958 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u23 Z941 23),Z4947,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1837,Z5787,Z1837,Z1837⟩,⟨Z2648,(R (R (R Z7172 u7 7) u64 64) u128 128),Z2648,Z2648⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R (R Z5350 u26 26) u90 90),Z1147,Z1147⟩,⟨Z2046,Z6320,Z2046,Z2046⟩,⟨Z2801,(R Z7664 u24 24),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z281 78),Z4321,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1438,Z5508,Z1438,Z1438⟩,⟨(R u43 Z2246 43),(R (R Z6706 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2998 u90 90),(R (R Z7851 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u80 Z602 80),Z4580,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5678,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3202⟩,⟨⟨Z998,(R (R Z4982 u26 26) u90 90),Z998,Z998⟩,⟨Z1876,Z5821,Z1876,Z1876⟩,⟨Z2672,Z7419,Z2672,Z2672⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R (R Z1251 u72 72) u87 87),Z5409,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2100 u72 72),(R Z6456 u24 24),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2840,(R (R Z7740 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R Z4432 u26 26) u90 90),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1465 u90 90),(R (R Z5613 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2278 107),(R Z6821 u24 24),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3047⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z4620,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1742,Z5704,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R (R Z7094 u7 7) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1029,Z5000,Z1029,Z1029⟩,⟨(R u109 Z1918 109),Z5848,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z7477 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3583⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3862,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1387,(R (R Z5442 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2201,Z6534,Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R (R Z7781 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4454 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R Z5629 u26 26) u90 90),(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6877 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3098⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4700,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z5770,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R (R Z7131 u7 7) u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3359⟩,⟨⟨(R u93 Z1077 93),Z5033,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1969 u40 40),Z5868,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2755,(R (R Z7545 u64 64) u128 128),Z2755,Z2755⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,Z5055,Z1132,Z1132⟩,⟨(R (R (R Z2021 u7 7) u40 40) u47 47),(R (R Z6124 u7 7) u24 24),(R (R (R Z2021 u7 7) u40 40) u47 47),(R (R (R Z2021 u7 7) u40 40) u47 47)⟩,⟨Z2782,(R (R Z7629 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4072 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1418,Z5496,Z1418,Z1418⟩,⟨(R u107 Z2234 107),(R Z6657 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2973,(R (R Z7832 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z559 u79 79),Z4498,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u23 Z1590 23),(R (R Z5649 u26 26) u90 90),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2496 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3158⟩,⟨⟨Z972,Z4954,Z972,Z972⟩,⟨(R Z1858 u40 40),Z5799,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2652,(R (R Z7226 u64 64) u128 128),Z2652,Z2652⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1166 23),Z5360,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2077,(R (R Z6346 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2816,(R (R Z7673 u24 24) u40 40),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z293 78),Z4346,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1447,(R (R Z5591 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2250 43),(R Z6725 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u80 Z608 80),Z4587,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u80 Z1657 80),Z5686,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2519 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3209 u110 110)⟩,⟨⟨Z1005,(R (R Z4986 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1881,Z5828,Z1881,Z1881⟩,⟨Z2676,(R (R Z7428 u24 24) u40 40),Z2676,Z2676⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1275 u26 26) u29 29),Z5416,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6464 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7748 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4439 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1501 93),(R (R Z5617 u26 26) u90 90),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2301 45),(R Z6827 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3067⟩,⟨⟨(R (R u15 (R Z750 u7 7) 15) u47 47),Z4644,(R (R u15 (R Z750 u7 7) 15) u47 47),(R (R u15 (R Z750 u7 7) 15) u47 47)⟩,⟨Z1754,Z5754,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z7103 u7 7),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3317⟩,⟨⟨Z1033,Z5014,Z1033,Z1033⟩,⟨(R u109 Z1931 109),Z5852,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3601⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1392,Z5448,Z1392,Z1392⟩,⟨Z2205,(R (R Z6566 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R (R (R Z7786 u40 40) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4460 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1549 93),(R (R Z5633 u26 26) u90 90),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2334 45),(R (R Z6895 u7 7) u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3102⟩,⟨⟨Z906,Z4712,Z906,Z906⟩,⟨Z1784,Z5774,Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z7141 u7 7),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3378⟩,⟨⟨Z1100,Z5037,Z1100,Z1100⟩,⟨Z1975,Z5994,Z1975,Z1975⟩,⟨Z2763,(R (R Z7563 u64 64) u128 128),Z2763,Z2763⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z5043,Z1105,Z1105⟩,⟨Z1985,Z6046,Z1985,Z1985⟩,⟨Z2771,(R Z7574 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z183,Z3878,Z183,Z183⟩,⟨Z1398,Z5453,Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z6582,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4465 u26 26) u90 90),Z512,Z512⟩,⟨Z1560,(R (R Z5638 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6933,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z925,Z4728,Z925,Z925⟩,⟨(R u107 Z1815 107),Z5780,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R (R Z7158 u7 7) u40 40),Z2626,Z2626⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R Z5343 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2029,(R Z6188 u24 24),Z2029,Z2029⟩,⟨Z2787,(R Z7647 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R Z244 u77 77),Z4116,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1423,Z5501,Z1423,Z1423⟩,⟨(R u107 Z2239 107),(R (R (R Z6672 u40 40) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,(R (R (R Z7841 u40 40) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),Z4556,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1605,Z5666,Z1605,Z1605⟩,⟨(R u113 Z2508 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3179 u64 64)⟩,⟨⟨Z986,Z4961,Z986,Z986⟩,⟨Z1864,Z5806,Z1864,Z1864⟩,⟨Z2664,(R (R Z7289 u64 64) u128 128),Z2664,Z2664⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u23 (R Z1173 u7 7) 23) u24 24),Z5384,(R (R u23 (R Z1173 u7 7) 23) u24 24),(R (R u23 (R Z1173 u7 7) 23) u24 24)⟩,⟨Z2086,Z6392,Z2086,Z2086⟩,⟨Z2830,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4358,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1458,(R (R Z5596 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u107 Z2271 107),(R Z6781 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4604,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z1673 u128 128),Z5694,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2524 49),(R Z7078 u7 7),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z1020,Z4993,Z1020,Z1020⟩,⟨Z1887,Z5836,Z1887,Z1887⟩,⟨Z2681,(R Z7455 u40 40),Z2681,Z2681⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,(R (R Z5435 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2175,(R Z6478 u24 24),Z2175,Z2175⟩,⟨Z2873,(R (R (R Z7758 u40 40) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4447 u26 26) u90 90),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R (R Z5622 u26 26) u90 90),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2311 45),Z6846,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4682,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5759,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R (R (R Z7112 u7 7) u24 24) u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩,⟨⟨Z1038,Z5022,Z1038,Z1038⟩,⟨Z1950,Z5861,Z1950,Z1950⟩,⟨Z2742,(R (R Z7506 u24 24) u40 40),Z2742,Z2742⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z5047,Z1115,Z1115⟩,⟨(R Z1993 u110 110),Z6062,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2775,(R Z7599 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R Z190 u72 72),Z3883,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1407,Z5483,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2947,(R (R Z7814 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4473,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨(R u23 Z1577 23),(R (R Z5642 u26 26) u90 90),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6940 u40 40),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z933 u90 90),Z4940,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1828 107),Z5784,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R (R Z7166 u7 7) u64 64) u128 128),Z2645,Z2645⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R (R Z5347 u26 26) u90 90),Z1143,Z1143⟩,⟨Z2041,Z6296,Z2041,Z2041⟩,⟨Z2795,(R Z7656 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z260 8),Z4300,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1433,Z5505,Z1433,Z1433⟩,⟨(R u43 Z2243 43),(R (R Z6697 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2995 u90 90),(R (R Z7847 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u80 Z596 80),Z4572,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1626,Z5670,Z1626,Z1626⟩,⟨(R u113 Z2512 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3184 u64 64)⟩,⟨⟨Z992,Z4965,Z992,Z992⟩,⟨Z1873,Z5815,Z1873,Z1873⟩,⟨Z2669,(R Z7411 u24 24),Z2669,Z2669⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1245,Z5396,Z1245,Z1245⟩,⟨(R Z2097 u72 72),(R (R Z6446 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2837 u87 87),(R Z7719 u40 40),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R Z4423 u26 26) u90 90),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨(R Z1462 u90 90),(R (R Z5610 u26 26) u90 90),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2275 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4616,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5699,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7087 u7 7),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3252⟩,⟨⟨Z1026,Z4997,Z1026,Z1026⟩,⟨(R u45 Z1892 45),Z5841,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1365,(R (R Z5439 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2195,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2195,Z2195⟩,⟨Z2882,(R (R Z7768 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4451 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (R Z5626 u26 26) u90 90),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2322 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3092⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4690,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,Z5765,Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7117 u7 7) u24 24) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3351⟩,⟨⟨Z1042,Z5027,Z1042,Z1042⟩,⟨(R Z1966 u40 40),Z5865,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2750,Z7527,Z2750,Z2750⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,Z5052,Z1127,Z1127⟩,⟨(R (R Z2017 u40 40) u47 47),Z6094,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2779,(R Z7619 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z200 1),Z4062,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1411,Z5493,Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R (R Z6649 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2960,Z7825,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z548 107),Z4482,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u23 Z1581 23),(R (R Z5646 u26 26) u90 90),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z6959 u24 24),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z960,Z4949,Z960,Z960⟩,⟨Z1840,Z5788,Z1840,Z1840⟩,⟨Z2649,(R Z7190 u24 24),Z2649,Z2649⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1159 23),(R (R Z5351 u26 26) u90 90),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2047,(R Z6326 u40 40),Z2047,Z2047⟩,⟨(R u23 Z2807 23),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u78 Z282 78),Z4322,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1444,(R (R Z5588 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2247 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R (R Z7852 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z603 80),Z4584,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5682,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7022 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z999,(R (R Z4983 u26 26) u90 90),Z999,Z999⟩,⟨Z1877,Z5822,Z1877,Z1877⟩,⟨Z2673,(R (R Z7422 u64 64) u128 128),Z2673,Z2673⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5410,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2101 u72 72),(R Z6458 u24 24),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2841,(R Z7742 u40 40),Z2841,Z2841⟩⟩,⟨⟨Z406,(R (R Z4434 u26 26) u90 90),Z406,Z406⟩,⟨(R u93 Z1493 93),(R (R Z5614 u26 26) u90 90),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2294,(R (R Z6823 u24 24) u40 40),Z2294,Z2294⟩,Z3052⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z4632,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1748,Z5705,Z1748,Z1748⟩,⟨(R u113 Z2549 113),(R (R Z7095 u7 7) u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1030,Z5001,Z1030,Z1030⟩,⟨(R u109 Z1924 109),Z5849,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R (R (R Z7478 u40 40) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3863,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨(R Z2202 u110 110),Z6540,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2890 u128 128),(R Z7782 u40 40),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4455 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u29 29),(R (R Z5630 u26 26) u90 90),(R (R (R Z1544 u14 14) u26 26) u29 29),(R (R (R Z1544 u14 14) u26 26) u29 29)⟩,⟨(R u45 Z2330 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨Z1780,Z5771,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7134 u7 7),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3363⟩,⟨⟨Z1078,Z5034,Z1078,Z1078⟩,⟨Z1970,Z5871,Z1970,Z1970⟩,⟨Z2756,(R (R Z7551 u64 64) u128 128),Z2756,Z2756⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z5056,Z1133,Z1133⟩,⟨(R (R Z2022 u7 7) u47 47),(R Z6138 u7 7),(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,⟨Z2783,(R (R Z7631 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1419,Z5497,Z1419,Z1419⟩,⟨(R u107 Z2235 107),(R Z6658 u40 40),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2975,(R Z7833 u40 40),Z2975,Z2975⟩⟩,⟨⟨Z565,Z4499,Z565,Z565⟩,⟨(R u15 Z1591 15),(R (R Z5650 u26 26) u90 90),(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u49 Z2499 49),(R Z6973 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3163⟩,⟨⟨Z982,Z4957,Z982,Z982⟩,⟨(R Z1859 u40 40),Z5800,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2659,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2659,Z2659⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u23 (R Z1169 u7 7) 23) u24 24),Z5361,(R (R u23 (R Z1169 u7 7) 23) u24 24),(R (R u23 (R Z1169 u7 7) 23) u24 24)⟩,⟨Z2078,(R (R Z6348 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2818,(R (R Z7674 u24 24) u40 40),Z2818,Z2818⟩⟩,⟨⟨(R Z296 u72 72),Z4348,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1448,(R (R Z5592 u26 26) u90 90),Z1448,Z1448⟩,⟨(R u43 Z2251 43),Z6729,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u80 Z609 80),Z4588,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u80 Z1659 80),Z5687,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2520 113),Z7032,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z1009,(R (R Z4987 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1882,Z5830,Z1882,Z1882⟩,⟨Z2677,(R Z7429 u24 24),Z2677,Z2677⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1278 u26 26),Z5417,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6466 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R (R Z7753 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4440 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1503 93),(R (R Z5618 u26 26) u90 90),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4648,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R (R Z7106 u7 7) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3319⟩,⟨⟨Z1034,Z5015,Z1034,Z1034⟩,⟨(R u109 Z1936 109),Z5854,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3602⟩⟩,⟨⟨⟨Z165,Z3874,Z165,Z165⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨(R Z2206 u110 110),(R (R Z6568 u64 64) u128 128),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2921 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4461 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (R Z5634 u26 26) u90 90),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z907 u26 26),Z4716,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u43 Z1789 43),Z5775,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R (R (R Z7144 u7 7) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3380⟩,⟨⟨Z1101,Z5039,Z1101,Z1101⟩,⟨Z1976,Z6012,Z1976,Z1976⟩,⟨Z2764,(R (R Z7565 u64 64) u128 128),Z2764,Z2764⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,Z5044,Z1112,Z1112⟩,⟨Z1988,(R Z6054 u24 24),Z1988,Z1988⟩,⟨Z2772,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z187,Z3880,Z187,Z187⟩,⟨Z1399,Z5475,Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z6594,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7804 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z4466 u26 26) u90 90),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u78 Z1561 78),(R (R Z5639 u26 26) u90 90),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2435,(R Z6934 u24 24),Z2435,Z2435⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z930 u90 90),Z4730,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1818 107),Z5781,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R (R Z7159 u7 7) u40 40),Z2628,Z2628⟩,Z3397⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1138,(R (R Z5344 u26 26) u90 90),Z1138,Z1138⟩,⟨Z2032,Z6198,Z2032,Z2032⟩,⟨Z2789,(R Z7650 u24 24),Z2789,Z2789⟩⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨Z1430,Z5502,Z1430,Z1430⟩,⟨(R u107 Z2240 107),Z6674,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2989,(R (R (R Z7842 u40 40) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z590 u16 16),Z4560,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1611 93),Z5667,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2509 113),(R Z7003 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z988 u87 87),Z4962,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,Z5809,Z1866,Z1866⟩,⟨Z2665,(R (R Z7292 u64 64) u128 128),Z2665,Z2665⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1238,Z5385,Z1238,Z1238⟩,⟨Z2087,(R (R Z6398 u64 64) u128 128),Z2087,Z2087⟩,⟨Z2834,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4360,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1459,(R (R Z5597 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u107 Z2272 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4608,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5696,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z7081 u7 7) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z1021,Z4994,Z1021,Z1021⟩,⟨Z1888,Z5837,Z1888,Z1888⟩,⟨(R u49 Z2682 49),Z7457,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),(R (R Z5436 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,(R Z6480 u24 24),Z2176,Z2176⟩,⟨Z2876,(R (R Z7762 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z459,(R (R Z4448 u26 26) u90 90),Z459,Z459⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (R Z5623 u26 26) u90 90),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6847 u64 64) u128 128),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3080⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4684,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z5760,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R Z7114 u7 7) u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3328⟩,⟨⟨Z1039,Z5023,Z1039,Z1039⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨Z2745,(R Z7507 u24 24),Z2745,Z2745⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,Z5048,Z1122,Z1122⟩,⟨(R Z1994 u110 110),Z6066,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2776,Z7601,Z2776,Z2776⟩⟩,⟨⟨(R Z192 u72 72),Z3884,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1408,Z5485,Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R (R Z7816 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4474,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u15 Z1578 15),(R (R Z5643 u26 26) u90 90),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6942,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z934 u90 90),Z4942,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1830 107),Z5785,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,(R (R (R Z7169 u7 7) u64 64) u128 128),Z2646,Z2646⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,(R (R Z5348 u26 26) u90 90),Z1145,Z1145⟩,⟨Z2043,(R Z6302 u24 24),Z2043,Z2043⟩,⟨(R u23 Z2796 23),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u8 Z263 8),Z4312,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1435 u26 26),Z5506,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u90 90),(R (R Z7848 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 Z597 80),Z4576,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5671,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),(R Z7016 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3189⟩,⟨⟨Z993,(R (R Z4979 u26 26) u90 90),Z993,Z993⟩,⟨Z1874,Z5816,Z1874,Z1874⟩,⟨Z2670,Z7414,Z2670,Z2670⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5401,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R Z2098 u72 72),(R (R Z6448 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2838 u87 87),(R (R (R Z7722 u40 40) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z4424 u26 26) u90 90),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1463 u90 90),(R (R Z5611 u26 26) u90 90),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2276 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4617,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5700,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7089 u7 7) u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3255⟩,⟨⟨Z1027,Z4998,Z1027,Z1027⟩,⟨(R u45 Z1898 45),Z5842,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),(R Z7474 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3860,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1383,(R (R Z5440 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2196,Z6498,Z2196,Z2196⟩,⟨Z2885,(R (R Z7775 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4452 u26 26) u90 90),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1519,(R (R Z5627 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2323 109),(R (R (R Z6873 u40 40) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3093⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1777,Z5766,Z1777,Z1777⟩,⟨(R u49 Z2578 49),(R Z7125 u7 7),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3352⟩,⟨⟨(R Z1067 u29 29),Z5028,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1967 u40 40),Z5866,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2751,(R (R Z7530 u64 64) u128 128),Z2751,Z2751⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z5053,Z1128,Z1128⟩,⟨(R (R (R Z2018 u7 7) u40 40) u47 47),(R (R Z6098 u64 64) u128 128),(R (R (R Z2018 u7 7) u40 40) u47 47),(R (R (R Z2018 u7 7) u40 40) u47 47)⟩,⟨Z2780,(R (R (R Z7622 u40 40) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R Z218 u7 7),Z4064,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2963,(R (R Z7829 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z554 107),Z4484,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u15 Z1582 15),(R (R Z5647 u26 26) u90 90),(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R u49 Z2491 49),Z6962,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z970,Z4950,Z970,Z970⟩,⟨Z1847,Z5793,Z1847,Z1847⟩,⟨Z2650,Z7195,Z2650,Z2650⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1161 23),Z5353,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2048,(R Z6328 u40 40),Z2048,Z2048⟩,⟨Z2808,(R (R Z7667 u24 24) u40 40),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z290 78),Z4324,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1445,(R (R Z5589 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2248 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u80 Z604 80),Z4585,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5684,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7023 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z1003,(R (R Z4984 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1879,Z5826,Z1879,Z1879⟩,⟨Z2674,(R Z7424 u24 24),Z2674,Z2674⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1253 u72 72),Z5411,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6460 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7746,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4437 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R (R Z5615 u26 26) u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),(R Z6824 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3054⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),Z4636,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47)⟩,⟨Z1749,Z5706,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7099 u7 7),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1031,Z5012,Z1031,Z1031⟩,⟨(R u109 Z1925 109),Z5850,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3864,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1389,Z5446,Z1389,Z1389⟩,⟨(R Z2203 u110 110),Z6554,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2891 u128 128),(R Z7783 u40 40),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z489,(R (R Z4456 u26 26) u90 90),Z489,Z489⟩,⟨(R u93 Z1547 93),(R (R Z5631 u26 26) u90 90),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2331 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z904 u26 26),Z4704,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1781,Z5772,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7135 u7 7),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3372⟩,⟨⟨(R Z1091 u87 87),Z5035,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1972,Z5872,Z1972,Z1972⟩,⟨Z2757,(R (R (R Z7556 u40 40) u64 64) u128 128),Z2757,Z2757⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z5314 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2025,(R (R (R Z6166 u7 7) u64 64) u128 128),Z2025,Z2025⟩,⟨Z2784,(R (R Z7632 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),Z4092,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1420,Z5498,Z1420,Z1420⟩,⟨(R u107 Z2236 107),(R Z6666 u40 40),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2978,(R (R (R Z7836 u40 40) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z567,Z4500,Z567,Z567⟩,⟨(R u23 (R u15 Z1592 15) 23),(R (R Z5651 u26 26) u90 90),(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R u49 Z2505 49),(R (R Z6976 u24 24) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3165⟩,⟨⟨(R Z983 u87 87),Z4958,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1861,Z5801,Z1861,Z1861⟩,⟨Z2661,(R (R Z7264 u64 64) u128 128),Z2661,Z2661⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u23 Z1170 23) u24 24),Z5362,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2080,(R Z6356 u24 24),Z2080,Z2080⟩,⟨Z2819,(R (R Z7675 u24 24) u40 40),Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4350,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1449,(R (R Z5593 u26 26) u90 90),Z1449,Z1449⟩,⟨(R u43 Z2252 43),(R (R Z6730 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 Z610 80),Z4589,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u80 Z1663 80),Z5690,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2521 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3211⟩,⟨⟨Z1016,(R (R Z4988 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1884,Z5831,Z1884,Z1884⟩,⟨Z2678,(R Z7430 u24 24),Z2678,Z2678⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5431 u26 26) u90 90),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6470 u24 24) u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R Z7755 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4442 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1505 93),(R (R Z5619 u26 26) u90 90),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2308 45),Z6839,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4668,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z7107 u7 7) u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3321⟩,⟨⟨Z1035,Z5016,Z1035,Z1035⟩,⟨Z1939,Z5856,Z1939,Z1939⟩,⟨Z2731,(R (R Z7500 u64 64) u128 128),Z2731,Z2731⟩,Z3613⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1394,Z5450,Z1394,Z1394⟩,⟨(R u43 Z2212 43),Z6574,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z500,(R (R Z4462 u26 26) u90 90),Z500,Z500⟩,⟨(R u93 Z1554 93),(R (R Z5635 u26 26) u90 90),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2337 45),Z6902,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z908 u26 26),Z4720,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u43 Z1792 43),Z5776,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),(R (R Z7146 u7 7) u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3392⟩,⟨⟨Z1102,Z5040,Z1102,Z1102⟩,⟨Z1979,Z6014,Z1979,Z1979⟩,⟨Z2768,(R (R Z7566 u64 64) u128 128),Z2768,Z2768⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,Z5045,Z1113,Z1113⟩,⟨(R Z1990 u110 110),(R Z6056 u24 24),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2773,(R Z7591 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R Z188 u72 72),Z3881,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1403,Z5479,Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R (R (R Z7807 u40 40) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4467 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u78 Z1565 78),(R (R Z5640 u26 26) u90 90),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6937,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z931 u90 90),Z4732,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1819 107),Z5782,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2633,(R (R Z7160 u7 7) u40 40),Z2633,Z2633⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z5345 u26 26) u90 90),Z1140,Z1140⟩,⟨Z2035,Z6218,Z2035,Z2035⟩,⟨(R u23 Z2791 23),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4262 u26 26) u90 90),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1431,Z5503,Z1431,Z1431⟩,⟨(R u107 Z2241 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2993,Z7844,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z592 80),Z4566,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5668,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2510 113),Z7005,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z989,Z4963,Z989,Z989⟩,⟨Z1867,Z5812,Z1867,Z1867⟩,⟨Z2667,(R Z7399 u24 24),Z2667,Z2667⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1240,Z5392,Z1240,Z1240⟩,⟨Z2089,(R Z6404 u24 24),Z2089,Z2089⟩,⟨(R Z2835 u87 87),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4421 u26 26) u90 90),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1460 u90 90),(R (R Z5608 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2273 107),(R Z6794 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4612,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5697,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7082 u7 7),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3237 u47 47)⟩,⟨⟨Z1022,Z4995,Z1022,Z1022⟩,⟨Z1889,Z5839,Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R (R Z7460 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R (R Z5437 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2177,(R Z6486 u24 24),Z2177,Z2177⟩,⟨Z2878,(R (R Z7765 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z463,(R (R Z4449 u26 26) u90 90),Z463,Z463⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (R Z5624 u26 26) u90 90),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u109 Z2319 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3082⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4686,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,Z5763,Z1772,Z1772⟩,⟨Z2574,(R (R Z7115 u7 7) u24 24),Z2574,Z2574⟩,Z3337⟩,⟨⟨Z1040,Z5024,Z1040,Z1040⟩,⟨(R Z1964 u40 40),Z5863,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2748,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2748,Z2748⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,Z5049,Z1124,Z1124⟩,⟨(R Z1995 u110 110),Z6074,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2777,(R (R Z7604 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z193 u72 72),Z3885,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z6630 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,(R (R Z7817 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z542 107),Z4475,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1579,(R (R Z5644 u26 26) u90 90),Z1579,Z1579⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z6945 u64 64) u128 128),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,(R u109 Z3143 109)⟩,⟨⟨Z936,Z4946,Z936,Z936⟩,⟨Z1833,Z5786,Z1833,Z1833⟩,⟨Z2647,(R (R (R Z7171 u7 7) u64 64) u128 128),Z2647,Z2647⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R (R Z5349 u26 26) u90 90),Z1146,Z1146⟩,⟨Z2044,(R Z6304 u24 24),Z2044,Z2044⟩,⟨(R u23 Z2797 23),(R (R Z7661 u24 24) u40 40),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4318 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1437 u26 26),Z5507,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2245 43),(R (R Z6700 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2997 u90 90),(R (R Z7850 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z599,Z4578,Z599,Z599⟩,⟨(R (R Z1648 u16 16) u64 64),Z5677,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z7018,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3191⟩,⟨⟨Z997,(R (R Z4981 u26 26) u90 90),Z997,Z997⟩,⟨Z1875,Z5820,Z1875,Z1875⟩,⟨Z2671,(R Z7417 u40 40),Z2671,Z2671⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,⟨(R (R Z1250 u72 72) u87 87),Z5403,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R Z2099 u72 72),(R Z6454 u24 24),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2839 u87 87),(R (R Z7732 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z4430 u26 26) u90 90),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨Z1464,(R (R Z5612 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u107 Z2277 107),(R Z6820 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u15 Z736 15),Z4618,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1731,Z5701,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z7092 u7 7),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1028,Z4999,Z1028,Z1028⟩,⟨(R u45 Z1899 45),Z5846,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),(R Z7475 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3861,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1385,(R (R Z5441 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2197,(R (R Z6530 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2887 u128 128),(R Z7776 u40 40),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4453 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1534,(R (R Z5628 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u109 Z2325 109),Z6874,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3094⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4696,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z5768,Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R (R (R Z7127 u7 7) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3357⟩,⟨⟨(R u93 Z1076 93),Z5031,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,Z5867,Z1968,Z1968⟩,⟨Z2754,(R (R Z7538 u64 64) u128 128),Z2754,Z2754⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1131,Z5054,Z1131,Z1131⟩,⟨(R (R (R Z2020 u7 7) u40 40) u47 47),(R (R Z6100 u64 64) u128 128),(R (R (R Z2020 u7 7) u40 40) u47 47),(R (R (R Z2020 u7 7) u40 40) u47 47)⟩,⟨Z2781,(R (R Z7626 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4070 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,Z5495,Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R (R Z6652 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u26 26),(R (R Z7831 u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),Z4497,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 (R u15 Z1589 15) 23),(R (R Z5648 u26 26) u90 90),(R u23 (R u15 Z1589 15) 23),(R u23 (R u15 Z1589 15) 23)⟩,⟨(R u49 Z2495 49),Z6967,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z971,(R (R Z4953 u26 26) u90 90),Z971,Z971⟩,⟨Z1853,Z5796,Z1853,Z1853⟩,⟨Z2651,(R Z7203 u24 24),Z2651,Z2651⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1163 23),Z5358,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2076,Z6340,Z2076,Z2076⟩,⟨Z2815,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z291 78),Z4340,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1446,(R (R Z5590 u26 26) u90 90),Z1446,Z1446⟩,⟨(R u43 Z2249 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z605,Z4586,Z605,Z605⟩,⟨Z1656,Z5685,Z1656,Z1656⟩,⟨(R u113 Z2518 113),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z1004,(R (R Z4985 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1880,Z5827,Z1880,Z1880⟩,⟨Z2675,(R Z7425 u24 24),Z2675,Z2675⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5415,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6462 u24 24),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7747 u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4438 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u93 Z1497 93),(R (R Z5616 u26 26) u90 90),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),(R Z6825 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3061⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),Z4640,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨Z1753,Z5707,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R (R Z7101 u7 7) u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3263⟩,⟨⟨Z1032,Z5013,Z1032,Z1032⟩,⟨(R u109 Z1930 109),Z5851,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3866,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1391,Z5447,Z1391,Z1391⟩,⟨(R Z2204 u110 110),Z6560,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2892 u128 128),(R Z7785 u40 40),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4458 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 (R u78 Z1548 78) 93),(R (R Z5632 u26 26) u90 90),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u45 Z2332 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z905 u26 26),Z4708,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1782,Z5773,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R (R (R Z7136 u7 7) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3375⟩,⟨⟨Z1095,Z5036,Z1095,Z1095⟩,⟨Z1973,(R Z5984 u24 24),Z1973,Z1973⟩,⟨Z2762,(R (R Z7560 u64 64) u128 128),Z2762,Z2762⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R (R Z5340 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2026,(R (R (R Z6168 u7 7) u64 64) u128 128),Z2026,Z2026⟩,⟨Z2785,(R Z7644 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1421,Z5499,Z1421,Z1421⟩,⟨(R u107 Z2237 107),(R (R (R Z6669 u40 40) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2983,(R Z7838 u40 40),Z2983,Z2983⟩⟩,⟨⟨Z579,Z4506,Z579,Z579⟩,⟨(R u93 Z1599 93),(R (R Z5652 u26 26) u90 90),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2506 113),(R Z6978 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3176⟩,⟨⟨(R Z984 u87 87),Z4959,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1862 u40 40),Z5804,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2662,(R (R Z7271 u64 64) u128 128),Z2662,Z2662⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u23 (R Z1171 u7 7) 23) u24 24),Z5375,(R (R u23 (R Z1171 u7 7) 23) u24 24),(R (R u23 (R Z1171 u7 7) 23) u24 24)⟩,⟨Z2081,Z6366,Z2081,Z2081⟩,⟨Z2821,(R (R Z7676 u24 24) u40 40),Z2821,Z2821⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4352,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1456,(R (R Z5594 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2269 107),(R (R Z6736 u7 7) u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z611,Z4592,Z611,Z611⟩,⟨(R u80 Z1665 80),Z5691,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨Z2522,(R (R Z7036 u64 64) u128 128),Z2522,Z2522⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z1017,(R (R Z4989 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1885,Z5833,Z1885,Z1885⟩,⟨Z2679,(R (R (R Z7433 u24 24) u64 64) u128 128),Z2679,Z2679⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R Z5433 u26 26) u90 90),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6472 u24 24) u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R Z7756 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4444 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1507 93),(R (R Z5620 u26 26) u90 90),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2309 45),Z6843,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4676,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1768,Z5757,Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R (R Z7108 u7 7) u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3323⟩,⟨⟨Z1036,Z5018,Z1036,Z1036⟩,⟨Z1943,Z5859,Z1943,Z1943⟩,⟨Z2734,(R Z7502 u24 24),Z2734,Z2734⟩,Z3614⟩⟩,⟨⟨⟨Z176,Z3876,Z176,Z176⟩,⟨Z1395,Z5451,Z1395,Z1395⟩,⟨(R u43 Z2213 43),(R Z6578 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4463 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R u78 Z1555 78) 93),(R (R Z5636 u26 26) u90 90),(R u93 (R u78 Z1555 78) 93),(R u93 (R u78 Z1555 78) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6910,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3105⟩,⟨⟨Z921,Z4724,Z921,Z921⟩,⟨(R u43 Z1802 43),Z5777,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R Z7149 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3393⟩,⟨⟨Z1103,Z5041,Z1103,Z1103⟩,⟨Z1981,(R (R Z6026 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2769,(R Z7569 u24 24),Z2769,Z2769⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35267 ok35267)
