import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34929 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 1153055656032239652) (lf 90117)) (node (lf 1035927981128999074) (lf 927851487487967304) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638307647519) (lf 9150539916047970631720) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 9002839845076273135624) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432581) (lf 3228003) (lf 855780690384879664) (lf 84122371432581)) (node (lf 59926672416805) (lf 79168729890832) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 927847081589604398) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052578913616040) (lf 96766553096206) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1187857) (lf 774708756306296856) (lf 8707908142365311565886) (lf 1187857)) (node (lf 132503030833321) (lf 864774695634190360) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 7822320312737077985344) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347153) (lf 17181212708) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330573028832560988180) (lf 927848737165393964) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655833) (lf 7084369466302363254814) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 1062965522348212272) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 129757942218856) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597587) (lf 3522871) (lf 1071947978161750054) (lf 1597587)) (node (lf 57727649128485) (lf 1080980471888609364) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187619047702584) (lf 7822239236948668891180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 90169349013516) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3457393) (lf 9003074054247129382960) (lf 2885804043)) (node (lf 130304007577765) (lf 954842291477364752) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 1080987063388209198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177963) (lf 7010591488410552565774) (lf 16175177963) (lf 16175177963))) (node (node (lf 97316511015053) (lf 1080953530968047640) (lf 97316511015053) (lf 97316511015053)) (node (lf 100067571941522) (lf 1080947480969297944) (lf 100067571941522) (lf 100067571941522)) (node (lf 16174948553) (lf 8855392028460266979400) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 130853293113386) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 116559171977262) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023577) (lf 8265042151815214858270) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 7010393326728413020168) (lf 16711950553) (lf 16711950553)) (node (lf 210014909087806) (lf 765702100633337892) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 855777391849996330) (lf 13221601413)) (node (lf 128105521160357) (lf 8264825971336519286800) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 7010501415318493364236) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 3408255) (lf 1153025970157371442) (lf 11610988683)) (node (lf 25841409253391) (lf 8855364976076177129488) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906513093) (lf 7600959378354602573878) (lf 15906513093) (lf 15906513093)) (node (lf 62129856700463) (lf 17181081620) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013707411) (lf 927848736225869854) (lf 12013707411) (lf 12013707411)) (node (lf 7852236857) (lf 8265096191712208519192) (lf 7852236857) (lf 7852236857)) (node (lf 64327135043605) (lf 1004417075643023374) (lf 64327135043605) (lf 64327135043605)) (node (lf 991351) (lf 134152364916786) (lf 991351) (lf 991351))) (node (node (lf 1288063580369010702) (lf 1008913531129298998) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1116998273120665752) (lf 7600833269868454576168) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 12765696388744587329562) (lf 17180983304) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3195139) (lf 801730897652367396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 9003074050948594499626) (lf 13356032135)) (node (lf 1053936882281627786) (lf 756683906128085008) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630279) (lf 100059450884142) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1153018271025725452) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789794827) (lf 89619861815312) (lf 140750239547452) (lf 43432789794827)) (node (lf 62126769446959) (lf 756688304174596120) (lf 62126769446959) (lf 62126769446959)) (node (lf 12322920480632667160590) (lf 1080969471201902650) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856946225) (lf 855765297222090772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 927848736896958504) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 774706001218994206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 1004393987374891044) (lf 974871) (lf 974871)) (node (lf 13872496543863466033208) (lf 16375513148) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3020234789) (lf 136350381572154) (lf 3020234789) (lf 3020234789)) (node (lf 35738356244535) (lf 900812289283145768) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401323098192) (lf 7674611221371986198536) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391763) (lf 936838887815741476) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 8560081975002093977638) (lf 1138821)) (node (lf 1384489) (lf 1080973874818842696) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 94561892679724) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 1044909887320457224) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 3211625) (lf 1062946276330930224) (lf 110511187370117)) (node (lf 33538124849165) (lf 1008885487811018768) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877828) (lf 1116998268757737518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 129751902421006) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 819744752580083736) (lf 8707908145663846449220) (lf 44531361898505)) (node (lf 106114751733905) (lf 1008889885857529880) (lf 106114751733905) (lf 106114751733905)) (node (lf 12396716465226540187664) (lf 7822347334334842257472) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419314353) (lf 11140562982) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715094462613) (lf 1008913530458210348) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023607) (lf 8855256897381701435422) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 1099000916571226162) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 17181818990) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 7010555475006696325162) (lf 1409359877)) (node (lf 57727649128457) (lf 1117015863829921888) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691389105) (lf 864785690750566444) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3375481) (lf 8781478939281100046386) (lf 13624254603)) (node (lf 1062946280693907620) (lf 7379562399781945344016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443769480) (lf 900819985864540214) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175177957) (lf 936826793187835918) (lf 16175177957) (lf 16175177957))) (node (node (lf 97316510998665) (lf 878294296917508126) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094107699) (lf 7822284261949826400280) (lf 4094107699) (lf 4094107699)) (node (lf 16174948497) (lf 9150539936938691559502) (lf 16174948497) (lf 16174948497)) (node (lf 8121131109) (lf 11811651632) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579283) (lf 131952334995502) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184567) (lf 9150512888952648220702) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711884953) (lf 7010402333927667777544) (lf 16711884953) (lf 16711884953)) (node (lf 17249018081) (lf 8781415881189735350308) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1062942977796046890) (lf 1105927)) (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734143692805) (lf 8855337969871575646252) (lf 46734143692805) (lf 46734143692805)) (node (lf 16577781927) (lf 747674507984289804) (lf 16577781927) (lf 16577781927))) (node (node (lf 11611021453) (lf 3539327) (lf 855785088431390776) (lf 11611021453)) (node (lf 34637770711055) (lf 9150539902853831098384) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756332376260) (lf 9150485880549023481910) (lf 129756332376260) (lf 129756332376260)) (node (lf 110620845065368920025317422) (lf 7010501419716539875348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074131) (lf 1080953531370700830) (lf 46730922074131) (lf 46730922074131)) (node (lf 4093943829) (lf 9150593950447406153752) (lf 4093943829) (lf 4093943829)) (node (lf 102762974708232082422267924) (lf 14966669354) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974903) (lf 107764488110136) (lf 974903) (lf 974903))) (node (node (lf 999886538786652302) (lf 1116999922186387510) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576115755) (lf 9150359772062875484200) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 6789140484234552836104) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 8781451909986754379812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 801737494722134064) (lf 22541666230281)) (node (lf 26941055131685) (lf 8855193839290336739344) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 954863182198259758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 936825693676208140) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113809185431691) (lf 900827137522073616) (lf 140750642249788) (lf 113809185431691)) (node (lf 62125695672361) (lf 774702701878804504) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297862) (lf 1080973869248479290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 1153025968144105492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893319) (lf 107213926809644) (lf 10268893319) (lf 10268893319)) (node (lf 135802505339063) (lf 7822194193255813709854) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777863) (lf 122606552842276) (lf 1777863) (lf 1777863)) (node (lf 141303956300021) (lf 129755123646526) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125905424130181) (lf 900825483422752832) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356211759) (lf 1116985074618155048) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556769360) (lf 792708305234821128) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473689) (lf 1098968476816998436) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 828753594928267302) (lf 1138823)) (node (lf 57727112241189) (lf 1080977173353726030) (lf 57727112241189) (lf 57727112241189)) (node (lf 12886466718) (lf 954857684640055340) (lf 12886466718) (lf 12886466718)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3195245) (lf 8707718983484380266544) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 7084369458605781860368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485861384) (lf 1080973869248479278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 747675607495917582) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 878307490654584856) (lf 1153051262549065832) (lf 44533509398541)) (node (lf 864788446778294416) (lf 8264961083723387158552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14027448465) (lf 8855392024062220468288) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464107210014896) (lf 130853024677926) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 119309428007049) (lf 100066497314862) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543145) (lf 954849988058759198) (lf 4362543145) (lf 4362543145)) (node (lf 8120901705) (lf 129756532932668) (lf 8120901705) (lf 8120901705)) (node (lf 17248985325) (lf 747687702123823140) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 1153018273038991402) (lf 2483200005)) (node (lf 101716705222823) (lf 5829855753602429288464) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115624272048) (lf 1008900880973905964) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3473785) (lf 882803388063383602) (lf 11476885643)) (node (lf 26941189349415) (lf 8855301925681393827856) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 1080963973643714614) (lf 1925323) (lf 1925323)) (node (lf 16175177901) (lf 93468420816916) (lf 16175177901) (lf 16175177901))) (node (node (lf 936828446616682632) (lf 819744752982736926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094058533) (lf 7600959361861928157208) (lf 4094058533) (lf 4094058533)) (node (lf 132506252353681) (lf 9150666047623862812768) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905641320661) (lf 129754184122416) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10335977612) (lf 100066497347638) (lf 10335977612) (lf 10335977612)) (node (lf 106115288604825) (lf 8855446048566051340318) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007709) (lf 96766150443016) (lf 1007709) (lf 1007709)) (node (lf 17248821441) (lf 792723698397610020) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3490127) (lf 8707718980185845383210) (lf 4764852231)) (node (lf 8560118005452542083208) (lf 7084261372214724771856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14295834821) (lf 8855364991469339918380) (lf 14295834821) (lf 14295834821)) (node (lf 66527500738633) (lf 765688906493804556) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155205) (lf 878285499884830736) (lf 140749836877880) (lf 1155205)) (node (lf 26941189365801) (lf 6346391613663047041048) (lf 26941189365801) (lf 26941189365801)) (node (lf 129756332327052) (lf 8855392018564662329398) (lf 129756332327052) (lf 129756332327052)) (node (lf 131957436268774) (lf 6789203541226405904404) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108257235091) (lf 774711505823563816) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716799950966112276) (lf 6715371534432717832222) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 972894631594852500) (lf 1826876) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880247) (lf 134152767569976) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 109964249595962) (lf 303139) (lf 303139)) (node (lf 94905178124558541550600218) (lf 1008898681950552104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 1153011673687425032) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 7010591500505180471332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 828759092486406192) (lf 79791760605864921497911300)) (node (lf 33538124898341) (lf 7084324422609508073488) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 105557411708974) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803241) (lf 140746884087820) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 1008895936393117712) (lf 1062977062656868412) (lf 113810124955787)) (node (lf 35737416572945) (lf 7379472332187444281368) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092016033906830) (lf 1117005965339246650) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312604388730732592) (lf 97867541135396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546503) (lf 107213926907948) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 819741997224280094) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 140752454975524) (lf 2023635) (lf 2023635)) (node (lf 141303956283577) (lf 129755526299716) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1026913085091496068) (lf 954870336271843392) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362592303) (lf 8265006128515753967656) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 8707655911099364409352) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408159) (lf 8707800041680603316260) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 855775192826740774) (lf 1204363)) (node (lf 31338833174537) (lf 1117005970372755534) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356228145) (lf 819749694074175532) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 78074720927756) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3342703) (lf 1153035865627951152) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 9150404794865009737744) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 1080977167783411758) (lf 119311039013061) (lf 119311039013061)) (node (lf 1639371844329750628) (lf 792711603769704462) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10035389090457605750796) (lf 927848735823216664) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564830864) (lf 900803493190123544) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132506252353743) (lf 8265069196502723313736) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577896691) (lf 11408998442) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 105564055535662) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120639529) (lf 7379562407478526738462) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 1071979320820219984) (lf 14564368585) (lf 14564368585)) (node (lf 16779215084) (lf 1153012775078117412) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 828755793951522858) (lf 11074084997)) (node (lf 101716705222821) (lf 7084234350616960499728) (lf 101716705222821) (lf 101716705222821)) (node (lf 1597507) (lf 7600923344060025405484) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 6493992581253686394892) (lf 7449944167) (lf 7449944167))) (node (node (lf 1206988890464952330) (lf 3219847) (lf 1098976173398392882) (lf 1206988890464952330)) (node (lf 26941189316623) (lf 8265042144118633463824) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 7822284278442500816950) (lf 15772246155) (lf 15772246155)) (node (lf 1941677) (lf 104463537258516) (lf 1941677) (lf 1941677))) (node (node (lf 3422724115) (lf 864780749256523806) (lf 3422724115) (lf 3422724115)) (node (lf 7852154917) (lf 9150485864056349065240) (lf 7852154917) (lf 7852154917)) (node (lf 1728707) (lf 1004392886252634124) (lf 1728707) (lf 1728707)) (node (lf 136905641205973) (lf 11945869362) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1212556) (lf 900827140072210486) (lf 1212556) (lf 1212556)) (node (lf 864792845495894168) (lf 6715389554328785485864) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679963) (lf 114358336749576) (lf 679963) (lf 679963)) (node (lf 141303419248833) (lf 8707655926492527198244) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 8560226092389193351210) (lf 13355786375)) (node (lf 32438747504683) (lf 8855148803294062952464) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111478853765) (lf 9150539918246993887276) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 1153014972490792972) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43431850270727) (lf 878296495001272336) (lf 1153055657374416952) (lf 43431850270727)) (node (lf 35737416622121) (lf 8855148807692109463576) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322920481182758551622) (lf 9150666024534118629430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 131407344877774) (lf 1153019371074240532) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14295408773) (lf 107213658472488) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 8264898036627138740254) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 15973736558) (lf 974937) (lf 974937)) (node (lf 66528306077753) (lf 13959299132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 123156241842234) (lf 1368227) (lf 1368227)) (node (lf 4094124077) (lf 7822239234749645635624) (lf 4094124077) (lf 4094124077)) (node (lf 1843423) (lf 8707610875103090622472) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 8781478931584518651940) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499207) (lf 3514795) (lf 8707691961886615994416) (lf 110510650499207)) (node (lf 59927477723179) (lf 8264916043329066860560) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 123151745237038) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063144) (lf 1153051256375050252) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 927820697673220230) (lf 1116999919636250640) (lf 1099008059235991612) (lf 927820697673220230)) (node (lf 91882494649641645491191848) (lf 8855211858086892765208) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 44535523123217) (lf 1080987063388209210) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363537) (lf 114360215797796) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 31337759301641) (lf 878307491996762156) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 1008893184392413214) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 1004403883784994864) (lf 2023623) (lf 2023623)) (node (lf 9445854497302812360888) (lf 129756331606096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88859811120682653817520134) (lf 1080971125838446656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228341815) (lf 8265042157312772997160) (lf 4228341815) (lf 4228341815)) (node (lf 1892581) (lf 1153019370268934152) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 9003056033251550101540) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 765703200144965670) (lf 90119)) (node (lf 1035920284480454790) (lf 954873085252239432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228309039) (lf 8855446054063609479208) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1153022668803866632) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454789) (lf 3309923) (lf 882802288551755824) (lf 92918464454789)) (node (lf 33538393350157) (lf 864770297587679248) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120437257) (lf 954868679756480558) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 101164599672846) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 878296495538143256) (lf 8781695118660283990078) (lf 9346855575561)) (node (lf 106114751766673) (lf 900803493190025240) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 8265042170506912530496) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347121) (lf 93469628776486) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 84628054252196339615170568) (lf 954857689941966892) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120639543) (lf 7379517371482252951582) (lf 8120639543) (lf 8120639543)) (node (lf 6510288981) (lf 1071972721602969648) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 130857453863016) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 140748628918310) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1117009268907638868) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702576) (lf 8264961094718503436332) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3482023) (lf 1153051258790969392) (lf 9597722763)) (node (lf 130304007577741) (lf 1008885487811117072) (lf 130304007577741) (lf 130304007577741)) (node (lf 7969930299079227113608) (lf 1117015860944044078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941739) (lf 8781478919489890746382) (lf 1941739) (lf 1941739))) (node (node (lf 114908697059469) (lf 1080971123154092056) (lf 114908697059469) (lf 114908697059469)) (node (lf 133053122240674) (lf 1116976278525132824) (lf 133053122240674) (lf 133053122240674)) (node (lf 14027399313) (lf 9150593976835685220424) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 134151828045866) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 116561319460910) (lf 1302683) (lf 1302683)) (node (lf 66524279021593) (lf 8855337962174994251806) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272217) (lf 1152998479547695112) (lf 15101272217) (lf 15101272217)) (node (lf 210014640652350) (lf 7010528450110397169700) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 882798990016872490) (lf 11074183301)) (node (lf 128104447385737) (lf 8855121781696298680336) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 7600959372857044434988) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155211) (lf 3441023) (lf 1153035865762168882) (lf 1155211)) (node (lf 61026049810471) (lf 9150512881256066826256) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027366541) (lf 7822320307239519846454) (lf 14027366541) (lf 14027366541)) (node (lf 7449960527) (lf 6567779561946705330196) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 3825508373) (lf 8855392002071987912728) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632900) (lf 14161313828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 17181327410) (lf 8121147447) (lf 8121147447))) (node (node (lf 1288063580368977934) (lf 1080963977066709046) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638710399027) (lf 7822194198753371848744) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827019) (lf 6125057697579801018376) (lf 1827019) (lf 1827019)) (node (lf 3252619) (lf 7010564478907416199204) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 1153051258388316202) (lf 7305658333200028598407)) (node (lf 1053936882281627786) (lf 7084306408210998558736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302198343) (lf 864791188308672558) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 801717703512834060) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789794823) (lf 107212047859728) (lf 936856480001851452) (lf 43432789794823)) (node (lf 62125695688721) (lf 7084306412609045069848) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858267791) (lf 927851479636181050) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856913489) (lf 1098959680723976212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 1008913530189774888) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091763) (lf 7084324430306089467934) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104419557378146326) (lf 950356289404665892) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 113643491687329514818043960) (lf 2097212) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274378863047984037892) (lf 136352529055802) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356244527) (lf 954855485616898088) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401323098192) (lf 8560054936911655288840) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375385) (lf 1044925280483246116) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 801731997163995174) (lf 1204357)) (node (lf 26940786663461) (lf 1117002671837872200) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565935550622) (lf 864785690750468140) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 1062924286098374664) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 3309929) (lf 1098975073886765104) (lf 92919001391241)) (node (lf 59927477723173) (lf 1080943082922688528) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135164195684672269221896) (lf 927851479636181038) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 89620398686232) (lf 9003074065242245660740) (lf 44533509398543)) (node (lf 132504104607913) (lf 1080947480969199640) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448521) (lf 8265069192104676802624) (lf 14027448521) (lf 14027448521)) (node (lf 132506789224625) (lf 104464745218086) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094446217) (lf 1080971124496269356) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 9150404802561591132190) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 140752455090226) (lf 6510288969) (lf 6510288969)) (node (lf 17249034485) (lf 17181868148) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 2483101701) (lf 3326269) (lf 8560081977201117233194) (lf 2483101701)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 900814488306401324) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 9395732492) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3408249) (lf 9002839868166017318962) (lf 10403045515)) (node (lf 1062946280693907596) (lf 7600923328666862616592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443753096) (lf 927841584031416374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177957) (lf 1044913185855340558) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559501) (lf 774708756708950046) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825623077) (lf 8265006119719660945432) (lf 3825623077) (lf 3825623077)) (node (lf 132506252353737) (lf 8855446078252865290324) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131093) (lf 104465416306736) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579275) (lf 131954482479150) (lf 10671579275) (lf 10671579275)) (node (lf 101717107875993) (lf 8265096195010743402526) (lf 101717107875993) (lf 101717107875993)) (node (lf 9150593986187708924056) (lf 8559928836122088685576) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17249018049) (lf 1153014974101405732) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1071950177185005610) (lf 1006706695)) (node (lf 128105521160329) (lf 711647909048991760) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940559313576148996) (lf 9150485875051465343020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 6494019602851450667020) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187981) (lf 13086605347) (lf 1062950674377441336) (lf 1187981)) (node (lf 61026049777679) (lf 8855446040869469945872) (lf 61026049777679) (lf 61026049777679)) (node (lf 114362766885004) (lf 8855364996966898057270) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192090831) (lf 9002749779680795328532) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5704425491) (lf 1080971123556745246) (lf 5704425491) (lf 5704425491)) (node (lf 7852236837) (lf 9150666008041444212760) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771093) (lf 14161412144) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 114361557975096) (lf 16712130803) (lf 16712130803))) (node (node (lf 999903581552459926) (lf 105564055535674) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94902964506261946789871642) (lf 819747494782418984) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056403) (lf 738665109706276872) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 9002812838871671652388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 7674647272159237783600) (lf 40133852274697)) (node (lf 33538393350187) (lf 774698303832293392) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 1008906378532012078) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 1044912086343712780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 927848735286345744) (lf 1044949469739221052) (lf 87420906365063)) (node (lf 35737416605713) (lf 6715389545532692463640) (lf 35737416605713) (lf 35737416605713)) (node (lf 8191291231262545068174) (lf 1117002666804314170) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992464) (lf 91270471270436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 819749701120606252) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 8264916051025648255006) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 950367284521107492) (lf 2023641) (lf 2023641)) (node (lf 141303956299961) (lf 130854635290686) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 774711505958748292) (lf 900827140743299136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356211743) (lf 7379562412976084877352) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 7010555456314998652936) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490073) (lf 140748494700580) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 7010591501604692099110) (lf 1204359)) (node (lf 31339370061863) (lf 1117005965339246627) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819284126) (lf 1008900880973807660) (lf 12819284126) (lf 12819284126)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 3244397) (lf 8781505959779352690736) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 7822239221555506102288) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 1117002666804314158) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 7010510423617259749390) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 900809545872900120) (lf 1153052362060709992) (lf 44533509398537)) (node (lf 1080969475564863656) (lf 8855256894083166552088) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085573321) (lf 8855446067257749012544) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 17181229094) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 828746454143238280) (lf 107214597963822) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 1008893184392511518) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 129757338239036) (lf 5973286937) (lf 5973286937)) (node (lf 140754267570412) (lf 7674593222366639472676) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 801734196187250730) (lf 4630814725)) (node (lf 97318121824393) (lf 6346364587667236257808) (lf 97318121824393) (lf 97318121824393)) (node (lf 140750441922744) (lf 1080958476085575724) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3506553) (lf 1044932977064640562) (lf 13624500363)) (node (lf 26941189349391) (lf 9150449830861283524624) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663115) (lf 1116992771199549494) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 97866467393556) (lf 16175177901) (lf 16175177901))) (node (node (lf 936845489248256140) (lf 878301993499017246) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4094058517) (lf 7822320290746845429784) (lf 4094058517) (lf 4094058517)) (node (lf 8855446076609906933904) (lf 1004392885984198664) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662549) (lf 130853695766576) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261716) (lf 107214597996598) (lf 1261716) (lf 1261716)) (node (lf 136902151184553) (lf 9150593953745941037086) (lf 136902151184553) (lf 136902151184553)) (node (lf 761883) (lf 101164197019656) (lf 761883) (lf 761883)) (node (lf 141303956250849) (lf 7010555471708161441828) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 1153025969620500522) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15369576645) (lf 9150512896649229615148) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 7010528436916257636364) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1417357) (lf 878288798419763216) (lf 1153025970560024632) (lf 1417357)) (node (lf 35737416622125) (lf 711652307095502872) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 9150539923744552026166) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 801722101559345172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 878296496611885096) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 756691602709479454) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 14161526846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 17181376568) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 113262784528442) (lf 319523) (lf 319523)) (node (lf 94905178124557991190806554) (lf 1080956277062221864) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056347) (lf 6494001586253917896712) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 7674674287159932289060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 7010591507102250238000) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 7379472327789397770256) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893165191) (lf 109955995090990) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 8707745985290935238668) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955783) (lf 1008913528579162128) (lf 1071984262045827132) (lf 113810124955783)) (node (lf 62126769446953) (lf 7600833261072361553944) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 1008922871206674490) (lf 1712209) (lf 1712209)) (node (lf 132507192107241) (lf 101166076067876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282224791) (lf 864785690750451747) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 86865311285278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 1004399485067329574) (lf 1728663) (lf 1728663)) (node (lf 136905641238713) (lf 130855037943876) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026915284114751620) (lf 1008911880586788928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592287) (lf 8855301938875533361192) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 1153018270757289992) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440927) (lf 9002947946860493013028) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 882796790993616934) (lf 1335435)) (node (lf 57728185999399) (lf 1008922875703066708) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738222010417) (lf 7084369473998944649260) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 639588116927201292) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3375473) (lf 8707908134668730171440) (lf 7379454317793767399558)) (node (lf 130303739125925) (lf 864770297587777552) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1008922871206674478) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429734148749317144620) (lf 7010555459613533536270) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457605750792) (lf 954870333587488792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8855301943827363070096) (lf 927825091356999704) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085573265) (lf 8855365006862502707272) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 107763548586026) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 107215269134382) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8120639513) (lf 8855301933377975222302) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 140752455336016) (lf 16711885013) (lf 16711885013)) (node (lf 17181868268) (lf 6494019616045590200356) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 8560118005998136262698) (lf 13221568645)) (node (lf 97318121808009) (lf 7379382255796850196496) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 7822284272944942678060) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 6567779557548658819084) (lf 7047274567) (lf 7047274567))) (node (node (lf 1206988890464952324) (lf 3416479) (lf 140749434224690) (lf 1206988890464952324)) (node (lf 61026184060967) (lf 8855337954478412857360) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415693) (lf 8265006136212335362102) (lf 14027415693) (lf 14027415693)) (node (lf 1957999) (lf 114359142055956) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 878307491057238046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852154901) (lf 8265069170114444247064) (lf 7852154901) (lf 7852154901)) (node (lf 1990867) (lf 122604942229516) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 104465550524466) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 927848737836482614) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780456) (lf 774711498777133096) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1007691) (lf 127552476479496) (lf 1007691) (lf 1007691)) (node (lf 1157561459784024256) (lf 9002803831672416895012) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 1153035865225297962) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 9150296708473952649232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369674949) (lf 8855446056262632734764) (lf 15369674949) (lf 15369674949)) (node (lf 108807751488355205487820840) (lf 792710504258076684) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 25840603766799) (lf 89619861717008) (lf 1062953972912341052) (lf 25840603766799)) (node (lf 26941189333009) (lf 9150296712871999160344) (lf 26941189333009) (lf 26941189333009)) (node (lf 12322785372643846045710) (lf 900825483422728250) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 828743699323617300) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 864783498371137576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 8855193846986918133790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 2097235) (lf 729111) (lf 729111)) (node (lf 66527500640313) (lf 15570108476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1400995) (lf 123158389325882) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 8264961092519480180776) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 1153012773199069192) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 9002839860469435924516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 8781478938181588418608) (lf 92919001325703)) (node (lf 59926403964941) (lf 8855211853688846254096) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 131948912001070) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855486620552901755048) (lf 6567707501054132387854) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394321764490) (lf 734173610880778264) (lf 140753326932028) (lf 927828394321764490)) (node (lf 91882494649641645356941328) (lf 9150359763266782461976) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192783) (lf 1117015860944044090) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363505) (lf 127554355527716) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759285257) (lf 900814494413422636) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1080950779504082974) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 116010288382000) (lf 1630359) (lf 1630359)) (node (lf 9445854497302812229816) (lf 130855843250256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100616656707719) (lf 1116998271643877440) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576082975) (lf 8265069178910537269288) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 828737102253850632) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1153049058962374692) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 792724797909237798) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1008916278633300040) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309023) (lf 9150593959243499175976) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 882780298319200264) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 3342691) (lf 936845484885508144) (lf 110510650499205)) (node (lf 59927477755949) (lf 927820693310390288) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259970569) (lf 1008911876090232878) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 9529950222) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 89620398587928) (lf 8781713133058793504830) (lf 26939175854093)) (node (lf 132504104607917) (lf 927825091356901400) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843385361) (lf 8855337980866691924032) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057660081) (lf 96768163708966) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560988168) (lf 954870334929666092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 7822239229252087496734) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 140752455073840) (lf 5973385289) (lf 5973385289)) (node (lf 1007675) (lf 17181769832) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1089541) (lf 3391803) (lf 6789194546121779052586) (lf 1089541)) (node (lf 57728185999397) (lf 1080987066810892384) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047669808) (lf 8855256905078282829868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 93467883945996) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3506545) (lf 1153052358302613552) (lf 10403029131)) (node (lf 130303739076749) (lf 1080943082922786832) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 1117024657037197358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 855761998687207438) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697059465) (lf 1116982327987077144) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 7379562404179991855128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16175079633) (lf 9150666034429723279432) (lf 16175079633) (lf 16175079633)) (node (lf 8121131123) (lf 17181261866) (lf 8121131123) (lf 8121131123))) (node (node (lf 1269907) (lf 123156241842222) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 9150485867354883948574) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711885001) (lf 78074452492296) (lf 16711885001) (lf 16711885001)) (node (lf 1720442135784570942) (lf 8560054952304818077732) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 936842186350624810) (lf 13221666949)) (node (lf 101716705222793) (lf 9150269686876188377104) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 7822320301741961707564) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8707601870102859120652) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940485) (lf 3473791) (lf 1153049059901898802) (lf 9731940485)) (node (lf 34637770743823) (lf 8265096187314162008080) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906513037) (lf 8265042165009354391606) (lf 15906513037) (lf 15906513037)) (node (lf 7449927759) (lf 6789140490831622602772) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204069) (lf 9150539907251877609496) (lf 7852204069) (lf 7852204069)) (node (lf 102762089264516544363790356) (lf 14966620196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974963) (lf 12348522552) (lf 974963) (lf 974963))) (node (node (lf 10551816850382935736334) (lf 1080971125167358006) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638710399019) (lf 8264916056523206393896) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056415) (lf 6272631650169745866760) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 7674647265562168016932) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3473751) (lf 1153052357899960362) (lf 1122313)) (node (lf 128654337392778) (lf 7822176171160722800656) (lf 128654337392778) (lf 128654337392778)) (node (lf 6912811079) (lf 900819985864507438) (lf 6912811079) (lf 6912811079)) (node (lf 132506789404841) (lf 855760899175579660) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863667727) (lf 864780748316999696) (lf 1044942872669356092) (lf 43433863667727)) (node (lf 35737416605737) (lf 7379454317788934766616) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967695) (lf 954873077803057210) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 140747420958740) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893331) (lf 1080956280485314600) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 7379472335485979164702) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 1004399484933111844) (lf 1777875) (lf 1777875)) (node (lf 13872496543862660726840) (lf 107764890763326) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 95119098552453) (lf 900825483422728227) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244511) (lf 1008898681950650408) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556802136) (lf 8707628889501600137224) (lf 193520556802136) (lf 193520556802136)) (node (lf 3408153) (lf 1062939679261163556) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 9002812839971183280166) (lf 1335429)) (node (lf 31338833174565) (lf 954876383787122766) (lf 31338833174565) (lf 31338833174565)) (node (lf 12886466742) (lf 900814488306303020) (lf 12886466742) (lf 12886466742)) (node (lf 1925315) (lf 1071931485487333384) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3342697) (lf 140749300006960) (lf 110511187435657)) (node (lf 59926403915789) (lf 1116971880478523408) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527523827993837576) (lf 954873077803057198) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726059) (lf 17181032462) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 107212584730648) (lf 8707908152260916215888) (lf 26939175837705)) (node (lf 132503030800529) (lf 1116976278525034520) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101206735) (lf 8855365002464456196160) (lf 15101206735) (lf 15101206735)) (node (lf 141303419117745) (lf 127554489745446) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307280490633) (lf 1116987276527599660) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136297) (lf 864777994169171998) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 1071979319209607224) (lf 8120967257) (lf 8120967257)) (node (lf 17249034477) (lf 6272640672762163413028) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8707655929791062081578) (lf 4630585349)) (node (lf 97318121824421) (lf 1117024659922944112) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 927836086473277484) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 107761535320076) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3424633) (lf 1153022671622438962) (lf 11476787339)) (node (lf 1062944631225090188) (lf 7822284257551779889168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 954863182198292534) (lf 1663051) (lf 1663051)) (node (lf 132507057823917) (lf 8781587005880947834894) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559497) (lf 878296495940796446) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825623061) (lf 8855301930079440338968) (lf 3825623061) (lf 3825623061)) (node (lf 123709085524113) (lf 9150593983432754987092) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852564565) (lf 114361021104176) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094669) (lf 136350381572142) (lf 10403094669) (lf 10403094669)) (node (lf 136901614297257) (lf 8855392005370522796062) (lf 136901614297257) (lf 136901614297257)) (node (lf 761939) (lf 90169080578056) (lf 761939) (lf 761939)) (node (lf 17248952545) (lf 6567833613938326896676) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 1098971775351881770) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 6715326490739862650896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115941660810297348) (lf 7822347323339725979692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 6567806579146423091212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611021453) (lf 107214597963811) (lf 1071957873766400056) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 9150593946049359642640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129756332376204) (lf 9150512902146787754038) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192058063) (lf 1153011674492731412) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704458261) (lf 1116982328389730334) (lf 5704458261) (lf 5704458261)) (node (lf 7852236821) (lf 6346436652957855711262) (lf 7852236821) (lf 7852236821)) (node (lf 134704470204565) (lf 14966718512) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 127555697705016) (lf 16712130791) (lf 16712130791))) (node (node (lf 999903581552459918) (lf 107215269134394) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558541550665770) (lf 92362869424168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 1153019372147982372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 9002812845468741419056) (lf 40134926016521)) (node (lf 26941055131661) (lf 6715389541134645952528) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503794375) (lf 1080963973643681838) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 1062926485121630220) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113809185431687) (lf 954852740864573456) (lf 1071971067906097212) (lf 113809185431687)) (node (lf 62126769446957) (lf 774702702684110872) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297806) (lf 954876376337989690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 93469494558756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546515) (lf 878301994438541356) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 8855211861385427648542) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 1062972118612672548) (lf 1777815) (lf 1777815)) (node (lf 136905775456441) (lf 134153170223166) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026915284316102818) (lf 927848738507571264) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362592311) (lf 7600923341861002149928) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564909264) (lf 7674638242969750470664) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522841) (lf 8707718976887310499876) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 8707691956389057855526) (lf 1335431)) (node (lf 26940786663433) (lf 1117005968225271886) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 1080958476085477420) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 8707908112678497615880) (lf 1597603) (lf 1597603))) (node (node (lf 7379382255801213173892) (lf 3309933) (lf 8560226095687728234544) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 8264961079325340647440) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 954876376337989678) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 8781397854696597929998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389073414974177288) (lf 900827138058944536) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1080961228892078224) (lf 9150404799263056248856) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 9150666030031676768320) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107209818288) (lf 96768432144426) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972861642219094152) (lf 10939220014) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120705081) (lf 1080950779504181278) (lf 8120705081) (lf 8120705081)) (node (lf 8120901657) (lf 134155384815676) (lf 8120901657) (lf 8120901657)) (node (lf 17181917428) (lf 8560036937906308562980) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 8707664936990316838954) (lf 9463472261)) (node (lf 128104984289447) (lf 684626311284719632) (lf 128104984289447) (lf 128104984289447)) (node (lf 140750441922736) (lf 1116987273641410604) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443547813) (lf 17181016076) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 1062947375842558002) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 7600959357463881646096) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 7379562420672666271798) (lf 15772278987) (lf 15772278987)) (node (lf 1941733) (lf 101165002326036) (lf 1941733) (lf 1941733))) (node (node (lf 936845489248256136) (lf 89620801339422) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852236851) (lf 8265042148516679974936) (lf 7852236851) (lf 7852236851)) (node (lf 696403) (lf 1004393985495842824) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 17181311024) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261708) (lf 864791194952532022) (lf 1261708) (lf 1261708)) (node (lf 136902151184537) (lf 9150666011339979096094) (lf 136902151184537) (lf 136902151184537)) (node (lf 680011) (lf 9127297032) (lf 680011) (lf 680011)) (node (lf 141303956250817) (lf 7674638258362913259556) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 7674728333653995716650) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 7822131135164449013776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13490495621) (lf 8265096202707324796972) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 8560054939110678544396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 756694357259911184) (lf 8707908139066776682552) (lf 1171471)) (node (lf 26941189365777) (lf 7822131139562495524888) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523106831) (lf 8855446061760190873654) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268750) (lf 7010564470111323176980) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10268876933) (lf 107213658374184) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796967) (lf 7379454321087469649950) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 14966833214) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028513516142774) (lf 12751192124) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 352291) (lf 116559171977274) (lf 352291) (lf 352291)) (node (lf 4362575931) (lf 1116985074618056744) (lf 4362575931) (lf 4362575931)) (node (lf 1126021966727823514) (lf 747672308961034248) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3244301) (lf 8560118002699601379364) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 7674674293757002055728) (lf 84122371432583)) (node (lf 59926403964965) (lf 7600833256674315042832) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 113254932627502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 8707908114877520871436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 711647915559436422) (lf 1080971122617221136) (lf 140753058463804) (lf 711647915559436422)) (node (lf 62125695639569) (lf 7822194189957278826520) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 1080980466318344250) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107217) (lf 11006345252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 864785697394393132) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 864777994169073694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023647) (lf 1004417077522071594) (lf 2023647) (lf 2023647)) (node (lf 141303956185273) (lf 17181474884) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 30239724216359) (lf 1008913531800387648) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 7600959370658021179432) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564909264) (lf 6789203534629336137736) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473695) (lf 1153035864822644772) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 936839987327369254) (lf 1597579)) (node (lf 57727112241161) (lf 1008922877850550356) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806208975238779568176) (lf 7379517379178834346028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 7010402336126691033100) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3408241) (lf 8781695110963702595632) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 900799095143612432) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 1080980466318344238) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429734148749317144620) (lf 7010564466812788293646) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10035389090457605734408) (lf 1008895936929988632) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 954846689523875864) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 9150512912042392404040) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 127554758180906) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850651272) (lf 109964249595950) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 7600959365160463040542) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 76974940848136) (lf 14564368537) (lf 14564368537)) (node (lf 210014909153390) (lf 6567806592340562624548) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 8707691958588081111082) (lf 10000375941)) (node (lf 128104984289445) (lf 7600743184681767469072) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940491) (lf 3359103) (lf 8707718984583891894322) (lf 9731940491)) (node (lf 61026184060943) (lf 9150485859658302554128) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906463941) (lf 8855301946572114755638) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 129752305074196) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 900809546275553310) (lf 10134659219) (lf 10134659219)) (node (lf 4094107685) (lf 8855364980474223640600) (lf 4094107685) (lf 4094107685)) (node (lf 1728659) (lf 1062972117002059788) (lf 1728659) (lf 1728659)) (node (lf 1117027414004498644) (lf 107764085456946) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1288046537603203086) (lf 954870335600754742) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1116998273120780440) (lf 7084324435803647606824) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 614427) (lf 129751499767816) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 1153018272636338212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 1153049059365027882) (lf 11208351879)) (node (lf 94569476931722) (lf 6346436645261274316816) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295801989) (lf 9150593961442522431532) (lf 14295801989) (lf 14295801989)) (node (lf 108807456308923179341512744) (lf 7010555458514021908492) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789811215) (lf 107212047761424) (lf 1071961172301299772) (lf 43432789811215)) (node (lf 62125695688745) (lf 6346436649659320827928) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920481182758551566) (lf 954868679756480570) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 878307491728326696) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 774706000413687838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 2097363) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 15838576700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 131952334995514) (lf 1466531) (lf 1466531)) (node (lf 1423172670715281452) (lf 9150404808059149271080) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1826975) (lf 765686707470549000) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 1153022670682914852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 9002839867066505691184) (lf 110511187370119)) (node (lf 33538393350181) (lf 9150359758868735950864) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874311) (lf 136347495383086) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 666610814203101198) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394321764486) (lf 878288798956634136) (lf 140753461166140) (lf 927828394321764486)) (node (lf 106114751766697) (lf 819738698689396760) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412305) (lf 1117024657037197370) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507191877809) (lf 129753378816036) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330428896601853558792) (lf 900827139401121836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 1116979577059917854) (lf 4362543159) (lf 4362543159)) (node (lf 2023575) (lf 950373882396278832) (lf 2023575) (lf 2023575)) (node (lf 9187586568371679461560) (lf 134154378182736) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 127005875314855) (lf 1116999922857476160) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228341807) (lf 8265096200508301541416) (lf 4228341807) (lf 4228341807)) (node (lf 1990885) (lf 8560117987306438590472) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 8781713118765142343716) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1106053) (lf 3195179) (lf 7674638259462424887334) (lf 1106053)) (node (lf 1035927981061849222) (lf 1008916280780783688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228243487) (lf 819749693805674540) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 936823494652952584) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325701) (lf 3178857) (lf 1044931877553012784) (lf 92919001325701)) (node (lf 59926672416781) (lf 954842291477266448) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 1080969471201902638) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 114358739402766) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 107212584632344) (lf 8707800059272789360708) (lf 26939175854089)) (node (lf 132503030833297) (lf 954846689523777560) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 9150485886046581620800) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 101166210285606) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573028832560971784) (lf 1008900885470511148) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 8264961087021922041886) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 122607492366386) (lf 8120901717) (lf 8120901717)) (node (lf 2056435) (lf 17181802604) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3506491) (lf 792726996932493354) (lf 872488965)) (node (lf 57727112224777) (lf 1080987068958376032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187618913452080) (lf 9150404810258172526636) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443580645) (lf 96766418878476) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3252619) (lf 828760191998033970) (lf 11476770955)) (node (lf 792728653582860428) (lf 1116971880478621712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262138234951729288) (lf 864791188308705334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 882783596854083598) (lf 15906726061) (lf 15906726061))) (node (node (lf 114910844559503) (lf 1116999920173121560) (lf 114910844559503) (lf 114910844559503)) (node (lf 133052920774802) (lf 7600923333064909127704) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101206673) (lf 8855392031758801862734) (lf 15101206673) (lf 15101206673)) (node (lf 7852679253) (lf 101166881374256) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269899) (lf 123158389325870) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 8855364983772758523934) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 639585917903945736) (lf 14564270233) (lf 14564270233)) (node (lf 17249018097) (lf 8707628904894762926116) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 1044928579018129450) (lf 13221798021)) (node (lf 128105521225897) (lf 6198817656675055681552) (lf 128105521225897) (lf 128105521225897)) (node (lf 55531042054213) (lf 8265042159511796252716) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 1153011673955860492) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 3506559) (lf 1153055656971763762) (lf 95117487743109)) (node (lf 61026049810447) (lf 8855391997673941401616) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906414733) (lf 8855337975369133785142) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 738671706776043540) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 7852204053) (lf 8855446045267516456984) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632852) (lf 14161362986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 104465953177656) (lf 974951) (lf 974951))) (node (node (lf 105014031999119) (lf 1116992774085738550) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064487979) (lf 8855211866882985787432) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826971) (lf 6493992579054663139336) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 6789203556619568693296) (lf 40133852209157)) (node (lf 1417261) (lf 8264898028930557345808) (lf 1417261) (lf 1417261)) (node (lf 4899528711) (lf 927841584031383598) (lf 4899528711) (lf 4899528711)) (node (lf 136904835915945) (lf 882782497342455820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 1071964470836232252) (lf 87420906365067)) (node (lf 26941055115281) (lf 8264898033328603856920) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532684431) (lf 1008916274136809530) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695761) (lf 9002866873271107174420) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671562903) (lf 1080971124227833896) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091735) (lf 7600833264370896437278) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827033) (lf 1004400584444756004) (lf 1827033) (lf 1827033)) (node (lf 13872496542763149099064) (lf 114361960628286) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125905692598437) (lf 900825489529700416) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 1080956277062320168) (lf 4362592315) (lf 4362592315)) (node (lf 193520556802128) (lf 6789194527430081380360) (lf 193520556802128) (lf 193520556802128)) (node (lf 3424537) (lf 1071946878650122276) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1153019372282200102) (lf 1597573)) (node (lf 22542605918217) (lf 1008919579315667022) (lf 22542605918217) (lf 22542605918217)) (node (lf 105565935550622) (lf 927836086473179180) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925283) (lf 140746615652360) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3178861) (lf 8560145030894435418160) (lf 110512261177481)) (node (lf 59927477723149) (lf 819734300911386640) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877768) (lf 1008916274136809518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 7010501416418004992014) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 864780748853870616) (lf 8781695128555888640080) (lf 44531361882121)) (node (lf 132504104607889) (lf 7822239225953552613400) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948559) (lf 8265096213702441074752) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 129753513033766) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 119309428007061) (lf 1116999921515298860) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279136281) (lf 900806791725006878) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 140752455139384) (lf 6510288921) (lf 6510288921)) (node (lf 16846332141) (lf 6494001601647080685604) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9002803834970951778346) (lf 4630618117)) (node (lf 101716168335525) (lf 1117024662070427760) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197695665) (lf 954857684640153644) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 114358605185036) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3449251) (lf 855781789896507442) (lf 13624270987)) (node (lf 1062946280693858444) (lf 8265006115321614434320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 1008906378532044854) (lf 1695947) (lf 1695947)) (node (lf 1974509) (lf 90169885884436) (lf 1974509) (lf 1974509))) (node (node (lf 792713258540826760) (lf 107212987285534) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7852204083) (lf 9150449835259330035736) (lf 7852204083) (lf 7852204083)) (node (lf 132505178546321) (lf 9150666041026793046100) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712114419) (lf 127555160834096) (lf 16712114419) (lf 16712114419))) (node (node (lf 10335977612) (lf 136352529055790) (lf 10335977612) (lf 10335977612)) (node (lf 136901614297241) (lf 9150539910550412492830) (lf 136901614297241) (lf 136901614297241)) (node (lf 761931) (lf 93467615510536) (lf 761931) (lf 761931)) (node (lf 17248952513) (lf 6789194542823244169252) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 140748897353770) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 711647909854298128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11953940565910645915652) (lf 8265069181109560524844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 6789167508031340363788) (lf 1908841) (lf 1908841))) (node (node (lf 11610988677) (lf 734170311808974864) (lf 1098979471933276216) (lf 11610988677)) (node (lf 1450033) (lf 9150666003643397701648) (lf 1450033) (lf 1450033)) (node (lf 129755929673868) (lf 8265096208204882935862) (lf 129755929673868) (lf 129755929673868)) (node (lf 1080995317913796814) (lf 7674638249566820237332) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876947) (lf 1116999920575774750) (lf 10268876947) (lf 10268876947)) (node (lf 7852040213) (lf 756691601904173086) (lf 7852040213) (lf 7852040213)) (node (lf 1098997070630109380) (lf 14966784056) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130743) (lf 129754720993336) (lf 16712130743) (lf 16712130743))) (node (node (lf 999903581552427150) (lf 109962102112314) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124558541550665754) (lf 954855485616799784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 828752495416639524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 1153019372953288752) (lf 40134926082057)) (node (lf 59926672416811) (lf 774698304637599760) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 1116992771199516718) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803273) (lf 1071933684510588940) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124972175) (lf 954870333050617872) (lf 140751447654460) (lf 113810124972175)) (node (lf 62125695672337) (lf 7084324427007554584600) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125265038) (lf 1080977167783411770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488242360368) (lf 96768029491236) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159251) (lf 94568939208748) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 9150359766565317345310) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728711) (lf 1099000915631702052) (lf 1728711) (lf 1728711)) (node (lf 141303956283625) (lf 17181425726) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412490009117514285188) (lf 954868685058244672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356146207) (lf 7822284270745919422504) (lf 35738356146207) (lf 35738356146207)) (node (lf 123709958062288) (lf 8560081958509419560968) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359007) (lf 9002866882067200196644) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1153022670817132582) (lf 1597575)) (node (lf 57727649128487) (lf 1117005965339246659) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356260913) (lf 1116987273641312300) (lf 35738356260913) (lf 35738356260913)) (node (lf 8929278100447367282850) (lf 1153049057083326472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454313395251101828) (lf 3342701) (lf 9002947953457562779696) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 8855256889685120040976) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1008919572671741998) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 765690006005432334) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429028706310520840) (lf 927831143637172248) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1080969475564863632) (lf 864774695634288664) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912858284177) (lf 7822347338732888768584) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818463007429755056) (lf 101166478721066) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878684850667668) (lf 13086703662) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825541145) (lf 1116979577060016158) (lf 3825541145) (lf 3825541145)) (node (lf 15101272277) (lf 17181696060) (lf 15101272277) (lf 15101272277)) (node (lf 17181917420) (lf 8707610890496253411364) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 8781451913285289263146) (lf 10000343173)) (node (lf 128104447402121) (lf 684626312090026000) (lf 128104447402121) (lf 128104447402121)) (node (lf 140750441873584) (lf 7379562415175108132908) (lf 140750441873584) (lf 140750441873584)) (node (lf 15369543845) (lf 6272631652368769122316) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3187075) (lf 1071954575231516722) (lf 1155085)) (node (lf 34637904994343) (lf 7822320286348798918672) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 7600923349557583544374) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 9932603412) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248239752) (lf 107212987383838) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3422855189) (lf 8855337958876459368472) (lf 3422855189) (lf 3422855189)) (node (lf 1745107) (lf 1004399483054063624) (lf 1745107) (lf 1745107)) (node (lf 16712114389) (lf 101167015591986) (lf 16712114389) (lf 16712114389))) (node (node (lf 10335977612) (lf 878307492667850806) (lf 10335977612) (lf 10335977612)) (node (lf 136901614182553) (lf 774711497971826728) (lf 136901614182553) (lf 136901614182553)) (node (lf 1007699) (lf 104462731952136) (lf 1007699) (lf 1007699)) (node (lf 141303956119745) (lf 8560081973902582349860) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 8560172049193664806954) (lf 11208302727)) (node (lf 1400875) (lf 8264852992934283558928) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 8855392013067104190508) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129453998121) (lf 8707628891700623392780) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43431850270731) (lf 774708755769425936) (lf 1153049060304551992) (lf 43431850270731)) (node (lf 62125695688749) (lf 8264852997332330070040) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806735) (lf 9150593966940080570422) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436235982) (lf 9002812830075578630164) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14295441557) (lf 878301994170105896) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930775) (lf 7822176178857304195102) (lf 34638441930775) (lf 34638441930775)) (node (lf 729159) (lf 13154017348) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 13153894460) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 116561319460922) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 819747495050919976) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 8707691955289546227748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 8560118009296671146032) (lf 92918464454791)) (node (lf 33538124898317) (lf 7822194185559232315408) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 116553870164014) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 1153049057351761932) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600770206283894702214) (lf 1116982327450206224) (lf 1071986461069115452) (lf 7600770206283894702214)) (node (lf 62126769446929) (lf 8264916047727113371672) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 1117009263874179130) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107185) (lf 104464611000356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 864785690951942188) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 900806791724908574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826967) (lf 950360688256548912) (lf 1826967) (lf 1826967)) (node (lf 9445854497302812360920) (lf 127557308317776) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88859811084653856798556166) (lf 1080969474624847936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 7822320299542938452008) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 801715504489578504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1044926379994873894) (lf 1335443)) (node (lf 26940786647049) (lf 1080980469741125716) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 7600878308063751618604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 81373255860236) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3441009) (lf 1153049059767681072) (lf 2885787659)) (node (lf 97318390243469) (lf 927820693310488592) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 1117009263874179118) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 8781451897892126474254) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 79724190736521) (lf 1008913529116033048) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959873587) (lf 1008889885857628184) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (node (lf 16846315699) (lf 129753781469226) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 113262784528430) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 7822320294045380313118) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 630578718649188360) (lf 15101272265) (lf 15101272265)) (node (lf 210014909153342) (lf 6789167521225479897124) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1153022671085568042) (lf 11074117765)) (node (lf 101716168319113) (lf 7822104113566684741648) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 738667308729532428) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940491) (lf 3383707) (lf 9002866889763781591090) (lf 9731940491)) (node (lf 34637770743847) (lf 7822347307946563190800) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906463885) (lf 9150449851752004452406) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 134150351650836) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 900827138461597726) (lf 10403094675) (lf 10403094675)) (node (lf 4094107669) (lf 9150512885654113337368) (lf 4094107669) (lf 4094107669)) (node (lf 1744981) (lf 14966439950) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 129754318340146) (lf 2023543) (lf 2023543))) (node (node (lf 1288063580369010710) (lf 1008906383028650038) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1116994424628641944) (lf 7379472340983537303592) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1007643) (lf 130851011411976) (lf 1007643) (lf 1007643)) (node (lf 3187075) (lf 6789203550022498926628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 8781713122063677227050) (lf 13355835527)) (node (lf 128654404575394) (lf 6715371526736136437776) (lf 128654404575394) (lf 128654404575394)) (node (lf 8412670170696942895236) (lf 9150666019036560490540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 8707655913298387664908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43433863553039) (lf 878301992559493136) (lf 1098982770468175932) (lf 43433863553039)) (node (lf 35737416622097) (lf 756688303369289752) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322920481182758518798) (lf 1008911876090232890) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946257) (lf 1153022669609173012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080579607) (lf 900827139132686376) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 6715389548831227346974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 2097375) (lf 581655) (lf 581655)) (node (lf 13872496543863466164280) (lf 15972810812) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 131954482479162) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 864783491727310888) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7231889363602151653384) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 855774093315112996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 1153022671488221232) (lf 110512261111943)) (node (lf 26941055082509) (lf 819734300642885648) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 900825483422728238) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579047833768) (lf 91268994875406) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 927828394254614662) (lf 756694357796782104) (lf 140753863868476) (lf 927828394254614662)) (node (lf 97318390276241) (lf 83566776401944) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434513) (lf 7600959383852160712768) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856689) (lf 134151425392676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573011789929414664) (lf 927836092177694764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655849) (lf 819741997492781086) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002143725928598) (lf 1004417077924724784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445854497302006923448) (lf 17181573200) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 819747502366670982) (lf 927851485340483656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4228341791) (lf 8855392010868080934952) (lf 4228341791) (lf 4228341791)) (node (lf 1876163) (lf 8707691939896383438856) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 1153051257985663012) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p34929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35742ee91df0eee15fc322866f08e949e62c78161243a22f445f92778fc6486c0c04475977e35742ee8953039215fc02f847501de138c52e85031efd49d65de895112a62edc0d78a5d06220b7c79a41af834617740b381c901d6039c9038195023e06ba937c147029a49ba91ec1a10bc621bc45f815f07f648f291fd23f0fdd49ce2c781a124e349540df526fa4da2f0a8fcc14723f149b629b8552a4d711442a75259a24617945e185810b1e14dc92c52698196144425784caa4cf058c8fa52659066478c0e05263895a133a930c55324bf051c0c0525d8a6e153a92dc87910ed47565e3841523aa2eda92ccadd02ae154a92bc1410641495689b8180a4a7057c8fa409d88de15fa04dc09b000e0272928c55b0bc9493e0a68546a49b0b842125241863e42ba902c5a9032d477e5dd87850e6e2f0c90291df169a0ffc0d091fd24822f12905c30f24162f1a925c6bf0f41477e39b8bc30e4648142ee81a323bd49261c0835ea48f17742d483b502ce4504922c19b2487028c0299206a483160c91c523f917e21ba91ec7ef037d48ee2ee840902e6072a91cc5e510de48de45f92358fde22f48f5523380ea48c6040914ca3cf16a48f340eb82e203aa917c1ab01ce0722916c4250f4e0bdc5e348578b1214d442b4821906e2082915d123084248a643b922790f220ca912c5a50cde1dfa8f9c5d90b4247ca911c86f244322fc45e521f8d5e1e5a90ec74907da1e7a8efd1df178a47bc90dc147036548664379122a42f055c0d95215830a0cfc0bf52138e9210143cf5203a4062f1a908c58f0bc9483e3cf920d917a22fc4178420a4171e84904c6bf176d481e0aa814f004548162eb91fea4070b845db52018bb217c28ffcbc523fb17648ef51fb88d612a28fcc393030147b62c485350bae47b28fbd1490a8d47d61f281a1037d47b60a691ec86a30c7c1a851f38f6e17c28f8c5a9076a47a242cc8af10b147be29a858323db151c8a4912290af151c0c0885711761f928f5d145037d477e2d091dea3d3059c0cb51e782d6065a8f2c72f0e6a185a8f1c8790fed478618f8f36a3bf1ea42f851dd90ee21e445951db884247663f791d7917e20ba8eac31305c23cd224bcbb7177a07240738a5d012e0c4416f84971a9615fa25cc4b90ba945d62ec9174a3a7166c3bd41e38066078a8e0c5990aa146a622885508c970e842ca81848c93192c324857ea34f076432591a886d707648d3836b0afe192c8e051a783b208041dd874d234d474645991cf90f21faa8e6c6250cf10a762a6873c84c71a34053829d04c5204640887faa39702c42ea51c98d1a097a44bc1dd112d471e07a805b0afd471632086d0a3871d3c2d286750ef947060308202a37f02b413051bd83ba1c6c192483f90da20fa8ddc4bf0ba946e61188204a36f190c30b51b588520c628d9c29504c546c636e91aca35f11bc01151ad8d0a1a6a8d5c5990afd46a60308204a34f192c2bf47798ef215ac3c051a5917e22a23dec7bd00091f063e08004a233075c88c47ed830a1f2e3e587ec911f173c26641f183ae07c243ec5f7111e22dc43e41f18c5607c28d1c6312343075c0f84811917220428cfc635233b075c0f6488183ae22028bbc1d722ed225e0a091848f8f1f1c44b4801916e20028cdc1d7008e18dc0f847bf90021efc447869a910b17dc3e38884a3331c7c3cc41f383ae18d438d81f300160c92403c8031172201a8c6c22d03ae46640f785f90bf646328ccc0070012080c3018260a32f1a34130519583ae00240f9519383ae07ca8c8c43f008e18dc22f518f83ae18ac0f6518d84060044130518b887e008c8c4c4b30999461e009846f02b6169c25448a7912a1f5e43687d6907b229c41e51858e360c9a8c1c2392303075c0f5517f83ae011c31b81eea2fb224c3fec8a70ff945ee34980b304c5220631a871b064e002c0f947c38f8622042fb51798d1e09828bbc3210646002c2fe81f2a2eb165c2f751738fb245c645f87ee81fb158c3f988af10c503ee07d801101f945be026863d03ed45b65e48657189545ae6838393167102be2b38565015602bc2ea51698e821d948b3c42522cb22b44578830a2c71d9c24891619162457e4518848a2bb17642cf852d0bdd1c1e00b80070c66117a075c0eb22811a06383867f8d0217e433f515b8e1a0c628acc2f705be2c2a8abc2e305aa30fa6e6c217041637328aac5d90b421ecc2f851538bb2143425784eaa283068c0e4449d8bb64502249c49d092615fa255c69104c112962558569094945460eb863703e5453e2d38198a29b06940d38022a297169c0cd514990e2451e45d885690a312dc27847c98f9221428a2c5610f3d450e2ed846b095e142c275514188d613ba89fc5d90a3e17b289ec4af09911b5e34782648dab1b5c30186d4a27716540af83a1038644e60c291378fde22fc3f15135875e44ce2d4819aa26306843c281c1225f1e7c35bc7f710f2231a0cec7530c2d064e0ce856d03251ad61ca83d508411a8e35186b50c2d1a9635286b70c2d44b618f835ea25705840a68182a253024425351278b2a0e3c3b0512587d64482891c5830bae179265fc1a303952cbe5978393070232fa597cb2f06fa2c52890c163037d447e283911d8b1e17a2054c58f0bc1029605280a90ba9446e30785fb2233010c0f9511782820c9288ac1d103c5) (ReplayFast.packedGroup 6 0x6fc8ec8424a50b17649424bb786360bdc52e8b4d176e036c35f8e811e66139407d52cba3aa108a964c1af17920f7c963c741258b1e143cf52c3811a452a960d14711554afe0658136a56f020403a8022a5271ebc1878436a48b0e54952523583422ee61af8953879e206c412c8bb1049206645f881892a3068c2ee81670b4632fc8a085f1085606d492281b281cf039c0d78bc9177225445e285d923fe1ec42d18add071e0efc7a94951835e2f242c68bb912a22d340b1840512a606cc0a3923515ba0e3c0c092b70fc548d60d98147035e2f242c69217178647de29a85d722461cac8fb4953977210140cf912117761fdc3c2929292a306bc5e4858d177225444a985dd03464afc0da81b315ba00f40a38161071e06043f187e7117e22bc45e8873246a448c1ef8bc3197e07340a981710146008a8d2c761234a2062919d23303254afe0d185dd035e2f245dc874302ce485c65f8bc307be2eec1c1872b0f0a1d8495ec79f25774884454485f917e217c2b152b9869a060295bc8bf0fde22f489092b58b7e484a959c53702ae4ac62ce8552a55f1c8c3b052ad8bb214ac2cf85ec81cf039c5a68bb9177a35745dd520386623bca5dfc5d70e5647ba073cbbd01ce2b745dc81af17920e242ca816103461d0c1f69277117e22f49014835906e20d2073c5dd177a039c2d18bbf0be1039e5dc81af17922ef41c48743178a1634073859d17864aae891887710f222cc952c72b0ec1039e5e2895312a206bc0738a5d0bba059c65f81a317722f245de83890e864a9445f88bd035e2f242c683df0f3e16c42f2887710f22edc41982df08494a9643791232555039e2ee8167228203ac07392a4a4132314427c8a3109d2efe0b385dd197e168c2f78bb9035e2f240d187430f5a2f1c90488bd117e2efc2c392aba42e2f0a904c3df24112efe5dc81af17920e243a188a90eca194c28f8bbea553032c953c6af0a521332952d2070776065a951c06b030944b63a1838322594a863a1878507f21e7c94ed2230bc94a0e29885f2a46b06bc5e4874324071e7c3c28bbaa3ff1ec42f851df8b2207ae3298764835f47fc0f587ab035d2f06203924a8bc3068c91d44978b1614042f041af977a125c5a6928315ba057c0d7859b1786448c43788bf0fde47d45dd41afa5062b742c78497169a07ac5de83f30f4e2f1c0d7857317822eea6acc0a500452f068ef8785034248d491c88bf0bae21bc5e185e90a9e14042288bbe835f2ef424b8b4d07e64a0c0d781eb0f4e2f1c2ed8bc10d7a1b546ac41af83d61e9c5e3920317721d3c0d791df0efa2b742c78bbb0f0a068491a9239117e175c4378bc30bd214dc2a7850109262efa946c0cb03694a0e24b8b4d03d62ef41f99203177206bc4a8895302d644d48f3814702ae2f0c2eb912323de21dc43c88330f4e2f1c9058a5d06360bdc21283411e51482e01b8075229a481c273c0bd0369125e5de85dd241605cc8a08cbf07be2eec5db8785092e2b74273859b0b4a2f0c5df912310de22fc45e87a10d8e2f040778a5d0622026c16f806b1b61139e2ee920b02e645043a781eb0f4e2edc5de8bc706261afc1708d4b1e6615fc27386d4892f17740b991410e9e068c0d791df12a2254c2d4913523ce1df401b8053092e481a905c1eb0f4e4a345dc41eba53a47cc5e291df035e07ac5dc874f0ef6166c5e1912310de22fc45e87790f361e5421984370dfe1e0c1ef920b062907ae0f58b4d253a47cc9418bc483d74a740d1923b03d54a7e3c38794a53b2ef40d78f53253a0e4c56e529d835e477c2d4877b0e9e0df45dc529b8e9e1dea94ac669252a185a94cc55f02fd4a5e035817ea52b1a843c48792a52721e44639212a523162c28185e2a41348243d15251905e20cc45f88790fde21dc92881bea51f0fcc35f82e1084620bc45f87ef117a06fc2b087a2a51b2f1c0d78bbd176e0c4c170837d1e4d4a2e908815f251321ec0df87f9906e1fe2943cf451ec20d1477a52858a4e17ba940c125033506be0d787ab25014a0e2029202a50306bc1d481eba3be07ac93fc5d30f2907ae5dc8951036606d45dd9257007a0c7c85d90c703d649f61a58fcca4f70d7c40ec8af1039499e0c0925990e648de45787e6a41b1d343a58616a407477c9069213117a231c45f887910de1fdc92c85b32241476e2108785034248dc4174d5d8f0a499c35b921288eb476c0df41af977a06bc5a6847523fe0fcc1bd8d5d15ba057c2c79279084a1e9c9015279905e20cc45f88790fde21dc0df92758b661792906d1df0b7e16c4890923f24b135761f9837b075e2ee46ae920ca4df0cd4916c8bf10320d7a23acbbd035e2d341f98f6f08ea477c7c5895106c63d0c19d83391d823c0402181ea88eb0ee48ef8f8b12a23d8c1a5834d1e023b040aa81ea835f2ef49168475035e1ea45e2522d8bba0dec2b685810b36168465f8bc3178a0f7c2eb85e510ee21e4419920d88420f545dd51d787da483490e51d5a3ae22f20d7c5dd177a06bc56e91d5197e05cc1dc51d58b1e0dec8ef83df17761e141ea8421105e20c445f88af117a1f9c8a2926f030106be5de84750bba0dec4a8895302ce0ebc65f8bb907be06bc52e922d1abb477c4178833117e21e445e8877243a16c492c44758bba11d42f88bc488eb068c5de837b24ea2b745dd878524f22ee40b991d50e9e)) (q (ReplayFast.packedGroup 6 0x8c0b69140a65330f499481eca6f3032c0d8537792ea25e40a3815902a606040ae815f16c61774075935ea6eb06f49b9c5bd09b54dc6235851709514c7e27d931f26014dbe009815aa6cb05842c7818524b202a23f6c58f0fda448a9b0d3350f254ca69b28aef01ce4d8461b806f06f64ca49b6c58f02fa1f9c45788730bd213cc280850309ea30fc5388bbb18714dae25784cca6cb166c61d8aef06f622f23f6c7ed10f549ce0af9272a653051c0a69328a6c716943d3866f0eed493e2c787230e6e30ec29a85d7249d4d862d2837b15de22f461d873724d54d7e9178022917b163c891814d10de21cc45f88af117a1f9c0c088778ac221da0f6c3c103d9498695d876090ef4c6461441ed987a07b42b3856d10ee2bbc0738c37188219641d1858f0e821d949a288a9115a057c45f88af16c622f443985e50b621e7c1ef8cbe90ef16649b18c3a891b19549af41ed95de30f4246936101ce31041d1897526c630ec22b81ed26ca30fc32a85370b1e4da443b887310f222bc45987e724c14da62c7911f0bd229c4279845124d6032c9b3c79109a14d963a0858f2352051c9b285e909e61abc22884c909a212bc0658c3909fa29c29b2c3a310ee21cc43c88af11661f9c3b2817d044e3bca9b1cc410e8230f40738aef07462b729b0d3611881115e29b873b08ad4d8607383a31ea54d7e39587668fd71d0456e448d81ce2bbc6208c3d186e19643f5848d18754d76062815903614d6e0d981b502b2054c9ac47eb986e310457780e70fd6448a9acc0bd00454d5e391877ca6ab0d1c1a78fcea6a720943f84151832e066c0a892b6a45f177491753518716058442b534f8bb2147c2f7534d8bb21af461c85130bdd4c4e0b08c1a91630bd437748498e461de23f5c87710e621e445788b30fce4c4a2a7d2c10ecd123629b806f0b2a0e8c45885610aba06143f487eb114621e442488b3091a1d9c22287230a9d4d2e451855d1092123a989c595074601bc32c9312a69314bc0468195268f15ec25448b18a6e16541d18659268a1d942af88b11166228c43c88490fd612340be8445028e15429a2c595074601bc32c9343830a47443b253418a1a1322930c7650ece15843919260a67f057c0df533d89ea4c3299dc5010ddd4ce68ea8424a66f20bc21153358f121e1c30b53338ba61e62913c8af108d1aa692c817c8d431aa435047f78fee489c20e533180de29ca989d31303091a863508616a59f059c0468194a57b1e1496745f18bb21eb42f851a7a57a1d92803c8bf117a1e7a6becd7d200e469c2bf532f8f0a0fe43a4879ea47348e4996c55b0ab22f0a995c74f075e1dfa994c55318754a0e2ec9282a64f1b0460552638dd6136434b9262a64b16343c283ff24714c8e1c693218e861d9298fc0ef18714c7616d81f51e094c663c293188a8b14d42a2531b8bba168c2f853198f3e0ff46055317a5ce109a98ac425105e20c43f7c8bf115e1fbc45681bf262715843b25311873e1092987c6550cb23122986c463091d4c2e0a393098b36154a983c38505e61092982c065011a29c417a811aa607101c60553018a0213ec61b92dda28630e252ec6bf18151f161f98741073e057c2ca92dd14b90016002886d0f8945e60ed9178a5ff057c0c052b18a6e4ac297ec40522414bee1158dd0a5f30bd479a52f783264bd60ca816b07754bce0728c0aa5e315ec0ca485b90f2216a3efc8370fbd4bbe073809b25d237ca425c8bf10954bb617982f114f54bae073809b1bce4ba6034806d15e1465e3a092e8830f076c8cb417d830e156c0be52ad8f5a4ab296cc40325b14ba635f86ef0f46488444d52e7830248dc41845538a6e154a1b0c55b0ab20d82935c53724d546a629b91a89143228c45047938d5e1e4a972c74d0cc21dda22bc4570a9d154e39b8552a5c70bcc16c8c14a5c320bc21252df8f4e487a96ec8bf105e22a43f184250eca08a40c252db906a109296cc1f506c14b5e462880d9146203296ac6af0f314b4e1f2815f25a310848ec91f4a5930ffc5e143738b2a0dca95cd2c10ec14aae20380db14ba070c45f87f710de21e42f288c70b621e7a5e4c7230f352ef625785d49777032c25786af09992d3695c876095bb16349554a5d8fde22f40df81af8b7e1e7a073cbbb14ba039c2f08b4d177a17648ff87b10b462b740af81af07fe3dba0d7ca5d01ce17845a681a1035e2f241ef81bf0fee1d043c28879118e1e7a1b9c18123a21d821b8c3710afa0dca5e3c15f10ad2ef652e80e70bc22d345dd81a1035e2f245de8add178b057c3a083ff0f0a2f0e89781be977b297407385e1169a2eec0d08bc5035e2f242c683a707fe1e1491c85d717862ede0ab816b0b3a065a52ecbb715ba06bc5e4859525922d340af8bbd07422eec8fa87ef117e1f8c0c092d114ba165c0a68bc2976f4b442d18a5da5a217642f785f125922ef494287ad14ba2edc5e352d1978a06bc5e48bbd0b1a4b245a692d115ba0e840af8bbb07ca47d49399279084a1fbc0a388bf03721f8c43781850bd2044c0658a5ca5a34b245a681af17922ef45dd83e503424b442ce8bc30bae494435a52d183422ef41f281af179216341ca86b5106249e492888af0ac2175c4568bc30ec214dc0ab87230aa54b260d78bc9177a039c2ee8173197e2eec1ef92c9117a22fc41786b4a59f1d041f3920ea59b) (q (ReplayFast.packedGroup 6 0x45349bc402983da00a417d865118823d2c6dc824b011e3ddc61b8653187e1eb42f947d5895e13a2328cf4b00ca07b401482fb188245742f98c370f5a30fc3298f77048e4afa17dc5a10bdd00c63c283f7178500a661e934d00521f545b18c4112ea25e47a58ebb271a1ff461d402980524d3462081ed020208247a58db9049608fc122808f1eee3be47968c370ca200c4329911510220bea014cc3d269a00a43ea8b63271e30ec4ba89791e963aec3fec0eb02b2054c01183bd02e648ba3eacaef0b1e057c9a7818080533d2c0148065020207b410480cb1c5e04dc05d8239048e1f5477c87fd1eed4e3e61e934d1882038c9c6c5d715de163c9c5c5e310e2451c96c51498bc645242a3534da69a30f29c4c16d02891ff630e87fd222948f643788711096451c2a28445239230dc0659269099648f40988c39095a035426d534d95de163c7a5938718764c249a69376a70f2bbc2c785d7029a178c92c88bca70b1a5c3cd45f7800a17da52ed1e3118e29743d1538388fe217a995d32b0eb94bb641692ed265211149b4c7230aa9052661b814918714d960af937e917f22fc6055355a69a06128a8c04722a14d3e5778c410b2a4d3691b9324a69347742f4532b8aba1222994c6530ecd4c9643985e8a62745c443785e8a5db489c4168653091215743b252e38b2a17a296cc72b0a8d4a862bc877c917b07b4577837b075a22f291ec46108c630e407784af09d547be35f84030f45472633a84a4a3671cdc92e47c1888a1f028d8c74f0ef9052623181488f8305342a240e195de038461b815f01c61514222847b24d230e40a4d2f326e9038e0a68aee81c30194577815f020207b4104897712e611dc2d2867526e212a42528c3908c211149ba854501c2038c014814900e21f043e7518b88d612828c3c38b26c900ee01b803b0aa145be0ba805980b215fa0b7c16f004535fe022918a9afb35fc6be41518b3a05428abc007230d44c62d39348a25706849924dcd8e924b6245fc58f247922ee2eb91ee9173163495048b7807e4542457c589225522b61ff913091470d349aa489985ca4bb2448c2e525c5078e31181e2911b18648d8488383b6472243fc1db236521e610a8dcc90db0b7c8ab4837843a45ba0fbc1d303ed096e0ea825a889710ec225444d88761132227c43b089d152629a85488a8f14d42a345438a6a150a414c8371051210e43c88428fbb21e43ee4865917221923e0c8b90f8120ee45c883a8ff722e43fd486b917222423edc8a30fb521864578860905b22bc45645c19176170209dc8bb0275205645d8814901722ec4054823917e208a234c82d08d121a6416889890cf20b44464841905a21023e8c86d0fa11ef645b87bc8bef220c2fb486590fe17da2e0c86b0b81158e432856290c721a42b1486190c6158a421c8670ac51f86430856288d3210c234413b8fc204ea977c74125931e140d092c8a5d718f40fcc1d303f14b3e12f860b04ba0064193526b8b3249aa94ac1a324af059c0e551278e86449a8ffc5a92655479e2d392cea3870ebc8f351c183ba495a8dfc537238146e62ec91fea31b076c8df5185875a470a075c5dd01d545062ee9140a2f707748c244ab83b612aa428c5db10a11b5e0ed86d688bf10fc22f47218a761c820a2c53d028907be0eb81ee840b0764102420783b2081a12ec1db04b917ce2ec85f28bdf17642f7420383b2080a100c1d9040107fe0ec81fe8aab14dc2aa45518a6e1542275c5db09d517d62ec85f484cb076c132425f83b6097a130c1db04c113b62ed84ec89d3176c27444ef8bb613ba278c5db09e10c9e0ee8326864b0774192432183ba0c82191c1dd0645445e0ee9116a26b05ac89a41cf8bba073a0e4c5dd0391072e2ee81ca839b17740e6513f8b3e4d3a131c1db04c5427e0ed917a9fa70a4c8c64f938b3e44fa6f9c0c5017a227e011920702ca06522f6c5a90c9e08ac10e822704521294254917f0af611bc2368fd31f6a3e4c89a91b88bd702340658313026d07b60f68aef01ce17ac2988a7100d24ab404d87ad1b8114c62ec85310f5a17ca2f5d1fd1882176457780e7187e19542f587ed14e20c6c03482f525de37cc84f859f093e17b23f6c5d90a4e17ca2f5d1fd1882039c61f865515de0e8c2f58a71063601a417a87ed013619fc6f747ed8b2a17642cf87e7115a22bc44f85ef09e64d3437747e78e821d922f5caef01ce457461b806f23fa19fc6208c3f0caa36ec94285690bd63ddc27b8c3922a649a4076803b01311e0601d84ca8aa71dec3bc92e50e964a520f6d32903da2bbc2a98aef01ce0e5c57780e714e201a461e87e725d6380c04d85a50cde1dfc3c0874f183605843f6873718754bae61e87a70fcf2bbc0738a7100d2163c61f831b223e0bd428388731af24bac83a8de71aee22bc2d284950fce06140ae81610afe1d3c60d48478bae215a2a9cc3d01ce154c61b8847187e0e5c3d38f52997f177465f484780de163c28086570bd221cc45788470fce123c2af83970309154e07389750b4a154c337852f0f4e1dfc2bc874f0e9a12a42508c1b00f245fc1c582051fba435c10890168aa7039c2a983971ea522f698981808aa730fc61e80e7117a30ec1cb85a50b1e4da42a9887b0f964dda9c0c6bd0f4122f661e80e7072e22f29bfc14d03014df6236857ea6f7177407580bd023e) (ReplayFast.packedGroup 6 0x1e8a2a0d1fd188215040148a7115de44fc2868c37187201ac32984630fce458424745638ac630ea927c0531023025406880370361158e61f80d71022068c5b191fd188244fc2b18c36902330fc06b8541227e30dc0148a7123fa310432988110ada158c5b181cb07be302c436919690232bbc8fe8c41227e30dc329802914e201ac3a085ef0a82143461c84631852123c9d2931889234ae42a340d7987e15040148a7115de30f406b8491188217a4439882d244e48dc4088c3700d64da2408cc3d15de035c61f8491188215042f48873105a48dc2cc93ac892300a45388aef0a821cdc9358c3700d64c9491392372719035e61d80d715de00a453884910b4a30dc0358c3d187e15042eb85e310f61f7c439923701c62042248cc3d005229c45778c3f0a82175c2f18873246e489c4168871228e4f0461b806b26ee3104927938701c612429e2c3ff267d12462a3817f0922058432791b118354f0661f8c3d0a82175c2f1886f244221c48a393c101af2bbc61f854101ae30f29e1c7230a8d4f0657781ed249e46149dfcc1b277b4cbc61453bb82c20e040c153b982c21d2442188c70f394e669cc88c48a8313cc0148a710a0e141461e8541186d4e4626c92090f3937b691b9390902305fc6f68810a6bf03cc8a052998a2a4d7a2a0c59f0bdd1246248848f0a824a629d8c8590ec14e3e0a3839b02f921662c987230aaa1114248938f0915204e2e784ce85f307f43a9864c81b3019425340d7a7623102002c115023a036406b80df05f20014409484995de162491b8859117a21242a34031834200c29dbc15f01ba4dd29dac84f0fe9027602d809ca7674cd42ea53ada35249ac0a3872327594ec62c7814d1b714ebe3958542a75b0e6c0c093ab8ac21d829d4c4450c9e129a9d3c5cf099a1324020845ea74b488442253a38962185a9d0c84b24424c0e26c92b58b761e728afd1712442297695a92fc8ac71d04577802914e201ac2ca86530a0a057c29a930314ba035406e8c3922a611842b1915f091d4b7606a80dd25b9297652e81c2a73f0e6c395814d06e54e762cb85f4a7371a1430c865d10d71a744358888a733213c26e53978e821e72897c0db080e44bc0e15395a4264aec89351d1a63e4744990534d81864d329c9c0ad22f14e463f9884d26e94e3e2af875903094da63299368a71b166c9848737028e49740bf84452717157c24553698922123c222855f0aba05fc3ae814726d14dde2c786530922123c2af855d02fe15043ae53718e821e7a9b3c6c70f451f062eb86af15de163c0148a7109fa30e425784c90bca21c48a387c0a6430e3c990535f88d613aa9aec6c11d5b037c7565357a5ca4cd43ca534f82c20e040c2534d8966132a98fc161071e061232dc65b10ca22228e4c5a5239212a4222857926ae150a971c5bb09b537b606a811b05c6302a5ddca7118160c5c4368dec82df05d40b74029977600a42798aef0be61eb494285a1188213cc2b4913f186e30fc27b8c39095e454c27480d501de1aec5b18c0b02be1d0420387a3118e4a868f181c2a4c716843d985f49efb49ac2289366977700a461e8f7d186e13d461c926309e62eea7bec1ed24c60c347be8c41187a00a42798aef011e19cc252844508a230ec2eb858f0d5e1c4c35d912310de21c43a09221228e1e742a187830e461e6222ac0cb24d206c422a914ca4c730f40148c3f260213ec61c8c0b095e140461b80e901da176c98f8b6312ea25e4934845508a2008c8a68c3b0a7a448c2ea886f0f0648845e04f7d987a00a427981ed1efa30fc338830d0f4e48f63578716a26f44dc0de4f7d8a0213ec61b8c39011e169433a93709d77451c43885e49b73175c9c548a581d6048c05e80c51b7121de26f92090f4105268a388710bc500a6014852702911f263e488a48ffb03140dc414995de30f43fe92e310de488443b8aef0ffa30f42c792e310e648dc0a4839b030105265778c3d0ffa4b8c437922110ee051c014897512f2038c61d814916c603ac0d1935d0362048c05e8db9a28222fe0b6802282932bbc61e80290ffa4b8c437884b22e205223fecc3d188236e45778029223a21cc91b858f0ffa0194092881102fd1ff63fe8aef0b1e25d44bc88bf187605640a9911d10e648dc9bb838118363aec5b18f7d02be05fa7bec97912ea05640a98aef0b1e00a488e8873246e4ddc1c08c1b1d762d8c437884b22e205e40a4c5230a22052275dc0eb02e64d7a45fcaef0b1e00a40f685d7270e178c437887110e621d44259221228e48dc45085470a8a1c8c2228ebb186e144429480cb187230fc23188bf02fe121460586c124c53d262b69140917f05742b0815f16c632fc35e83df0f451ff645f8aef0bae1ff49bc4ebb8b4a19d495084a69b7331040a380e3117f4c2461d481182ba057c8a08b628ffb068c61488bf16c51ce62428f4881c3218446187a4805303840148aef23fa1ce2070caef0052038439cc39b188103863fe8ebb01c230ec0148aef02b20e0460d874f10221ce48c98ef9067a3d62408c59b06f63df492e877d068a18a48c98ef881c32bbc070839b0051038661e80e10ffa175c577858f0bc621bc4399221246e21dc0bf40e1988230f42eb8aef0b1e178c0f680650ffa21c48a3886f109645c491e80e116c51ff601481ed15de25d44bc814702f636e403b80830ca3)))) (q (q (ReplayFast.packedGroup 6 0x35f63958c3a981703b40114973828e30dc61d85d70b0625cc39187350a8e451c43885e309ea30e4357856312ef011422f4973805216a43d392e512ea25e40a78155029630a41db818b075e039c8c08c1b06420c7c6fc8fcd041e0804807486d895e05540659269099a1aac22f45539d76151a224c0cb24d212bc223c45f0c5e13320a5c7a70aa5001608b8115186e30f4357800509e6140c27a8a71187212bc06584cc800b045c35786db022a30dc61e8c3b0bae160c01485e310de21c44399221228e20b49138d7d0a86151c22284490ac630e42318c0b1882111c0c9806510da123c32c80e7010e01ec5388c390b06175c2f1887b0fbe25dc4ba897312f245340d880b7029600126becc3d1876160c2eb85e310de488495c8c0b8052470c9df4b63a29a06ca2b1c50f2279111e014837b0ece1d8432c874301ce0eac60d4117822a30dc61e8c3b187e140408b8c410ac630f461d8115186e30fc08b8c41088e175c24b8873244e20b432985010b0600a40c98065091e157443ec72b0eb921b6014897512f2020434fc0750ca1111e2eb849710e620b42c1837b0e564ca20a4c08b0325045e61e8115186e30fc61d8d7d1afe29c42c18c3f0bae125c4389147028e15142a38447088a21d4450887b0fbe21cc91380290b5214044bb897512e625e4393814916c6059c8a080d5181621b434f80e7076e066c032807b0d7e045c90386ed016e12cc34b84ce8d3f195c036848f0de21bbc232868510fa1a7a0a4c02902aa160c61f85d7092e21d4450887b0fbe21cc913886f244245c4280897512f205240738a5d183644d403d9207229a2bba6bfc147005225d44bc8d7f16c63b3e0b3922f01d6481a6bfcc3b0b06175c24b8871228e1514222886f109614049348c3908c64c9c97984de9afb00a48e18c1b187e30ec2eb849710de48849de4bc580ca0dec0c9476d89be041c37744618cda185a18dc74318350526036865705ea123c08d86ef08c2118c06a86bb187212bc2784115829230f461d802912ea25e418d806501120234048807d0eda045490381458d5e14840619188822b25d44bc914d0362310401485a70186008c0b28145032e0eec1b1929502291db60148091011a1db25ddc16722811db633787a70d5e14841888716822b2d8c53886af0a424b7408a84fd1872450c25784cd0bd7030c07a41158bae160c2f1887110f6451c3ef8115016e17ac268448d8afa066a18dc97912ea00a418d86730eda1abc290848c8edb00a42d381950af61484254454f82ce066a18dcc3b0bae160c0738c3b005225d44bc86af0a420c6c0a3848d0c9e19bc620872b0732153c2a3448d829e12948ab8d7f0186481a18dc5210b4e06542bd84a90cde4bda0a4cc3f0052169c61e8c3b0bae160c0a48a710a0e0c6c62085e30ac621bc4399171105a30a43b68195032e02441bd848d01cd1db6014816b02ce306c5b185ed87ee0684890431b863630f224ac0a3036911568af886e863730fc0a48a710a0e00a42d3897512f211545b185dd0346059c0e485ed00a6022404880e706360bd43b684951776470c0d880c3004614f40a2857f0e960c8a3b6c02912ea25e43b68bbba40e2bbe06181b48edb00a48e18ecf183630a48c0831f1f6a41ac1a783230e5e425a2f6c029029211545b181670346072406a8c3f14e2141c2d3914b032a0edc0a3815501ce460417a85ed0a1630e499385d70b06178c437887110ea212c8a388a109be15143778461275117b661f8a710052452c1db80e705ea0c6c89a85a712ea2eec7da85ed041e42543b68d7c88ab30fc53885070bae160c2f1886f10f645c442587df08a91dd60b4889e8bd711149d74455987e29c4283802925ba17ac45e8c390a1611543ba48bd8d7a137c26e855f0f8316f40de477594e230fc01485a70eea12a433a80e706360bd484c4775977629c461f80290b4e17ac25184a90cea1dd4073831b22fe0bd483a82231f6917ae230846b18721af426f445581224c140734149987e00a42d385d70b06023422a81491882178c43788190ac606548f3815d02d630a45b18c1b07ee44b22b1c583028e36e22a0c313025d052661f84550052175c2c181490a811156014897512f213ec9808c3901da03a490384548a83023429185eb076e19d48e440d7888a1c8c92e40298a82035c01481ed8f5a038e29285f2805330f40148a7101c607b42cc8c370a062bbc0358563188215042f48873246e4e3c0148a7115de30f407181ed0b3230dc28185410ac6310403585e910e648dc913882d0e8221641cd876083db158c62080e315de30f42a080d703da1f040cf81a316c62f1461441ed805229c40f684f30a0613f461b8c390ce611448c547c195de158c62080e3073600a45388c3d0a821f0461b806b0e8217a49b68873028e20b4913923727611f0657785631882038c1cd8c3d0a821d048d485e9028e21bc4399221246e06040ae815f16c6072c61483df2589158e0718aef0a82035c0f687a70ce24c2439b859b0ef21ddc0a38c2906f60eb445e873f18361f8c0b083f9063e48b2071cc3d1876150406b80e309e61f02071c0e30bae15042f1887110e6451c2a3856325731cac62048498b9e1e622b1c54101ae07b43d3867110911506577858f0b2a30f48fe8c4081af30fc06b856322ea2bbc8fe8c41073615028b0c84f118a) (ReplayFast.packedGroup 6 0x210c461872d0e4e0f4c9dd81c508ca119c3d286890142019c2fb482188c6218c3e5882127760d7c035831f0a4e2a9a59fcb45162a2c8c59f8b390a6a506c18f8463284e0d7a23dc47b1c3232ac5894e198a6a44b470c8b18a25b50945908ad9167a058c231912d284f208443154258ca61d944549221265e1e8c35e8b1a88f72c3c5a18ad51666058c23d54238f464aec3b2447b8ca61d944548819244244b43d186bd19d911e629a854908f6060c3f187cb10be22d423c447b88f61214a114ccb8a6a206c40f9147239e15240c1847b10851f8629a8cab198e2e24665872b08c6057c3f088631086451c3e588b30a92060c242876299574a9445492210f3e1e8c3c286bd1955508e42f88a90ec550860b0912d103a230c997541f8b621792a0ec7a32446178aa0dc16302c22b6aa0cc6bd06be4f843d254178b0e16545a046458c8a190c2bf54158bae151a1a8c3d906a1504ea0487970f361e1c31a873ca5834b042a354118b621242a07ccb3171649cc58a540b87b242ea312c6270c4950062158f4308560f7c9ff93f69b130e946c4803d27cb06d40d18412a4fb09c413e90309b2b36549f2927d21754f9619a83391fd5365680093e521fd35be6b78d949b130ec40ad8019034a0e941d9842b0852004ca0085cf0f0e104c09e81c91b121e3c8e0940aa81b1caca02540b88560f7c9fb8f43066a3e2a9e8c749249f4f442f14d89836a1e6c39e80cb0bf218d4313863301f2081c12784c90a16493a6b7cd6f066a3622a04c631281150061d8815b074a47041d99400a8130a948c9540188561e5c0d287950c5a1cf40098605040e50040da54078e821d844549221280a4cbc58754058bae1242a01cb41199e0584896540184c610a421583df27ee3c9479a8f431e2609ac1e382b118120a949ffc3311e014ff60b081809b2b3d846ca8f40a7f74fdc7b683351e754fe60ad803d03694fde7aa842b1ec54fd617e84aaa7e71d849f8d1dd0bc54fbe2ca882d246e1d942b08180a7db1c6c88b53eb8a3a04da6cac3311dfd36261a58ef09adf35bc79c4d878a3217ca6b7c3391de9359e6b38d951ad20ce46c34d679ade36241a58d669adf0cd41988d6ea7d33d0c19a8f62a7cf16cc2d88bc2a7cb0cc486353e3839606d40b6803d02b54f8641088c8a7bf05841b9481790b6205a9eec3f922593dd62428f74a7b733dc9ed8b44a4f74cbc3a483f924f538663958e18a7b7334c99783f902c20c7c3a4927ba4f6230a9ecc7431c3349849974da59c3236940868e80a7af11ac28a84a8a7ab141c2f353d387d6058c93c84208f8f02441d5816b2295116622c8159237d1a763e3869ca74f4ab429286af274e487a2b1c6af0ac54bce1d4874f25e54f46803886ea79f44ac576523fa47e4b729e6c3a3279701a40be53c98d5e1322998c0e700d24cc29e3d23710e6448a9e2c5a50cde12829e0c00901294a6e1d4929aa70b1c8c9c253bf8d7e1e8a312c6250f354ef6171811aa763039c8c28c2aa75f101c60853ad880e2ba29d4d3b509bd4e961cd8adca71f1e141fe879ea42b306c0d083ff0f0a1fc43f98825246e05fc90a8185270f0cb41e75377829a4db61c08180a6d3029c130532b88aa448a993c381264b0c7c0c0835f10321f8a23cc4790ec54c6692d9122a60b01b408d5303888a132a980cc3d18314bce3da9224a30f101c8c352dd8bae178a962d23f22454ae635b87a2a4972d848f3c78523cd48e617180db023548b6035865323a1479e5ae91e187fa492a8e4c401230f036c0e1516387f6070283ac741273d310640f881d23c630fe4618a5c987b06841ff8785247130ee3188c39807e464a61bc7410ec130a635b8c1a8f8303743e084dc983706849e24a7183de001c101497980d2461a18dc8410ffd00a63388778800b00a418d8157000906ae0d580f1039125d606a81c8800b00a4002831b0b4645d42a8869f898606e2018c163006115d6960875c863730ec29a8029000a168c89f85ef186e13cc292850d0b0a30fc61c846323fa310432987410d7a052c42688c32605052e416922710c21d94247815d06f641d201dc843116500164bc8975005200142ba803b029631042ce815724da30a4399831b176e306c191838323c10c6e00280290b3a055c9368723185230f44bc89750aea00ec0a58c410b1a0eac18d8c1b11524884997403b805200142ce8c3d12ea25e40738157261215449368c4125ee1114391858d0732019401d91c9186e1a7c32c8a710a06458a8e4c005005216740ab930925ee00ec4ba897900fa453490b513d9166426692d85e48d3f055c34f414b8e6e052a84bc82d0ec142561c187608aeb00a400281570ae941d6032819a863700a41bd83ab06361d82835c16b03353aee23584e88aeb00a40028c3f0b3a30f4984855124da310422287230b1a3aec61b85010ca615d4992500f80f63ed60b481949d770014014859d23511cd693685510e4611149954575905a489c9954571811a064a25cc1550b52052c1db81150e6a15f42b885750e9a066c8f2933500f6481c8a684b89bf31abc29487169aff16a41db81151afb15f40cb49738ba213320a5c5a9076e052a436c63308bd045e06e81c0822b16a433883b70efd001608b8115186e30f461d85d70b0600a4002814712e631046be8547228e21c42f184f30a0613d4538886d1871)) (q (ReplayFast.packedGroup 6 0x9c4710542b84b2413aa14c28d1f41509e01f9180a84b019c1df5421814e45e2a0dc2591e494fc69f88764a833021c03d80229f1f08747c7541784764602a09c38307362bf2a08c6312231431685690c70eb24312a07c631233950362cb9200a81316342f2540789ba500e2d785e28107020c09b53d78ce64f5aa00c0f301e2008a9fdc71709ca1c429f3c043008e1542369c6070c1a1b4a9eec1630e86163420293e708ab11542f2523d8a4248f29a4c58d0a024d240f551a98b3249ac8d48723028e4f729f1c7f5109e1fcc06e846310c216d426d53e18b2a0602916c59524594f7e2dd84d8a7bb1d0c9ef53db8ec24aec3ce53c7896e008a9ddc59923514e2615982bd1e413c4615c8f10a6f700f40208550a6b705643fe5359834606d297ed14d26b54b160d381a5010601dc01152bf807e5022938c0a301f141d60478f9b8a464afa696c0ef026604d4062937a90cf023c09a47ff90ce1ffa669c785249d332e09a84c3025d32b62b6857b094d2e2e047852309492e1626485cf0f25211e9629120902f11cc07684ea80cf019c423881706f61faa5b8c60b0e792d1606481b887a71d04a02406780ce0ecc1d28b4507a52d365a68b8b066e0ccc77a4b4d9d663ce41a48ef0968b10ac0d981b9034a2c8c190940087a70e9442383b11996205c03383b307a52cfe3d7921e961f4cbc9f093dc87a733342fb83d3115222cc8b8922124b617942d98b3f161e32b460d8b84967f4cbc97e8b9087a717dc1bd874107a61d82591c03f28250f4e0d983d3034a0cec1a683211e712c562f28873105a48dc5a6484780ce0ecc1d883a5108e2d14669816106f6333467b8baf063e17b41fb87f3103a2c522a9c5d70aa52b6e0629358908f205c03383b307620e944238ada962b1d241af4adb87660ec41d28b151646019c6668adb07ee0c7c0dc81b30ba606941908eb31e763ce4215834907b21e5c77882a515f5211e1bd814d108e333459f484786f606cc7cd814d1d6e05840a68847066a3aca40bcccb00ce0ecc1d883a506f6205c66b8b491a5a05342c48ccd17662dc467d4eb98a5e04da667c1a927112c46134906890af0fdc0b18a130342207c8f181c4902f332c03383b1074a205c5888ccd15ae386458f48179996019c1d2881710ae33345d54b8782da32fa42bd2710856215c83a43d39d7233341e9485782ba058465f8b86902f0ec466585f707660e941bd81bb02be205c395814d10ae06042d987e322e20f4c99f4817999e386467943518a8e205c1a853a98d721e5a9cac65d0fa301c43e8888aa6df1ac43cb4e19942638642f6526fa4de1f8a45fc171117d254e18f83f712a6284a93dc5870b222cca938c14d1d8100ee01d8764a4ab194c7c25213905a1d92896c59500d64c7a829c0cb03713e6e0d283209c33478c40f4d89a7520712694c1a5036533c603583d91b6933360d181b29997019c3d881b3037217cc659c5d3098a1e5a5c5ceb706623aba23cc72b08f12dc60d083f702c64954890476384b2414a393c25d142d0f4e1e98b8b167e335a1e9c7270bee0f4a393c74307f210143938add17210f4e3a0876307a5285e50b8cb316e2409c1448e4a996709a413f827d1ca12dc613882731cb5285e50b8fb11c7209dc7cd4a17942e38dc1418fa0942f09b41358e3e902b189433b86050e791f86003936e88f7010c232c6352325019e1d88821074a051c1d9837b1b12285c23287b1237217cc21a85690b02167c16782fd06120c2c40a8007007a03d40da85d30f2a1c8c8a980670143028423d840707fa2dfa23dcb7107fe3182050c40307f210145b940678142019c27987e10142019c9ef847a8fc311ec3f08c6919a2330c63ac653232d019e63a8066814315843a08c750141205641085f3142e051c0ad8013034a03d40da9153098a1e5c3cd87830e46205463a80670ac202863a480a1162931d65c58cb307fa31ba5c5c40318fa0fdc5be48158e821d844558815115248843cf8b8b18ea4cbc1fe8c6c98eb32c49098b9497171e7435f86bd18ce31d41a88c0e942f068c9f14821801200640ad44658762051c1d983a506f6119450b8b3f10424f6a59fccb317160ffca0748218b06506c4108cab1645285e66b8cfb10430c7ca0d927a88cb0ec46c483a506f620841d291c1028e0ec41bd858d167e285c1e98465280d2f1e2eb8bc688cb16343a08ba908c90f4e3a083d2942f16343a18761280a22a450b9171244229745c84caba78e060259fc7230b1a0dec3958741167e0f4c2328b0f17530ffc9394b3f942e2e4420293fa942f4cbc1fc88c32842207456a8a1382c64f72410c1471426285c0a387270e82505c3c28821118620741fc872b2805285e3958cce94271c9c3a094170ec222a4910878510431e7c997876387fe1192393c741282e32bc58f8cf317261caca0893948bef1634a0b44798a6a11e442a885d228e217c3e588ab030611fc3b144678d620aa2232cb87281a2e121e9ccaf281a32b209dc15f24e1038618f83d91e7102866668cc9196633643c286bd0f42230c91b818300d6149c54c4067967e019c6668cc9196633645c58cd308c61e1435e815f0a6a0382033d41b0276019c6948cf7014234ba09dcceb1a4a3474050c31f0f0a5062033c53510422ea46788a171426068418f878506be206c40f881d1996209409d91cf23c6) (q (ReplayFast.packedGroup 6 0x56c8d98611064e06d40cf93592526110c2ff94bb24d2132c35c84f30a46464c9f28d670f2210dc219942f06120f7c854933f0b1e4c4a9f2c6070c1a1b3c4a594b7128142de2c785891439262e21f916d0c1a184430a86070bfe262c39e85a90f56414c21b8433216e4f94094819b02ce104a4c5c98b20a552e618794b38f6a10daa1cd0cb065e43e24c5c5ff001e262c13391931acf184401083271add262e3088021064e003c30686070bfe531ca59919312d21ebc3d586d113161afc30886071ace50e47e454b3a98e183400e8265028e10fc8b6800f0bfe530c18180c9054e46841d8808b086204dc09783df09e61c0406a87b10f5652e4a5989d71b72278aa5cc3df0f621eac9ac81b5296652e4a6285611159531e306801d04ca003c2ff94c70606032421b82a707624682a63c61100420c9c00785ff23263652a5cc3df0c220084193819f29665314a5c8fd9144553164a18db9129d530e306801d0606032413282aaa983034c2675341887e110c9a054bf8b2e4972a5ec43f0882181c2ff859f0a5a1284251808f0cf126064c086bd1315522e291948aa97710fc22180cb099d52e621f800f0c1a181c2ff8db9144249a435c86cf141a464ca5bc6bd1f9136e62c68db8a96b1d0466954b3887e110c5158a1d13b61d042c3872b0f0a1e7c461882d0eba375ca58c523099552be36884f0a92708ec0f75439831e524aa17c5ff001e464c3038677002e008400e934312462434481943907b250bc7fd54ada9361e52a55c1b52953174c3cb5439924e194c48a4f958d7a1b1c4d54def85ae465a6ebd439144d370e2eb924e90f3370c6f788791f2a087c6eb54a7887e11042d384a6a94b32b48a554a3834252861ff91eaa93f15840df549d860610daa4dc5d30365526629493c8a92f0c2c21b549583be50a41458fa6a92714e422083a703121d542bf50a993b6258c0078021003a005c4c4934307b207848548fa0a87f50fc1544b1196223f02894c5a7087e11043399128822f0ffc08b54918a1e4f22a47c4f3279310fc22193c8a2db16748b6548d888614e40d185d4a91710fc2209489811a169c2515009887e110c35784ce9bdf370c6f78fb7041e40229e2c43f08824f126cbc23d1b2d521e2cd8550a16f16a41da874f216e05ac8ff9135112e0ddc11b9476a47f16a429c84410e9e05ac2bf50cd876a481285bc3a90ef53f6691f81be9f933f2485b8fd90662433285bc32b06523f9a854c259134d3f267e490a9067a42daa42d19305fa468243fc0a710fd520e1d093e0a9031d049d244b781d212dc275518b8a2a462a1e6c54d08bd0f2e1e685bf079511863338460a8fb51f460780db14e951f6072947ca8ff488c997547d81ba29aaa2ad31303854a2e2c694549ad316c42df928a9a9310141ff8c189a7b001c00480fe9a771b1c6294a718c8e08b43158a709a73097412f80091a9120de6b48d3b1a720a2c69e41d383a620daa34c42523aa1e8aa1bd27908494d0e0ed82610c1a008a895c03f286d35262fd81ee9a8b35246a24d4d814e09726a4cd4d04d235226cbc62b007e07ba100c6470401364e0d0933e9adb18ac121803903dd359611b8d649ad335a414682891b2535a66b4828f1ad9106e20d8d969ae71e54a3487989a7f037469f4d658c8e015c1024d618bae44aa69bc15f268534d606481b483ff01740ff4d339a6635cc69b820f1ac934ce69a820b042a34ca69acd35043e358264cc5db0bba2a2c5bd80dd193151ee01b8096a8f3015c101536f80ae191c1014d858b8a4dba018c74900612dfe1f983ed07ce2dfa20dcd8f08363612a3bc203002e185aa3ac5d7187951ce2088374a8d70134a3541f9809a07e2a38c10101f551be31c865c809f013c165946aa8db015c011546b8c7e07daa34c6b10f75519e37c86d4a8c7179c2f485af28c5519643792dca8c7155c26d52dd8b064b72a30c05d01fd517e2d19200a8bb16a43bf545b867e0d0c7f4435d87fa101c5b0435b86ba15841ad511580564452a2cc68d052e4632768d4591da20d247df545986660cc476254578b464a12a2ac0dd09fa4c4c0e054538d8e1e82a28c46309ea136a8d9c59b2365513e366847109d15136257850f0d56116c264413f8b1613d42f140ab827e02ac011544b8b1617a29d0c58b08c613d436385e9274221ba8f0c78523c14a262ab855f2512178aa24c1730812073aa23c0d3036d511646288c7109e496c26c85570bc5510e0ab9378a883396c7d8828d211150fe12f8265014e0aba336c66d0ef94f6e32a865317f14c3e3a093daa2db055c2a84f8f84ca0a9a6e9c30f086918be31786330f35370e6e98221042e08a46e14dd39f1e089c1088dd29f3b3e748b6908c9f1f3e3c6e3516d9f7a0a247304f9d9f3a3fac13f8e709f3b09f41418e469cc736ec786820f1df53936073930f22da317a71dce3b1cc640cc1448e4c9cc709c41398e629c773e747e082771c7550f6a1e8fab1cb20a24827543da87a09dc1388e46a87b50bc7f55429a87a50a472882751c7d50a613d9428a87b39b47f2827320913e9ea1e827705123e9aa1ece5704e23912a1dcfc3078a3e7282ed05d04e23feaa1cca2b0ca6281a7d9d0291f6609c484054378c6207baa1aca27140e13dc50751498b064522a19c7df10f548fe2c1923ea86314342fa542f9ce209cc827542d9c4a) (ReplayFast.packedGroup 6 0x574e5f0865519d133ce395950319e557463a090070ab6459a9bec75326f9573e17b8ca0987f1d04952882d187d57360b583ab03314bd60ab92f4ab8b169c0ab845929aa45b421f95c4ab7f2064adf55cb817a03faa68d1d529a1453e0b580910756453aae4c2e514cd44c697a86732261571e1d58148ab8b4534a2155c3881e3dba582c0db16094b5e96b82ccab8320b495255bf91524a92582c0dd1609425e1ca9096ab7b12b42e055bb8e8206841ff87852ae24dc446088c3104a20b43ae8341065e0f3aadcc0e5146956de1ca9502ab6b20d435a45f58b3e144c2fa50978e82528c96488c30ab6425aad9c6550ebd459e8b38760ab630b7c08c55af905a4eaaad6c741115956ae327931eab53194c98f51af888246ba213c2ed07b6109a23fc47f10c14ef63ec811a9bdf101c6f747db880e2a0a3b3c8a923bd122606d87db2779035e41692270ece035c2445569906210929a5c3a10b2a1d041f995689a6f45cc08c47e99a6e4d2c3f455a78d82320aad2c2691fd5568e3a183890ec15686ad08ca105e62f42ad0c2d905c2300a076c0ed0045567e2e881b6ab3b0e54a7e559b87e61d0445488b522e2488441a87a326e2109415e9504a9db45c491094eca24f1d0c2ca882f10622064416923706be449c19d818081db05bc0fd807701da11cc0315599834e1752acbc08f09515656aca83ef07ca31e2acaccdf07f63212ac9c16f2ac556461ca839b16553b467688fcf214e0cdc76d558f8c0e18443aa94e8ab1b17fc3038676ab17191433b5589834e17340b594e129d245bc90354af8c0e11043068443295d561e2098432ab0b51e40cd55838b0e1242ac0c0a32afd42fe19b90beaaff014c07a557d86f20dc43a883269d73023475c557b80ce0c24ab9557980ce0bf421b557780de385aabac09b1b8155ce3d88436aae31d043c283ff234d32be4168c3f195d55be2fd86030cf155b602191a0aad73104202835eaad31d844549171244206bc99f556782820c9aaa9c6532aa544be0af912eaacb06b42ea40b381660992ab1c46f2355558603b81fb0499557e0eb81db054d3f6e1988fdaaabb166492e555ba4424dc2aacd53d0f29555e19990acaaab10b47a9555385c6465aaa8c65517ed553e95d91dea68b1d040af9344aa9b0c1421b554b871e0dcaaa4c15f06e5551e06e84daaa8b014c0495541aa823d3aaa1c5870b2a2d0a86ad0d51fae089c6ff55419d7a05ec6de553fa19e0d247ed436f86462d321b6c36f06da15fa2b3c5670ba954f68bd8b4caa77161c2c88d1ea7c31d4430b5259a4b24f82a9cc6312325302e0748c0aaa6f230c032923703054f0e8a393c2aa6b18d48d04dd38f5e374aa99c3ff080e31e261fc7f3187d54c6827903104fa3eaaa97c47309e154b63a094feaa570f647b1552999ce19645f255278bb611ac8d5552584b240c2a91c413086154861fe924eaa3f0ffc963551d880e2a02a5ac58d07be52d2a8dc161161d05c60d18171197d5466077914082e307340518170aa2f1f1c97a50958e86425202bc03508620de4094823300ae025aa8ac39b25fd37ce04685a7037253546f951a587064692a89c0db038154461ec950f84b20f42a86cd690f3d542e1cd8383162554261ff8cd2aa0f496490855058b7e0702a81c3d52579540617082ed15d12b9658c8ae507ae0bfc57854ff82be4b22a7ec2e10e821afc1f89468a9f70fcc803855b22d153e644c82eb01cd53de17982ed01cd53d61ea92d2a9e3057c3a083f329e253be8b8922129dd53c61d0882f29e21082a79c15302b2008aa78c3a10b2a22a43f18761069a520a803c74107e61094966882f0b7e401aa77c3f329db4dc42df933ea7f30f9c99c94a2a17b45c491081c10b7e4dc269bc5951a6d0f169fc81b28183069c06081b487870f0c82890bd078e436a1e1c3c520920f0c81a43c587920f1485a54eb84c217ec8c954e9888214e42bf40a5814a06d23bac56d0ee9539e2b28573032d35f62b58d7ca9cb05a403152f58b4e023497a8570a9c7174c0d854e183ba07641bb54df864e0ddaa6ec5d303694bc62b492f0a9b711bc03150c380a600d404b505ba0b6430c1e390eea54b161c95254d9918220941e7475f8ebe15643b354d7a442528a8d2c743234a284a499c16b01160eac0cd4931926224cc01154d582d201f40ca4b718bf62dc2a69d27f1a6953461eb82ed083d533e2cf85130bdd53362b485eea9970f9c1f68a8e90cf14bc43354c985d60f5c20f485fa442217c2db9370a98f146c2f785690ada13ac2e881c882e305c409e8022a8ef34d43589332a8b70764a3b43d38b1a0f4a4a9c1a112a54e9e3d693a683d7162c0f551d18b2a4742994c58b265147be3a491eea293175c8a45321868e516a8e4c16323914c7e2ca932088d3165498f443d887a11a2457c381115d0f3631983cca82f00e4a0b527b8b2a49ea0f1c0ad04b907460e881e2a98b05342c785d70a8e21548b8933ea987165c2a854b78b4646e222bc59908ad528e3c283e726e14f1e35e93df0f41209e1e78827104a478c46094a289df13bc2768473278d1bc624b850110ea228437851ab8a6e46aa26cc4f508c613629dec06b277950bea17899b07ea26daa17c3e307c2264a9f2c3f726270fec4c94d67819606e44c5800f0042056c6b390a98f6250326b3c43f019606e4007898b0042))))) (q (q (q (ReplayFast.packedGroup 6 0x1d042078db7195e121c2948f66995f55c4657876499971fac8b3808b061a0dac2c881bb24c20fcc2078db71e5612142438f65289621bc85e80d5199549868b387eb15cb0eac57251a582764bfc2d99506a2cf14c48b394f12a062c7a8b3c36b0b220fccafb87412bde1084a8183db15fe2bb4acd92af28ed259e25994f292cb16441f98f2a90d321a440247ef8ca64cea3f5c39524c21fac8b3836b0b2211dc3f7945718062f949ed81a107ca1ad23f7c965289621cc43d882d106a259c99487ef0e460f94959872b17c5259eaf18be68fdf21ec41a84250b22194ca7b91a50fdd2596280896512ce2f9c7da95e917fd49863f5836b072a0fcc298859108ee498498a9311289621bc4399221105a1d049b887610f061c8c96a5315aa0654a2988c4f30a620fcc930864f0b221d04af78425059e1abc38986bb0f46230c41687610e461e642e792a8a4c31644795957117c91fbe43787ef10e51fae1b584770eae1fac33f916706d619643ab8f8528ae1eea909d2a90ba24a323f5c39f06d619648b3859107e61faca7d8531073e0b3c17293112ae230c23f5c39f0cb216443f5931524c2109289ed09910651fae2c88659073e0b3c17287ea8d6b0f5435a8475242620c2795c741234e1d942d8913c8fd73cac98895710fd54c460648b4528ee1ac415781552a691fae3f58c2ea34f1d048d352f5819a1ae4b0152cd80864602947c0cb1a6a2d1435c85d102aa1e641e684cea34b067c69a464b82be0dac2c894ef08fe067c93b447f8742057c2c8874129de0fcc5e188a90fc64cfc2db87650c9611fc3f95167872a1d5c1e08ae583760fcc2088f4688931444224436b86d6515c57251318f763d4a892c8a90b62556a785c16307d6070a6aad2292245354e1f9842099e71d0cadf8a129637161c39591a48af3032c69a86b912e50dae5728b1b06d60e54aca9503072a02344ec95c51f3633cc16795d086d72b9458d83952a060e543ab81bb06d61eec2bc8867881e0fcc7b74579a51e0dae3ab85a7011a06ec297836b081e0fcc7a38d551aa60eec43393d7260615e48b3436b8eae44c40a391250b1a169c04681bb02d61f1c961841107e635546a98db706d63c2c8fb8be318ee1d04acd821d0ec94a3e892858d0eae545c3e3814723ee16345f18cf518ee0b7432a924d07de4c54930c8330b664262892c75725ea57143e3912513612c6e1ca8ae52a062c6a795c15716834de42e892a89637339c4e889cf0e822b747da8ce495cb2c6c8ae8b41160606ec3f687ad166e104458c94a3119220d417081a107de4a3c795931115c92d0658d83f3168144ee39590758e824984a514b41874216540658527259a0b3c099813701aa019489d4b3b848e12a258dcb1b2c4241d458f81a116125654ac883d51682568420f882f106245c441693ab038a035407291431675568616782d91f36023c573507596365654b1083a10b2a06ec29180cb259a0b3c83a8f9b02664aa40a280792c354b360af92cd084a067c4189379246e579a83ac2cf20ea568210ac21528d52d06391872b24d62d02af7c58d105e20ccae5d22124b6582258ec5b126e12c6eb1095f70eae06ec58d81a107ca1044af78f6f03821eec06a886707820e547a34b1b8eae06ec57f839507de2c742978b1b082214dc2cc8d551e8e0f040478867061a15e49eb813722cf0274ae54b1d95fe0fbc2c69625164220cc93c82e124b615848b391230e4649ac58e55efa2e220bcaf153d390f620d4af15125872a16341f593d32bde0cd48924b1b95fe2c743a0912310de488485e87a301aa039435d849d1635219e1868866ac4b2bfc9268b20ac47010ca9a524d87de4932b10d62129e22cd2b10d5f7072a540c58c561f80ba08123e4c46301ca1b043e4561d81aa454a6c4c4f708c603946c4424b8496565e1238136807716541c78743007515e62bc856b0ce6565ab0dc4af01fd58662038c7eac2f194c32c8bf2ac2b585428084f519dd585667184fb19d1349eb0a850109ea349ab0acd2109f6345a919d23326f1584e461882d0eb94c0e045961290b7496c42d85e30a8613cc981475f87321d7ab09c30d026d1e062e88781229958462e881b49b130fec3608d88ac1f17448a6845d099558360af91390379582e2948136ac13507c9b84447888e132ab03c52722e934de69b81c0ac0b0b7c08d411d8a060472962c5292589580e2578511099958060a393eea9f320d42114899913253e4a7b8a68abff068408b55fd85d6108a962c0cb061a4de49628136abf7037407d8e8cabf3017407a5159a2b228d41708a42abef16341f9874102be53bc6b4927590de49d45e1475f8cb21d7aa21c45122d93ed6a21859d02ae45b40d381a508ba008c95b8fb4abeb11442cc91af00f2128aac9c45127764d34ac94b8b88a22e2aa66c50d299a1f52af9c2e1084557c628685eeab271164ac994f2a24b1d0c0b1835f103e496c8f19124abdf568c45488b322e2496c892d275224957b606981b4abd71acc06984cca7e716349f955e98e56425a3e4c6ef0f92137a9d5c55b2755579e0a392fea427158490955e585ee29faad7c55b2b5d035e3298591105a035c2ae91deabc70f9435a55e1873e0bc421255df828e4b62aeec5912bb7194cadd55b3873256caaecc3350ec155463299550ab83570446155d787322faaaeac7ad28bd) (ReplayFast.packedGroup 6 0x1f2400284490a811f2627985010262035465c4707811e055c82940af815e023cae3814702a2027423b89330b3a0dac22d8155000a11240ce85418a82194c2b5cdb91a2115060ce8db91a2234243f58c82833b14045ef40af811e15ac1b5808f013a05440ce84f30e0e144423b80cb08b602bc00380090a8206ec07f47938e564b748ee875e8e0f2fcc5f7872b25ba36e44398147105a064c1bd9328815f023c04e847708b6032c0a880af0a81116e69a85d3251d0b763ab86010c2627bc39e872b03c23fe2057c19d0a2213cc1b5809d02a2585c23b87570cfe049c05781471b7234446418d0905ba1f221e6cdb913e102be065808f0eae06ec97b8b4529c602bc8c0946110f106760a880cb168204da0a8c08f199614a49e486af013a11dc047836b0eae06ec0ce83bb0326051c065813702621344266919b008a0f342e784af09661e4c07f8709002a05a402e815108b62fbc5f684f51b71067629493c90d5e027423b808f0376032c09884d1099a17242e185cf095e12cc25880ff002a017c0ce87070f31116e32c8e62833b05ac2ce845b0afe1d440ce47eb89ee1faa378cd0b09ee32122bcc6530de115d693088c08ae315d42a3409d811e515c1b58b291716027465d8d0f09230e0c6798cde813b16345c584910a46023c046809d16520dac3ab8f9b019615e41678131000a03542b881471676175c65c8db90e5613ec2a39147115642546538c63196e0fec12c880e997332f442b8ce0967732e442b8cdc8ae3169c046857125ee4bc459d4b8b811e124404e808d0f8e148c7cd8b418af20c4a595c9ef12b6259c4fb449196520dac6808491196a0e0c6798cda89230dac04e8d051652340404794571a0612440a381551b72112442dc4fb19fd1246065872b28ae340c2eb858d2b8e4de45f585d12b66216c459409d811e1d5c0dd8b2b0922169c046852919964aa40a280cb077617242e184af0262092c04e80fe96572ca404781bb02d6124404685a7032a14a49e486af2552051406585c90b8612bc25884d10262114c07f801522ae027433193e08923023c665836b011e515c6818b291a02175c2c687412bae1cac248814716812ca60479443011e0dac4f589e71f692c9e2b981691ab12c7e16e9196962f1b1c6434b018d6e07124b3c58d0bae1cac96095b28ad71d5c2ce815725ed1236aca92c719bd11e63c291a6849715ac24642478caa4c8a074c445028e1512047cb1f06d6259c0478b1701d245749428b250b02576a074c36b011e2c5c1ff878526e2231c92d86db0eae06ec59587bb0b1a091c59485d725ba125c27984fb164a15e45938005228603a42088b0104ba1d8a123c36b162e56ec327865317162c92047c36b02be1654047915d0a4e45d41238653073611e2123ccdb1a021d041ff87850495023e1b5808f048e565466f8d0f0f0a1d04125d371118620b41cd92a4848f057c1b594811ef9023e3ab86db0f7616541b5808f19be56ec32786531716340a047c0cb1abe0e6c1258523011e091c7cd424b873616540af80cb06d6092c7a594e30ca636dc0a393ef10e5259e58f836b0196259c5968b170a620c3429492a907fe1e145958137026612b42579371011e035459388c5164a213ca28496786d6057c2ca89670a624574293928519c234148ba85690e8206841ff87851a224dc429a88c3118e21848f18463038a587468649678b2a057c065836b1eca259c4f98d132b2a337c1cd92c5061a14a43c28147026e54dc9b849678b2a057c1b58f65073652047be896725de33824b3c0cb061a14a495481370266170c2e7806500ee0354b0689670342272a7bed2ef19b93d2e9778cda901f175c23584af0faa216c35d880f0599091e2288f7d094a091c7a94c85990a1fae16b87c884970e6c2ca815f01960daca40824b09e614442f4886f10e621d48b8923711424bfc0c2814700ca4de40cf81bf037a035409782cf2c32194c97686ef2b4e3422125d4810736032c1b587eb1a02194c2808f7704963d2a3f5c39b06d61fac00292af07b23d6428084fb13d6279c67f8967260712bc40b52af8196272c66d89cd0ca614044b38f771e9601dcacb5261904a0f427b2d49913f1259e29b80cb2c1e4de44b385d497bf13d46864b1f9eca0dac957915d0a4e4a148ba8581163e2f7caed8bea963f19549308b1f02be11e6ab88cdb19ba1d040a68478a55f0dac58f875707821b6c8985261ab762c5a8b3c36b1a262fc429486af01964aa42bc84d1213e00148cd81e11c7a3f5c13d8f9e9ecb0dac7b2853122ba2cb45f993451a093d963ab83c106d62c7c7a992130f752c7e1cd839915c52b968ae8f6490cf09d478c47eb963e148c2bc45519e02082c789445d8b3a403c2a8845d00450dae1ca88670fd60dac57287570376515c3dd95951ea63dbc1d5840e90cf1fac1b58ae50eae06ec2ef87bb1ea60eac4334f658196149c94685d1088d2c7e0658d35168a1ae42e8879912cb133c35ac0450799018e0fd80628c971eec7b1436b872a2b941b585910c960fcc8b3865312ca2c7c0d086b4963f2c7ca7d85270af23d924b2c65312c9459ea818b20a17b0f5c17684229ecf540458582d315f13d9659082ed15d936de28085e895cb0e545724ccb8a52032c9814caf9152572c45947398e723d32572c7eb22ce022c298836b0b2206ec665959515ca)) (q (ReplayFast.packedGroup 6 0x5c226ec4df09ba157495a52c381de531a2dcc3a7258503f607e879f1186231c43091e30b72071207ec5bf0b6e03f40e254698d8e0fc416f94688b7b070c0e0855f0ac216f42df84e124121e92224c86f0891545e01386192a2b121422555058766525a76ec10117de340c2828d129d8b3b6c76e834b1d89540e1da945caa030ed42d4816b226a470c3a791ff2536225c124936f06ed53de2d185f10bde1434a7b8c14a9f729ac18b850d29f30bdca7bcc0f0daa1af479954f587261082893cc09224e56dc00253d382e632fa893d127180e38642f08b5ca31b1a348c6512798120e0c2c693d3000a0f541f0912715d253d4ada88b4a9eb568c5c5872325663042893c161224e10829e9ce1916ba53d494a93d2a9eb53dc9e9d51b15d1386660493d329ea3862248c38309214f4e604800527a6505457453d3800a4f4c1b58a6aa7a74f4c9a29123181a510c60854f5a9ea54b457454f7981253dc5ae94f51c33386460354f78b1a10246048c07265e230c4168ccd02ae2e2c60854f5874e2edc60894b71826175ca77cc3d181153563e380e6a6ab0fcc9aa54a182d61d3c1d794e0a65b06843c2932d0bd14d56910917126a94c163d392248893070c0e0855b0891155e178930485bb1fd416e884f0aae137aa4fc4fd26773f54437933a891312243fa5425a84a0ef2a0ac39329e950162c194148a87160c2a153e38b1a54ea861c11f218535fe2d394d481671a4c059414b8b22052a58ac58f16291cd62c887348edb13fc3b644b9897235fa97ec4f927c54a269ad92fc8923161ca02411787fe068406e84fd022e4a2424853798b164de29c3c3d9270d520e2ae87a4a6f3140c06e93788d2b12c434a54038b36500aa3bc0650cea129aa30c45123654b6620392d8a80f01a45f054038f561cdc94d53ef834248848b8878529414f861f986bd26294ed606986b909994b668b893e125b14cee06e84fd267617a42d985af0aae07049da9546a7c3036ca8253db82ae4c229ebc583067e0d042a953aba9f221ea9bcc46309214dd635984cea6e713f47ea53558382070c2df9144a68b140ca25533b89fa179c7ea886e894311b42505149829a4522355c6ab0e2d4ca627e80dd0b164a44231886f0922212c9ba53238ce21dfa98ad17124421e843d185bf293d49e61f9882f106649e4910925b2623507c8a252f786fa475a976c3ad0ef90a9e15591a3054d4b669109171080e45148c34e3f850e38fa962c74d0efd4b0643785e6a55f0084007815aa557003c30b52a98c564462950c47b28221e62933c14d24cd4a3e221843f099d49d629e853b064949861c28424a4531e8c2ae93c6a3ef1c8c45d51a9a8a6231c07292a0a2af1f8c91b917110e6455a42dc4af2a5d067642d819d1a09216e280885a871701a41c55167880e1afc6b487a1118e458e92d91e322af48442d9933e9787163c0af84050e9211546b485b31785332e2c18cca87170e2c0c250f98c66132283bc40728a53fe600b801d088203d427546698cd21de27eac84b22e203740e181c10abe4dca7cdc15f03853df616f8a96968316345a04f65a452109a7a5d2290bd132be2c68cae9cc735a40af858d0e8253b493a4d5f81b656c26acc58d2a29329e1fd8ca69a1f0e241f584249a131ae41564cdf87ae337a679c2772061337e169842299bb141c2f44ccb8e46505265dc3f3072a108265cd14d0ba932de27e8cfe97df2fbc55485071a091bae32986ea990b43e4826826f2115320e0b583ab28e52fc62ff86110e792fbe281850115612fb6357852109912f7e25784ec978f1ae43cc4bbd873646a25c5c72b21292d062eb92d896771344266854d10912cae0af9482965316348fb8cd08a87175c2a1496587ae57f24aec4af0a1e13324adc2eb05e2039a45ed5b91479203e33984a08fd7176c5de47c9a55631b23e0c50300d64d523c9c0dd11791d7e17180db080e1afc1664707a776225c93546f18b1a194c6db850110e6580497644bf898a12fc2744651897617522b5c6b92666511a0a8c1a102a11506257850b1d75136e035811a89231fd48b8884f10de500c26d448d8b9e133429085d30b9e25940db445b83820b3440687f4889316cc2f143cd84b20b320dec1bd0f8216cc425886f01510b763fa9171109e21bca03415181b6458a057d59f099502760a68bc6811f023c057836b013a020403a808b02a2515c16e818b17e20e6432c84770eae116c8b3800523021b6c0f0867f1fa90b76a2b89f313ea19420a8c707011e02bc03a8081013a0dac065815105ba022c0a38b2b2c2e11dc3ab867f031601d4040845b089200140ce83cd0ad6481c2598447025a36e45f7839905d241da16ec4770a521abc95393c909a212cc22f8601240d05460658707011e02bc0458075010202741b581512c2e11dc3ab867f08b611249bc80052302067416e914d13e21e4c4ae42dd85ba256a0a8d59f254d02be047945706d602bc0a88d0f091a124465d448d891a0dac0479457015e054404e85411a26194cae3945708ee116c0aa800508921bc2246c36b011e515c05781511a1e1cac2a08d1317e21234ad9454186d6023ca2b80af013a0544687872b0a821d7c6658bf08a83023ca2b836b091b22a4910848c82a30dac0479457015e27cc4fa8fb4815f414c0a38707015e054404e8477011e0dac065845b02aa) (q (ReplayFast.packedGroup 6 0x2b1c7e58a7715422ab41f390bd274e20ba375d4d1265d1a8e3ca87790ef6190c99a41eb91de23b451f909703d62b243d583b51fca1e6c3a5874d0d4507ae84b8aa1091a2b1c51f94b7158a3f2c47788ed0e8216344a98ccd036606e452a85d3034e0694068951f0f32008c46188c50d2e35fc41688a1156e07ac280837b0dd6064c35d86bd00a6216c55f4953954229dc1ec895314aa4d642f080c315264704543825d2b4d254e3c295bb12a619543298a64a12f2a843c2848d158e28fca5b8ac51f9629dc3919097036a4d640dc85d3034a4a848bd8a5507b20ffc8928ac90b1a56ec4a9875d0caa29965498ab70f8e299284bc723154228fca5b8ac5091a2b1c47788ed01a2425c2e385d3034606940d6914d164e29546bf83ff156e1d748668ac8a12f03440618723154212345638a3f296e2b147e58a7711de23b40d98465240e225c1ec91251592163484b8ab700fa0dec1d393d9152544963d590bb1fd60cac1da90d0a12f162c329875d2b760f7c92b8a5480fb05a403e914a8ebb16343a086532b8e44943ae4a3f947e475c55083f907fe425a8ebd2df1592475c550417181a205c28ebc5950f0a475c9b887e3118e478c60d8a550bc233345498147272705841c78180a5bf12345638fcb14ee1eac8f98ac50b1e4b7c55b8aa123ae21bc2f484fb157e15048a193931e4a096454352df891a2b1c6db886f1542475e91093ef265e425e52a85e115252cfe1c391d6891b1abc246879b15421ebc3d38aad2b6e2b22246c6af1f9629dc391848d0186425c0d9847b167e1e2c2558aa107b242e687d8feb04ea413a59fc72321724b7c59f8ac9155a2b142c68741072a1d84454922129462a8284bc5d303464b7c59f8aa114aa2b2484b8aac891b1abc0dc81b5091a11ec2e88797091e1c342664fcb8d72034c7e581b9036a17442e984cf099a2f1ca14c5210d693f2e5638fcb1592034c35c88ef11da06e40da85d10ba6068c55084cf099a2f1c52a87850d6a147c39183ff2a3e126c24c850b158a231c55f858d22c61af49878a3f06f632e27e5c0d30d7244843d587a9155a2b147e59429036a068c550932d14a950a627984fb099a12bc55f53a7a4424784543532da65a46b69f7886e9e970e4c2c78f4b0841448606986b9295543e62b092e6a173149435787ad0f2e1e6c9d385cf21f13fa61f99315266d1fde1be87f722413f2e1f88a8688f30ff423c4fa7898e1552788cf111d6e3d841a38f449e233c4475a83411d7d3c4619f834d1ea13c16241844a8a131b7c26b85089daf0cdc19d8efe9da71bfc8e64e7f9cfe3ccc7888e8a9cff39fc15e82cb1e0939fe74082bb1cfd3b0e7618fa71da60d2c1988ed69d873b0c7e58fe906763f027e5c333069a3f2a761cec31d8e0cd47654ed39f4e3b4c19c8ee29f4f0d3c1a4833721712026008800901252016a148fa7051e09e471b41f78dbe46b2001c805101207dc001825aa7fb0e1c9fe52a38c5219f2055c593254502162d391af004601f42514079826e04cc0da81b9010a01e405555f58a4611649dd8451269a054cafa94f2aaeb04040359574ac0f034c9ac4d878f72361ab01c52715ca032c94681b90ba201142654ae5ac0e2b92b00c86f244247825dcc74902c606841ec8785063e2ee2afec05324e106a60d481c8a8f7014ca3d55eb8f5a361aaf4c3f325b20b7c970556b8e9255aaaf3c6ff0cfd5796af28343066e42b2af2cedf06563b62af1d5e32bca3b341998fccabcb0d241988ed8abc73fac77283372175576e707848521d1575eaeb82f105ea321aaebca8b05e62a0a009c013003203e2056c0090159574619091c102860652153c6bd2b2102b605682a6ab97075c0ec83b104994fc62c693f0823350cc08c55c78b1a194c24b91dd0eb956fe92d92dcab731c6c19155b58342058c1fb81c4ab6712bc28795eaa98f4a540d18ccd170e531aa7cc04b004e040c03846e78c3218f424386e70cb9200e30d81d3089620ec40151279dea09a478c4e3f815a099271cc053012a002407c455fabca31b2247ce3f1c7105e62c9855f02f2123a289c513182a14b63dc80e281af14b406b8c108a5b14b400294f9224e3032a7cc0050db64574a6794f8a24f0e843a091df11524884ad9452d800a0e843a08add1825035e06b91271825144e06b8c110b0e1ec49008f930ada30343298c090f0a178465f8c0707be0e3c8d340d7a2ea503436d87b1000a035c606852d0a2653e6535831729f1035ea0687b1000a45d42798597072a035a8b4c2f722d1035e06b88c32b67528c6044fdb9fb63f2c85c833d21553f6e7ed8fe90656433a7edc3291fb556861da84372b4210ca65cc193033605542b9857702d232e2ad8c4f31fb14aae0eb92ab290952362ee948cab4f09641ec831f2065568e1ec831f03c23f02ad0d5010825567e7678ccc8ffb05543fe559bab2a565e91194a2ab2b16342f455919096488426e54418b2a0e843b04bb7874e2eda334c74d0e96185c8f286689fcb16a43bd41f1807207c27dcc39707322bea722c1a3039938fe71f8e4504fa09fc7364e459c7e397c14494409c7f0a2c14682811cb538e67228e3f1c720a3ca204e3f850a38fa722cfb91c8a0a0c7f24b2f882a0e54597555b8d22097aa9dc1a31a6954de0b3914aaa5f0fc49df44db8a06136aa94c415011d531e1e2935902b2) (ReplayFast.packedGroup 6 0x270c5c4815f138a1eac66c87410f9127167b783ff1961270e66389c3138a531a663c1a3198e4a3454b4cc798da32c4b038c2504b20b549ac80c304ba3c542168f24997352dc66a907302ae33345c49443198e32c465c8a970b16140c2f4886f22e2404a839ccb9152e3344a688b89296e3354891886f22e241caa6cccd50bae30f465854d1ac0e309465883d9252a31b412c8cb9152e0b540b3914103c652ae813842d209d52962d480bd018a4edc03a92b7240e059490253b78eea066a65cc9c3138a032cacf8b89276e0ed42d481b50ba2174c0d281a7256e32e29dbd45719aa4edc6585423965233629dbc9c3138a3ed466c8d6119a12ca6658942316524edc0d985d3034a0c845a692bf007e1e640698464a84754b458953b783722ca60a38157165141ce658901382a231b27e8c3fd0d8e1e143d2420b9fa2404c105907289cb139436a53a7ac22133a9ccc1dd03b20dc29c3c61b2a2941563a087a29bc341542428de0a6bf0fc436387412845493678a8f2904e23bba53bc6bf14ee493296fc451099149d693a91170e3e1752968c091229549e60b4935e99bf0f8c66f51e78d5217928ebc72b0736560a8e9c86f2442479a89cd09f0d1a472c13050cf86ba2d72458c65511614316a7e8512a127005400d80f8a11f14ec1934fbf82ce0722644cab31a2a0b8c6444f7d85c20bdc5464edb994a0b7c567455f9efa157a769cb95063e2e22762c2eb11e922661728bd285cf226400282e717e60bbc53142e785ce0ba45584123824649c2700ce27020636c26e4d08f21261b748484c97834624ec49c914c98c705a402c4c158e5607aa609cc7116ea0fdc6314b2787920afc1ac8c609147059459348458e824a92404c70d062d1ede35f86c718a1144e60980d790122ba489f8c0d0b2607b460a80d70fda48042f98a6b0b4213cc286806b182e303c3298463261a21148b8884b276e2d742898005062e0bdc79a40d783da305406b8c170b421edc2f7928529f6001206bc1ed182a202457487b101ad21563d9945e9013168ca5b8005250a105453595d5182a0c5c17b94f68d47168c499464587e20f9c6044643abde108a249c6430c8a124c22f859b0cfd127e09081c8893b166c351424998f210b412482fd2a56304a124c24918260e361ec8dc884932f441248c6b0f0a0e34651842d2a022c242048b790e9e10a41ef8303060a2a2465080691b2637043fc809b101223242d2957f0f421dfc35d86bd093e127464b4249871a328c124842d08520d4c3978323063e21545e8837f215921561c68ca304920c7c1a9872f064610b417e940b18251d6e03485892272364a254c14719990e36451838d15120c24700438d871a2c241c78c6b08122de4a968c78871b3b1421484a916f21024635838d17a20c2c6508653191e0244a9b44a99d8a092421483df095232841858e0089531d6c32787230caa194c5e88c8f012252942d38193229611142a681470af6326c2a484a910aa13cc2858fd5192d3b1612487231c023b14584838318d610243e38b7918f2323c2c895ba9d8b16541c78c6b08122de46fa8c789c030e645e84df58e82584ca8f4dc9885a3d8a55fc22304323e42451c4292aa91c6e76288a32a7d09262148249157e328c21684291b9237d4584839b0f360a84609867b28221c6c86290cf06763b6a6fac79b05425044a0b81929b9310a47ed8dc9066a0d04678c34b1f7d2afe21684290ef23b4c60982fd06062f445448abf19e2380458495011fca31ac125837f00ca07c46fa8ebb866a3f6a700c39700d237d419a8e0103e23f6a6fad0ab1bea0d2c0f88fbe99e310a4124c2491e212afe2148cf11da6304c17e842d08521de41ef82cf0c5646840218ebb157d372621490a71b913b4e21684290ef2099c38d867b19e333c46e48ed30492429e853832f068a3f02853cfcf0672429a769c4291d763b6a6e4c42919e23b8c7ed82498492559a678d3211146433a33dc23d231d09261248c130e3619ea124c249194618142fe842905fa0c145e88ca10cf219541cc8f4c8e370f6463c467b98f2092433d8ca307060e6c1cc8c6b16122f4420487c706162de464795dd194119ee2148f4484931c6c214871d085a1dec2d28c8f1fca2c243bc86050bfa09246e4823d233a0c1433d4249872e2f4418482fd04922a246098cf118f13726214842d0e3a1c6c8e98c9b1fca2c240a6877b0b4a323c3bc86050bfa3b140a0815b006e3b4c5e88309151201ac7008dc9069637ea769c17704123b4c3bd91d30b4a056c33d8045007a1c2c37f84d09da73b4c3cd4ebb885a10a475d8b090326470c6be8c6b28ba0dfc1248bd09d770f7c1cb838117a231ac17e840918262de463c83d90f0a068460d8eb70fe220949c346cb8d963aea866c6c701be4e643ce50998e82571a84bc3a90e9e0dd27e5c7ab086531d61c791de904f1e140d083ff104d2b268b188c723c12b1e8f18d92958b1e141fc831f29b24cba55fd0d1211a10a48704a659182230c4648825103a20d41e58a6506b52ade89e8422955b156484c4aa18b1e179443d883529e92a4e1f38420950f15742704a77a62a20ba532c2b1083d29561708c7480c301841014a3f87aa4b424a9c5a30bdd23beac8886e91db163494e94a290b720bc93c9251244206be2ac81ae8973103494a448d8f4e12e20f5c1eb091a)))) (q (q (ReplayFast.packedGroup 6 0x121b5d0c50b460dac2f88c4886d743144a984f323fa312c1b58b6502ce33648a08c450a1a03546218395108a1af4ac888a886d71054862895309e647f4625836b07e629cc2868c4309bb1af426e80dd0b79493618b8f34a18b4934002913f15e24d846259357227e177c8628c49249a00142988a7326cb0b7c2895361a27e43148aa8c48a6af0e849fc8c2aa18b44fc578924d000a177c8fe90c51895070e0af80dd07e613740e152e5a5961e82862c3a12189493692692978b3e46e2926caf1249a2714539524da3e6312c9268b650bc23074a8d8c2aa4cb1af4987524d837604043d885f30a1a57ec621524187264d9291ac593252d37b606e84f908c6057c6f680aaa40729f41718c5ea3074f9c2324f2396da2dbc3298b649e171d0c785816325f93c76ab393ed0e963f9278dc377046e4dba786c16b112e0dda781cf0d044a3baa3bfc16b2b09112606e937926e61122330c74d0cc21dfa75ec40307f23022718ce3110353ac679b92031e890dd619383748d5700b49c3466b8cd61aaa740cabf1ba938c68a394049c5b401474c82c1204d38a629e85370b9a0f126afc03702b534ce0b391410346357c0ca46298b3646cc39b92e50eee18a49b0438b8b1e05841c5471980d222ba312d1b30e6e18bc9ab40a584021894699873d0c0a14ec3c387190cfa15fc23791af229a0292712cccd0825388e575816315a136be0d985d3034a556245bd40f233e1e6a20ed2650839222e1f0924090cf0c7c91a483f88c6218a039d40d00cd009643380250d2e5402012c073004a09e434b82671c4a22dc7ab465f8c72197444388010586074a13dce811e66139479640738c3e0094137827910ce1a5ca808f2904f6082411c823b047a08b47a28db51eb63c240168485009a18f49c38839107e2104400888b0fa607e432f838f00e5200e242802d100509ee34b886704f654023e7c26723010096433869704ce3bb40128f171c4a3c6401f828523063c5213dc267284e3892012c8671dda1a5c012827b1e311ef6133915084f70d0479141f3807246020bdc267282d04e60958316804b099c8cf847b0c6a119461c8209004a011c01c87cf28a236bc33d822d047205ec78f8ebd1ee253647c095411e1e075404f843b0c7a013403987cd10021ef40fc813906a607cc79f417b84f63ac478d8f1d1e2e3c0c242951702f6013470fc8410fa601ca3e7c20904ce387ca228e331c5a367433d822d0472187c7188e231c521214026817b00e61f3c41d844a9c4b49347158e2504f238caa80ceed1dfa09e477a54fb8bb21eeaa7bd4f710cf0a2c43354f79e3e09c47ae4daf9b7a09ec6d754938072524aa7ad4f51dda0a2478c54f584ee09cc77a54d99f0212147b8524da49a3c7c13b8f5ca49b0a3c13d8f189a97352c893d127249a0a0c1368f18a49b38ac1358e24a24f352c78a8e2704ee3ca26a5d4d929ea493413591269a87352c1348d42a9eb536478a8eed04fa3c62a6cd2bf29a75344a698f1f04d63d72a69c28504de3c62a68cf151e6209e47945451a8a20a1ca62c27b1e29514678f826d1e6151167138e3304de3892933c08b21f149862c48161070e499c89142f185e249823f4c15f0b2a0e84329850500d61fa4055542387ae543a8fac3f3262913763fc88c90fea213c06e86bd09b91fc663686b717810c6e46087f10f0a45148fa41d1863607429adc46310ed4ad639b83c4a4eb0e849fc526da9e64c2291cc8bf0afd1f6696c87d9247143e62d490f8a3b3118c27c84de90ef1b1c43b5161a2c2137a477c8ef25b945ce3cd9147199544c627e86c7219a1e8c2d89444950f16ec54350f9876e066a2abd4330aad430e16f8422963b163427a907328a2212c427886f118a2c742f150738b1a1d042dd85af249d357e86181b09aab175c4764cd98346485a66ad141002e007407c4cd1a4f203c49038ccc998f1d3c1bb4cbd827e1b1c437884b24424ad426c48598f6217ca0bcc859028e05f40bf875902f132c635d87a098db036c0e0c40703812e2616c841c8bcf04642f34b13962645cc6af4b1387de544a39dc73b24d92a5e20e91d924a5157e2068cbe877b027465e855f19b22a5c58983a118da0ef4898411d80d604722afc55f152f331c5c4809d0971157e5898cb10abe3342549cd551525157e04e8cbd072631b466a8cc71712448c43d8835152e027465e8421084a0f6c612953b0abd2a4e1ea8a929963027465e8b13072631b466a858f0a6e46cc39b9309028e43e43c18cb107aa0f9c83950f9998e2e240d185dd0baa12f625e8798a0e7483c87c8420998f31b466a907319a249d4589809d197a57dc6638cd8a4eb4f6ca11413b829a04ea839cc6d29b1404e1c88424998f027465e83f318da33542c79157013a32f41c992ff028e05349848cd0997352fc261917498db027465e91fd19b256dc6584b2982be0e848034a9787e231b23eed2372ad11f263ee8832813b404c66889c317121f2454b8b2919b232c40d087ab19722c4c6638cd520e61c8ca62809d07be0dec2195073a9a61e543cd85c50b9e174ca4d941124ea35ba809c7c9152e2ca466c87ab23661cdc9ad93090c5e534c8e091931add2ca64e18b89198e2ca466a4cc78f922a5c4e2c7b10fd91f263e489c308251f264e18b8919722c4c0af87c919aa47cc66c92ef19611f2665c8b130b1e) (ReplayFast.packedGroup 6 0x207c8e794b307662f4403488af0c4a326a3f4cc672b52322a312c59b0c491f762c3932f25762e2a3ecc5a32502254a3b3cc6709223252314c147092117b627d86bd11dd157e17092e48913163c210882f106220cc910923724b64c440c0436b83464a32071d32f118620741fc80e2854f1e9c314427ba65e230c40e80e38e92492206bc3d51e95027698c88c6807709ec04e803b250a15b43f687b10abd00ee04e85ed007647f43d880050f5a0dac07185a30bde0a9c3d8800507da168c2f784f302ce0dac3a487ad2282035406b8c5f0a1a314c23186bd22c1035e3d8800506fa059c8a080d519b2168c2f784f306d61eb406b8c57108a14344548c511096488423192e32439035e06b836a854f13cc0b3874914fa29ec8a0838923be143406a88a9054e29d2071c36b0f6200143d691fd0bbe038c2448a7d14f60fb482a86bb0d7a533453a448987da4d9424440e386d628cc57d8af901af38e406b403b813a17b401d80050be614348dc856d281a4c6c666914126b21f84938403ba63647f43b38a3314fa05841b5940d0be607ac29a80e314f6194c2868a7508c600ea3b3c0e30ecd12260b084888ecf177c28982df082a4932340c3ed02c202ac42f87e28bdb027413d8681000a47f4613836b0bda29b429892c3184a307c27b8a55180d17b68fe8c2706d617b43d68c251c72301a2f6d45f0bd91a0613d87b1296e47f4613940d15d60e6ca128f52891301ac2c983870fba061223fc2f707da48a4970409d84f602742448b5f0a622db48fe8b6f06d61fb43d8847f000912268fe8489184e00c461a45eda81a2602244c9c5011d11fe3a1838923be22a4910952f16b9027613d809d0b4617c4a5b800523fa0dac23f8a7d149229b43a08a7b07121d9a23fc5a30bde13cc2f894b7000a11fc5af83bd218a143460f447f8b4617c4a5b800506d611dc8fe847f16de2db4791859107120fb48b4447f8b4617bc27985f1296e00148fe836b07e611fc62f90c50a1a314a23fc1630b221d0c23f850d18a2118c06e80fc88ff1d0c1c482f723be4594687409da3fa09ec23f809d15f62b445758e2309121ec43d68005200e2be2244d1fd15f61d0c1b585910be614345798aed25fa17b204ec47f06d611dc8fe859300d602745b78b5f02c211a48e887430f963c8c3d695eb1ab620fc5b3409d88fe0dac8fe86810be613cc3ec809d184e317c06b848923911f66af580fb28fa3a3204ec47f0d020dac23b95750be613cca06836b00d647f42ef87e9000a019c7a9838f0a261f6404e4681a3fa0dac3d887ad0fd2001223fd1fd06d629f45248a3314da16441c78ac70be61ec43d6800514f611fc1f986530d012b1e8fe8a7d071e1d0c1b585250ece29ea3f4cac7077a1fa46134ac782be457c1c3936e930350945978f528f6f118c27b86bd27be4e5a351c2f727f11a062df91a68beb183436789811f9109ee563827a8a371adc636427b8bbe144c2fa827b0a6245748fe8afb18be52dc351945f12a61afc00283130d02393428d82e10daa427213dc5f504f61eb4a2f87b684f717d42ef85130f6e52dc0b5895323fa001418b84f306d629f462f920307e21afc13d8b6f228230d406a850d0f0a536213dc0db04f51ede8fe8afa8beb177c28985f5000a1ec4a5b85e115a20dac2f9840709e6038c2938af92aa628ca2fac5df0a2617d43d68b1f0f6e567457c47b7882a0c5c2ef851312a613cc1b58a5508ee164453d839505be14343ab87b70daa314483d935f0756393258fc3f1082a1d5c8ae836b011e164485286a312a6039c72684f30a360e7c58f935f18a1429657c8ad114aa4b0c27b8af28beb177c289945f0bea14c41b585f315f213cc52a45f5a8be177c289841514660b7c0718af9062e1afc85286d51c7217d45784e398a0a2952563cac71c72177c289836b23fa4e7ca228a7d05be4d6c27985050be61eb462f5445a3fa38e49cf8b6f0bbe144c1f8853118be0e4c53b539f86d6177c28983f1082a38e49cf808f0a622db435f9054a73f0e8471c85df0a264ff49cf944529e22922a22d5e905be2db43d68f34a73f0e843a084150bbe144c1678317165257ac524946916cd2b1e71c85df158e144a9adcb6f14fa036c96c806b27792b1e00287b123fa0d749ad8b6f186a1e1456391e10f42317c6c38d3a958f2b1c463535ba81a1d049ad815f25de4e7c617535b8e822da45b0839b108a4aec9c74e399c72178400247b38e9e0eb43d94e39a88a05cc8a091fd0bbe144c1f88e39186656dc62f4e3981aa0dac23b81770bbe144c3d685312bd617cc71c84f31b8201ac5378a750f0a4d6aa22d44528a305cc8a054458bbe144c35f86db28a213cc17d9445000a4ff41b5850509ee29f49618c52a0ab1d041d0954f20a953669ad8c5294ab0fc452a54518bbe144c35f86db288a001417080d504f60c5c96181270daa3deaa22c7b10be613947c453fd874253f23b3d15f0ecd4e0e0b08743263e4e0c23453e791862074924c161063e4922248c72b0e8612429c3d1f524314de62d187b924014dbe3f180aaa6c305842c785e91e9621bc4398819246e0d7c19993fca69f01949a7532387da457c1c392e08f6716843d99322a66f4fbc99b535789fe4312914d22110961af427f9228a00f0bdc1c4900686d744fc1b550c587e61372621c39510890dae862836b296e)) (q (ReplayFast.packedGroup 6 0x10fc8b68a0d10424b744379171244217144f68a5d270e26ec91f841b14221afc4cf441b875e1e9c8ff841b0e16366a091d359024645022e2c9d3107e28343bc89bb087e1ddc2e28a190e821784a7f8940907f0084308832713a6171450c8607002e14fc3958bf1107e26ec1c1831f2156019c4b08205201a07d44cf483f8042184419389d30b8a14fc5f8800f004217fc41f8067074e46840ad8ec2907f171429f8bf114321cac2f0883f12821ec4a3a8a0e907f003c3cd8fdb2a7255e48d1481f8bb21684a7445c58b8a26ec3088021064e207c4a0840902e6425a40fca7b141a47f450785d7048730f44e941f1848607c22e2c5c523e6283a2e2ca7b103e24642ef88210b8a21bc910932f13a52086a478a110a02141c500948b11d5207e5068583029a05841c08caa903753dca8047b98e9e1db23bcc43f07f209ec3bbd16d12311db62ee817329d11a6e1da898a8b8b283496e8a0e8b0b172c2e2857e8927162c99e438f8d0a188434d917d222909268a585a7268d07be11f9534814b010c0f74037806e10241ef8249014a0ef42c28c7a814b0924052838f06d610241ef8ccd19b2051c2498c6b18f209ec5844493a826124c6308a7f0e1e2bf2249c49315022bfc0b09259223d124e2c6878527b2469c391865304f649ac581438f84921db4052836b0812124c63e8ca3151a31bc99788c724b6447c1c744938a6e00dc20485dd0f56166c39b9309236610fc02287950c5e174c3c391170ef24cd424e874d07661ddc2498aef117d1de60eb8d948edb092401b8409194a1cdc3d591b3261226ac4d487950c5e1e1c24e9117076655b46b74249814a00dc204824919420ef463d8c9d0b061db4652803708120ef43a489ab135231ec1ef81a3199a06d40a3924716160584993476d8bae22e2182c16126d90926182824906d610243b6842b0852019c3bc8a7f25f22f2a3bcc06706d60f7c3bc85070f7231dc63e8bcd0bae0ed44bc8afe8f734cbc463925b034633343dc81b48ef32a04546827b076a28d23b6c40906d60f7c3b6877911ba236c53f8a8d04f628d40d18ccd248e06d23f4c7ab1ec51de63b68409034633340da814723821ee443788712442451c9978c6918de501439187ab086e36543bc879b054219ea3dcc507223e4b7464f89a31342491c583476d88120dac1ef8a8118c231dc63e85070e92160c2eb87ab25ba493c4388783228e33343ca8719828e332a124c305014a0dac20483df18d631e41248a891936328c3a487ab13021eac6359249086e207c1d991cf0e322f42387d2c72446447a182c0a50eda1c3c1828c788edb16342c38c9a8e1f0f7c96388c724b602941b5870f193633740f5470f87be4b1c461882d06d610243878b8b14fd1c3e1ef92c7118e496c461882d014a10243b692dd0e1d1db6283870f971631aa052d297014918a62c38b8a8b0b336413d8b0a814b0f7c052858508123194a5b827b1605161638780a5006e0dac20483df0c520ef453f85050b0a11dc8fe94b70f6231bc57e85f3258e194c03588c3105a489c986850d0fd118a6052803706d64cbc46192370eda2a2c8fe94b70c5232923b6c0a507be09ec052932f118620b43a484090eda477ca5b94128edb52dc8fe8b0c8ecf1db4986470fa152029401b8409193a31a44d189a10e1e2544583470f8e924cbc461882d18ea47cc64f4629a25a2c2a1c7ccd9161902963d8840918c200dc63d836b150248042d185a10b3e2bfc63e922d18e500de01b8d87034602921a8c1051b39029601b87b9014a07242b69200814b0dac00980370f724de4a0683c4806f00dc0528c7918fa0e3c2048c610f5e33646668aff028e47049f48350871f31f4182cc77081231843148ccc814b00dc1c780a502ce450406a8cd908120f7c2ee87af199a4d640a391c1007a053c0518b230d5e1e6c3cb8bf10b961e243c3873d0bf2180431387550046014c02e805f01e615fc36c85a7031e1c3c388825109e60c143b38c6f17aa568c60b47679b721d9c58e8c8c814b0e3c0b3914119b200dc20489a5134e09243d78ccd086e4d640c7803d029e0ec40c58b2317a207fc3578879014a1e6a312c78526e2488ca04438f806e10241ef8ccd0c4a31ac584816119460e3c2ca8749028e4c92312cccd028e1ebc20483df0f0a4704312881b161a16349b8831f118642ec41683d9212a2714574481b82c2163c3a493268c4b2bf4637858f0e82504c7b18caf2bb23d0a1a8c1610e92552a01bc83f006e1ed4a82840918c2265c4ca8bcd0c4a333463b814726b2175c9238aff0d5e2f249a8403786a21ed41da8437060a47c42d48167033600dca8284091e3a460440d8c0707b2449240dc7b52a0a0ed421b830523e216a40b3819b006e460418f90bb0fcb3f3419e90ac86a31ed4a8284090fca2bf44828adf199a2b1c1bf814710422c1c35785d70b061e6c3cb87232c461e241a8826515d20c1415447e587be10241b587b50fca237446d8a7f0c4a1d2466681eb2492051c40d86af22e51f962c784090f6a541458f899113262f2c3128ccd00d20e5c63481470bae1abc0be879b27861f9258fc58f0e92058458f8ccd0702497a58fc3df0fc620649244ac78c4a29ee21f91b2938b1ac45e4483f84921ed441f89819612217e1da8436907f31e42048c6b0e920dac5448249134e26943da83df2492) (q (ReplayFast.packedGroup 6 0x104c7e541cf812e19bc8fe827b048610fc4fa88e709fa1e143a483f922da27c42c18dc2812f19bc2d4827b0486007400b809711ce26dc91f87b9127603dc69f40978cde16a48fe82430c1a00743038017012e081417a923f0e9e1ee40e780f704ca1b641ba8533058e50d427a84fd09f62aea1bac0910cea529a163cd991a8235d435e82c719310bd61ef83b50486003c3068021003a181c00b89c111be13f410983bd267624c40b380370d9e4b4407c86bd107d084e3da9504840b025c33791fd0486003c010801d002e08144e088df09fa0bd48948213137224c41ff844885eb090c8fe866f012e08144e088df09fa0ed4007860d004200743038017077a215449881670d9e4b4435e85331ef508161da8611004208120e7c7b50229025e1da866f0c22008404b8213039e08160b5874f06e9073e303801712ae08140e74213803a005c0b38524839f237c8fe89c10486003c010801d002e03dc49893e501ba13f47508e9326e6086410993bc812f073c3da83b50cde47f4121800f0042007400b83df05ea270446f84fd012e15f40b39225126211244dc40978cde073c00780170efe025c3ecc52127891dfe1da913285eb1ed41da85a9001e181c00b816b0e9e4bcc94d809704063c340cc41cf8cde16a48fe8243039e289c47989c109fe1ee43ec894707be13720e7c3b50cde16a4121800f0042007400b877f0fb20ef44ab88df09fe0bd442a893102ce153c0e7806501aa1af4ac893bc90ab4c4c99d47d9876a183430886070bfe05ac3a7945b06f11dfe1ef8243001e1834010801d0c0e005c3bf83bd11be13fc99d8931006e1b3c07c86bd01be3a2a3bfc3b50c220084303801702d61d3c10194de8cdf47f413d82430d3619ba362c7b5076a16a43a791c30efe3c3494d466f8cde522c4f5466f93ea10fc8d989f10bae19bc91086c5187a24ea362c5a90f724cbc4db466f93ea13d4a3289f089171fe446487f5109e1af41ff948309bd09ee8fe848b0cde1b140d083e5048609ec513949911e6037480493c9016e034c2798d3705d6262213dc48b04f6247c33786c503420f943ec89c102c60f541be84748fb31b6c20a82430c1a18440108607247e0ebc3a786cf0d7a0c9c6c68c830722258a337c48b04f619bc8fe891e8d8b090c245894704f623f442a894b002e007400780210bb248fc49883e1082a183430386cf081e1af47b5448b84861f64362843f091646cc4a1912310de488445c894b11970f9c41048b9801e008400e80170f4e1e141f3879f265e1cfc4988115247e0ebc49483911b1d122e1f28243265a30f427d948f0bae122a362c27b0fb223f41f286c52659207e21f916c8fb309ec121843f236619bc48d878507ce1b1496e886f2442514c48346c5848613eca4789228cdf177420a923f0971196e0b98cd4891710fc8d98a2086cf10fc8d9844306ce10e4a4c80cb144256c42654439887e46cc47a81eb291e3f621b3c243003a005c08084fd01ba112407b92dd1d0e280c2908a2084f70f9c3c29415048610fc8d98439128609ec4a3912310de4884a29892e84f70f9c0078021003a005c1b3827b12610d9e3d4843f2366250c0bb800f00421f640ad8393029a3ba41b38ede887310fc8d983e70f0a090c8fe90b70872232443d9453265e208424584931382281c2d287b8892710fc8d99123103e17a2245c43f236647f485b8243091613d42f4448ba3fa269a21cc7cb048610fc8d983e70f0a19bc47584391406448c437922128a6267221cc43f2366090c8fe90b7291a0f9c3c28757087213d42f4886f10e6488491387a128a61e7c41091450d761b1436187450926232c4d587a7091601bc035895511ba0eb4186867100521e3c388448b88c613d4245449387ce1e1421f91b323fa42dc27a85e910de48843cf87450f421b0c362914510424cbc439922708c61d5c21c88b9119a1e9c482848b89260614245861b073a196a482c43f00de255c3388f751f0923ae41a91fd134e10fc2218cdf13121ae4a60466f8f9610fc8d991fd216e0f9c2d287b90cde09ec4e0466f887e46cc1f38785048619bc45c88c724b6448c2f484fb144122e69978821077919be2d2843f08821e9ca47866f0bd2129c437806524421e7c8a2873f030a0dec912483f8a663ab2410c7852701207ea478a208edb00c43b689bc8eef10fc8d98a1c8edb448c4e045c5887e110c264424393a6090c48c85c513da1db4a0a89408edb1ddc3b691fd14311db612189190b8a27b440f89bb070e05843b68595034649da40fc7770eda22a412189190b8a27b421f81730fb228641d087410b2a1d8439194bf108a28323ecc74f103d1db63bb85c513da48843ec894113a61e141f394a3265e1e7c50c89bb0e7e16843b647d9a7de274a3bbc243123217144f68a0f13a61ddc506877987262a4a3bbc5c513da274c21f91b32b6e2862292c0f9039d106e29293c88487090c4dd841b128200c44e942438b8a27b41218a0f0bb248fc50c95b713a5106e1218a0f0b4617640b394e9083626ec9e9914119aa0da43ec441b8486283c2d181670bb20d4c8fe958e848710fc8b68a0d0bae106c12189408e17051c5a0441b883628643a0843f22da28342e289ed252a52341ef87830f3e0e54ae0441b887e45b450685d70b06208420d89410bba4a54a46923f07be1e0c9e889ba8837) (ReplayFast.packedGroup 6 0x13ec2c687850d7a4e5c46288c7109e496c2f1911f0b5e234c1b384d9127d024e0c780ab0bc2025c24483bf0156178404b85dd09be563c0108611064a10fca468093086e10c43c581c724ba149a049c0ab1ace005c00e80f901564d64306887f1ace10fc2f080970bba137cac785ff0c0e122433c8017001e024c65685330042184419282431c8a09ec21683c720b5122605585e109be183430386cf004218441928243087e00742ff848924ba52343c58493086e10cc9fa82fd255600dc2fa82590d8e4192249c0ab0912137c04b948d087e49741b587830f161c8c2f085dd2b1e0574121837b101e16342498435006e1b1c9874493803a005c21484928a4f52343c18d670bee17841218e4507be00dc13d83c70a4d09ee4e0827b11e5149e3a0924f20e6175c89881ea89bf007400b856d22820dac07c44898042003c0ad8ccc831f008430880ab0bc20c942ee8097087e003c2ff916d02ce073c4c5958f00ce063c8d081838e7a3b0a06cc0d9030510e617b8424878f13f427d88f486cf032c21c40ab8cde56dc05541c3887e003c22080170b3e0f1c29588048157025c33781c31456090c05583671446448c43792210f0a0f9ca2989ae8387025c121866f0156070c493915d255a23e451781cf26ae253a0e1c66f012e02ac95694bd11f2090c51784ff05ee0f9c0e19229129e20bc212865b070e27221b3c3671456207c493843f297e166495694bd145e23e41ea839305ee11fc4a783e50342037420e447fa4021e2ca464367887e45b449383670837051c1ea839307130f9c2444367887e46fa055c66f012e090c1b380ab08fe106c5158a0b0b160e246db441b8cde0d9c055841b0486025c23f858d09f6565c2f4447f941228bc51384f52b35106e055809706ce56346eb860d0c0e289c12186cf0f761af4889438990de488446540ab86ce19bc20d838908fe068c04b82431416118c27b88cb0d7a230c4629237109e137c06a928d2282196c47c81cf02ba27244938387015511fe1c4824306d6196c0e783e729461af446188c5244e213c450847f11a215f448a447f8d7a0e8482a89b908fe23a21c4c1a3012e28249468a2f0e82164412184630cb623d41de83890d02073c491441b86ce19bc04b82430836252c51794a3118e478c60d892328ae57fc47a441b8cde025c121841b1416253c23184f711961af446288c7109e478c26f8c1b01ba249ca2b88f8883718341b386070d9e025cac6866f0486106c49f84f70ca6528c35e88c3118a443c913884f1142149c2be88d2883719bc30683670c0e1b3c04b958d0486106c12186530d7a3e0a20dd4a3118a231c42791e318362454a2b895311d213cc3c94367883619bc04b836714160f9ca5188c9106a526424588e912ca25f21b3c367048613d42c5866f0916215404b85e910f620d466f959b135d215612184f5012e215245cd04f211a09bc87d4855ab36263a41fc0d516390d9ea4c83668f930f8ca114367812e28ac121866f11e61f241b394d7105d0d9e12188f309f2025c515801d002e269c07c83e3107e0e244e0816b06ce45044a3436783420d9c58947c989f228ac48f83a100d61f244d3483fa992122c4c447c987c60b7c06f96050f921092407cb0f1381201604984a28cdf201404b89fd048619bc4fa88e709fa203caca466f900a239c20d866e900b025c4fe836b1009203e43792210eee266a402c08f12751f960b3958e8eef1e143a086c70f391d9e0d08d888cdf090c4fc84ff012e27f43c286bd272e231c92d866f2b2a27d2337c9f90486025c4fe86bd0f0a4e5c4619227118a213c450857d227e27aa2bec4ff0b22194c2318766891710fc22180d326e90f1e21f84410b3e14ac4074367816e4022193c5e1138509ee08082430c1a00743038017006e037c36386d901f2081c1e341178bc2038c4e040978042184419391fd012e003c08b87770a7e056c04b91fd123e05342c4827b0202090c00e8017199a03dc4a381a107fe037409d8e7b065239f208bc24304f6025c21f800f004246cc0ad83671236160c2eb8117199a23f21b3c27b012e0084007843f2366056c12184fd0f0a15f4666894303420ffcaff815f01ba3f54245886f06cd15f627e91490e4600843088327001e17fc761856b2325124e07c8e44887310fc22194b084f709ec21c88e70926003c00b8c972519124e04b827b087224448fe849313e910e621c866f0afa24bc2f089928eff237c2f088d28afb038c2be466f8afa10e48fe89a709270ffc0d0858f267e45c43fc886f1192090c41084928afb10e404b8906887310e4303860d0db200741218097002e15f407f86c70afa183400e82651e423a2c12c80e5271224b41818f328afb068c21f802123660f12292c3fd0a4910e621c857d11a510e68fe88f3012e23441fe81a11592057c21c457d8bc2025c46883fd0486237c292c74927ce3f421e3ce9f1d460d5474a42f59ec63c941e38f42840b525440241cf82ce335204bc1cf012e081417a83b5004218441a983250a4a07c418f83748a4b183430381cf012e081417a83b5004218441a983250b5217fc2a7831f06ea4aaca9143759fb60dd467890a686eb3f6c1a090a685eb0ed4010861106a60c9430686070bfe1dbc21b92ab058f0c7c3f29124840b073c102857d0f56540a102c1cf0cde025c1da835319aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c35e91a711864154327923701b2274213dc3bf012606444ed809701f2243409189cd074252343c18cbf07be4dc4461882d087e16543a087610e4652fc42289d682470efc049819113b6005c09140f9877e064404989db0c0e025c3ab81670bba168ca7486110eaa17bc0d181670bba168ca74801d002e072c0e4836901f204942a741cf909a230c3db4191877e177404b875701261124234819113a2169c0d1827a8323024c23484770bba025c3ab8243087e073c0d185e122da4a544c5827b13ae10a42eb8190839f073c234c0970126090c23489d10bc226cc3a193a1132d11a604b8093048611a4486843f0e8212244eb955d291a1e3c1cd848b27e613cc2e244898b1a12a42a9446988d212a404989d7224621cc91b8097121a16349c985e1136511a6391843f2ab911261df8489012627344868243012e11a42c683a10916179443792210891122e2c6843f088616c42eb89d724d62fb4391926513bd11a648689d109ea512c4399237105a21bc2c6843f08d226cc0b98cbf22820f7c41f446988d24c7c9c184851aad122604983bf012e090c0b3929522820f7c06a8489163a2742244c3bf06ce073a224c741132e0f1e36383f10f450efe0498936815713fc26e40978156025c04989da812f47f404b4357ab224b0216ec18f132d0706a2591f510dd063e07286c7080e0b742de40ab812e063c049824311c613f40e089df06ae27441e38873246e11244868489126e0efc05544898b1e169421f84410f7226cc1c589590cea4d3c25344498486024c0c788e30382277c27e83c710de212c8b88793245224dc1ef929486af177c049824311c613f423b85330126277c4718243003a005c4cb80f90da64d720e0c18f0126238c121800f0c1a007400b87d913a2122c4b88261038227341ab890d012a01ac01286af1b790d5e121809311c613f421f801d002e0ed40e7916d01ee24dc4eb8d3f01ba11242eb923f1d064ca41ab89b28383122c4b887d913a20bac0e04419a3d20edc69941c18832162c27e8a7b13ae175c0e0890d0b52122449b9295291a1ee41ef878327a226ca244c41910de03749aa441989fa0f1e21f8418838321ec3ef84db01be265a0c7d4990126063c1b389d0831f090c04989df09f607040c7890d087e0f1c425886f08334b748d989d6878f118c1df858f09b216ec2da93b913660ea46b341c1812607044e643bf8d82265a0e0c093031e24342c7949906ce2744b0a944b10de21cc43a9237114207040af83a386d624da0e0d2211096024c121843f038206049bf8147290e275a0e0c36713a2118ca5d86972932277c35e93c708321bb20c7c0930486063c34d89cc831f52644ef948b13a213d421f916d13ae4b7443792211096118c0c789b307da4f1a0c7d49913be522c4e884f5087e45b44eb92dd10de175c06585a90f724f840c741bd81ca07020c7c43f088616a4a459135126624fc03289290b1613d409f84cb10e614a4913894b0cae4c32055c15f01ba13f416e81bc812f278c049c243012e024c1d18a2f078e28ac27d80ab077e253c35e818f124e163c2f4886f2442564499780d5289227220c7c09701260efc0c7894e878f090c04b8093074628bc05586bd0c1a181c36794b70f6246e42cf958d141610fc00780171ee63e0c2428dbf0fda02521dfc09701260e8c51780ab04860efc51594b70f623e4c4938a0b02be1d9c4d743bf812e024c1d18a2f048613ec1ff93ef09ba21bc47c944b06ce282a1d1c093012e090c1df83a3145610fc22183ff29324f245f688f909e6112450543bf8126025c4a7818f0126025c0558243124e17844e48525135d0e8e29680aa85eb1d042c687852a41064600b8607040e003c2ff83b1032219f48d0887912be25543a08cbc84f748ec3f2424782be1d6a049c27b048e024c055952d0f5e183400e848b04c2240c7928259120d09ee13d82470126090c17a83a32a5a247a1d1c4fb235a565217ad52d124509ee05587b10126091c121860d0c0e1b3c7c487410d7a53fc4914247815652dc0558247131610fc8b683a70126547c463925b0ed9091e13d843f22da024c0dd80ab0486183400e8607002e03dc36794b7048e03747ca8e8a84f702ac9bc843f22da024c0d081bb0486007400b83ff293203dc123928b01ba4de4306801d091609844c486af004a3a22123c8f31ac207aa049c0ab0486024c123827b26f2251c17a84fd2932234a17ac43f22da250c9bc89470bae161c3c28741249e0ff4497427b848e024c0558243293223f42ca88d30a5a251c27e85e910de48843bb892e848f024c05587af003a178430682650042184419282f4812702ac00b8093048e048e3d891b90be615b409142479296025c05580932152090c007801d002e52dc3d888fd1f2624fcac68653048e55ec46980f7012a01ac6d580df125d091e3d88f93127e194ca5b88fd001e005c49480992aed024e05582430126251c4a584fb04f624a412388fd2b2a0e8c32a858d10e620b43f3424789f6163421f800f0042007400b916d12864b744398875105a22841238931074e262c46986bd116109ee04983bf04f623f21dfc2430126251c4a584fb0b1a02ac04b843f22da0ec44a1898b25ba21cc41683bf127e563429986531eed0efe21f916d1286003c010801d002e1f1c5c5893084f7090c04989471296) (ReplayFast.packedGroup 6 0x85a059c30f0f5e1ac4a4e8d8529521e6c15483a9287e2dc405987890d81085e0738f351e2604cc10b918f1f0904ce2a88f348133353412e81e3026604bc00880090a5e026249fc51d09d519a62d4866123ca19a47f2493b804a3d3a497d533172524a62ce88fc86f355f41bc81411af9246e012892312363cc2491c0251e3d246e1348efc923309740f180b1039115d63c2825907fa15d49c748fda2a223f248acc2f07fe2da2483c25f04ba24162fd919491fb460c92e46f38d161bcc8e247b9abca1ee476647778c6a30e2196c32d0eee3b52196c32b065a3b22475cf811ee212047bc48df90b610c2469cf5506963db210dc64728f2234a108c2111e063c1a108c2111e9a083477d42118422086c77948dd8a1a17ca08cc5070232447a469c16b226a452c33f48cda44647ba43cc899119a21e4788800b2379233644c956727da17f4ab6887490b7216c17e886891635034a2f815a90d322644348875112e0d0a434c869113322c44668f3911320cf41a08ef12c463d02466c32b065e0ca41968f611dea588c75b48b19e8a3cdc7588333066a3ad4b118f5091333cdc79c833f1d6522162e993a890f33c44a9a834290a303c4428434390f23d1477a83431d6d21e643c8ef306923ad243cc33d067e3aba43ad28710ea0d2c1a08ef290eb3d4419e8efe90d321a4788917b001654d2434c0432ace17f48d0485da1923f7c42e83450686437c44b8ee090bb43247ef832b215d216e42d842f2751216e2e995ec90ab21545e583f9179921561fe840317ad214e1988f42909b0d3484a483f81be21da414c82910b91e9627484eb0d76035458087a4907b0c3cb05481f8b624c3a407c3b12832064a403c03724ad201617688988cdf0cac197900088032dfc337880507ea10045c64805994e2e0230fc61f100a41b41958fba900b0d141978fac8c3f41f47d7833920cd112e1c88b88883316a420c402f8c3e00bc22547ed8dba4e6a397c3f107e62dda390c72f0e4110761c8841c8fcf166c2bf47e5a87242d23ecd0e121760f2482747c1a94226fa3dccfdd065a3f3231bc1d70c6e46449be86168f272214001477786863f0a2dcc16b0b711dce11983188edb0cb477247678ee23d8a3adcef506563ce23a8c53d211d1c6e3c283e70842483c55688328ae7315c35e8c4c8acb17340da42bb8ae615940cd421585760852369c18b1abd1b2629d85370c4e1dcc39e45678aca159a284c1090a1118fe31f804f10d21b22367c26b1cd91b2e36594c51c9609e472d46cb9cbe40b413b90888d8314dc2ea469b8b4e02448fd457d884a47543d0425b8e36096c9908ec7068a3b8a1bac375214e3f6a1bacebb06e9096e38d9321067a0d04765409f8d120b0c04f946b100e096a284c57d090620f442985088b4b1eec3b787988a331d448db45118a220b7cae7451195120b8456544db87e629da08dc52702350e2e28c92628237024c08d84410886183430386d10a1a13a216ec4851c25046e08d86070c1a024c22184410da21444274411b85ba072c4d589a711ba046c4ce844f10f61f7c2a980d5006e581c94a8969120e0bbc26d41cb803a005c0e5411b803a005c08d81cb81ea154a08dc9ab11ba046c177960712d1046e46e82dd1356007400b81cb135e154c07a85a5134e141c21f8441006e1784722929513260354483911f10e621ec91b87df0716046ca3b89548ceb00dc94a41cb85ba269c4d588dd0a0e5654439887b105a1f7c2a988dd087e007400b80d501ea046c01b85e10346019494a81cb132632b4ad5890685bb265c4d388dd1356141c21f869b135e0b7433a911f25ba241c8b689a28ceb1694340899b11ba26ac21f8441003a005c43d88350fbe154c06a80f502361ee40328993285e129c983867512a90b7634d89af134e23744cd86811356141c4ce844f10f61f7c53d89a30bae154c46e801d002e035407a811b05ba136c0328955120e059c87c469b9356269c46e85072b36266a340c68113f2266c17188e68d031a044d582df11e91a0617082f711b91136242844c8cf30fcc42d43fb87f62b22337cb7f182502b605180ac8cb70fdc5dc46239c32144a310c3e5265917de2c68f2a8beb164c3e0459f8b2a4e4a2c5c7a7158d15f630f8f048ae30d9cafa40338c4600ca2abc11f2b0112d625a86ca88d3110c2344553a95e024a0f7c03903dd14b614f8d96854b0a94895452ba682024a293d4910125149616f82d50009137e1cd8b1489bb164c9c644d98b8e5622249c5870ae1122e2c791a48913058cab544699ff2024a227c58b1b6d11262c792fe806700cc22743efa41247621dfc74d0c8e517216ec557252109ee1d384308487496c9ea41c39c06083c7ee41918c424452091c5a70112065207ccf691e7e3c7c5938f0e81ef0ed42d4854e81b32e1c1908f3a812f101c8d4409381b2024c12180f7012e1ec43d789db13be13ec16e409781b2025c0478093139a036404b824311c603e44ed84fd26760fbc4cb40f991c62734091890d074237b44e881c301f1048e2d185f101f34d5c4ef40f781ee526404b809301f20d9c07b40f993be1d5c07c40f781b206ec0498243003a005c07b88e301ba3a3207cc9d12b1a495206cc09701f2024c4868123139a0e841df819113b652343c18595048610fc220827b0ada05740b985f11366526c4ef83ed243a)) (q (ReplayFast.packedGroup 6 0x2ec44a80010fae02e2001c68705621a740014203846e080a10ac7bf04291b7636e946e8c6318c41509492914f099ca9c41f7831606e205dc0bb114e07da53bd27f0369226e20a889a94cb58645cc4a5d872a45aa517c95b2b9229e2511c5892481288601a9544943b576c87a46918d2238fa037ca9d00de298250cca39164a01b45714a11a82a2a9a3fbc1a10fed283e5d88031077928361f38a4e8b27164c5cd83e71729164e1f983ff19c103e601280f883a301ac2c99227246e0742504c2670f3212ac48d4a03804a3d7213fc27f1de919267ae86491de92806133831693e307cc8c0804303250ba60f082e91f6d27b620381bd0d8e4ae24e9cc5d2a3e231c8f181510a2527169fb8f4493874b64643406980d2298c0378aa880d301ac0348bea9383270435f86bd1901270658b8d0c937b12bc96f49bb885e3d8a0e8d38b2469073e3a086bd039e118c0e841cf8e82194c0e7846302950d863da8360937310ac2169070936705bca934125812603bc0928552935f56dc551426d84ce09a41368ef5187638aa4d5c759210d1c5635e87149353118c56046ef85be2f4a27bc4f70ca61bba4cfd52f23aa267a4b2c3f107ce2a0244dc2d92bad1ede2cb843f012614ac92e879128611bbe35e86ef1136212c91087b692b301ac0368ae08e432594644418d83160632277c4e909dd19ce3d786728a1300b4284444d8c361132373c21d0dcd14563a58720896b145425a41798b2205e2433c39326c10fde1fb886687eb0fd4532449d8e6e1272451c4772ae9197e10e865e8277162409d45778aee228a26cc7a72b4106360c684d886370ffc18d47ed829a475a31fc6390fd90d466d28e01020e0d4226bc2f712b10b2e26b82cb0c7d269e1c9817c8c8f2a343238a5a92831b1c4a047178882110c38b49a3872611224cfc3f12be50af615e935488eb057c1c984748c4f0fb4313499da41e10842b0855925cd266e27580928d4f1a9c7c749978ba635ca4c9c3f3266d19261468e2a8357059c2ee81ab12961924011499187e2430a014c3ad00510f1e1f886c7078e2a1ca2942bd857a47d24c5c391084126061f390bc92ab05a403a819a8e230e1c388464992aa318a229c4d1099a114c9d140618afe192403049798abe28d24b4d47f2245157e35f83f10abd25967be8eda92c7258c16f82eb182d258e54682d314f9258655383e31519257e286936a92b30b7c5bd4957828e47da4aac5cd03911fde1f587f692a313d459b494b835603cc01149438f0a4b924a0c0df23b1146e203851a927f20040e9492f82d2066a482c397279519ce339830b24791e960d0878507fe1e9240cc50f0ac618bc05643ef9fa21b1c06f83ee8a37146c9df477b8a0a554a1a3d0d11dca1b2c1a3917b21fd1b160b583a70b5244d43a791c30f56540c3bd88971e35156e9f7886f19ba156c2ac92c88ce30f8c861466b875e1d3c7f243e9a3aa48721c2c66b27a90d868ff8671076a16a433086c485e30fa40fa838505e220bc419881924b60d842f2480585a6201245bc62b0c6a1df23b6c2d30c850cfe19f834d186d1c5e27880928e2b13ecac8471187da163c21085b7167d1b66b00911e8d9f163c90e83870c4e058446188c7246e496c0c281130bd119f620386bf262916de2d8913c83a316dc0e8466b85ee4eaa323c6bf05c23fa2313d21d070e4ce22dac5b50c4e3f8c1478e428c4f0a2c1468e6a8b6b39d47fb828921e115466a6848e83a316d49c8403383a200ca10bc1d703ba3b0a099c58f23cd03361f889948107020c94983b50762033418787af0a5237e43578133042d0ae632390ad1f9a0d1486341498762052210bc67d2546189c5c240cd81060c3c75c80cd0f5e14bc3358c3905721abc2dc8df90ce6154448d82168d971b2c194876c8d9742ec19f8ed88cdf3c047a195b923823e2c1a78ec08c8f19bc7ee833921b11196a9c84650f351906026863d272902ce059908d19e63982092c443024902ce059904f050639622a8c6471aca587c09a45318a621544138827d1e291546777826b1dd914c677a8f1904d23ca228ed5310a3a5694846451da4fa09ac7de44e98882110c27480928107020c6e9836b08251026053826306cb12ac3cb42b9861e1ebc29486af213e1c54a1092a683fb098405881b483df220caad879682671c543208716824b110449f809281ff32bc61b40c7925e54cc1fe8b78816709b41358e70815b173ca27933481331b2c04c80ad04da1b3a056c09920920a0c72b4099850a0a1c1378e508107020c04c830f0f5e10dc1d285510d621e6c0f79535018e04ba04cc0b3061e1ebc21b83a50752374c1b2808308120f7c1338551061e099c04c87af086e0dec2988133015a049407f8be507b2096471682b9200504960fe812528362b820fed41b16a504966d78147091502b65e88bd515be398c5a740839ba602b4133808303c61abc40d40ff97ca2b9c5ac8bd107b206843c2815f04b20f449a981c48107102418787af0aa222dc07f851d024a30e40419192824b18ac31893fa81ff34f48c995390c5622dc3888717024a094c0fd81fd01fe241436c48b7a81e463c8ce871127f617e42fd86d8815b374c204830f0f5e02cc45b86b1293a1e6c1d280ad03de54d400380c727d603fa45bc0b30f5e4a4c2a8c3a5116d02ce6e9830f0f5e02cc9498365074a) (q (ReplayFast.packedGroup 6 0x51d464e45c181b64b64456886f224633d2256c58d19aa156c66e886f24424b6425688df179a0f7c3e3937118e61e0c3ae8723178d12b61048868851b33546378741051a12b473194ff2a3912b651a8a43080e329c9df428d8e8216346ba8cd518de06ec0e58ccf176e07ac2eb828d154a034c35c95ed2a1213cc4b9428d8bae14d43a0858d051a2a040d083ff258e1e14a8488c10b8213cc25693b4851b175c3a0858d0182101c35f93bf283a230c279850109f620b4651828d156a034c6c4428d8f8e01f446a828c9947163432a887c961b328ca5b87b121523e4c58695791146324a6cbd52d1615363666a8c6f01b627b44568cef19f2533ca5b87b1215233a459095791145362635c936a9b0f1d04a868d8587be237a6bbc7b1224135d60dd8d738826237a653c8c724b6034c35c8d0f2bda25cc65381ea9acf00c467e451ba25e16fc28d4d658b4624bc9034d5f82be48524d9c459136531a62838c68995b32b490b48df99aa237a6adccd510b610da6abd0171bb6088c7cc46b381a6511c35989729a830dd48e0825a9a7f199c9624d3daaae3b7a497c07b125d31ae1fc83fd18d534de1068dd080c335e46bb806086ff3fec86b82231c2d0d6e1bf835a9a6701f45d04d2982be44dc2244133829a04ca66accd500ce343e35c80d3274e57b40dc854d2665335635c80d3224257b40dc842f19a933ce8ee8cdc99e34ccc8d18ec299ab4cccb1182ae999f033c665c15503711ab62fd81e70d5932b60ab8459195901e62918078995b35fc8a64321a38234a41904ca789e64b721fbc7850e920fda5eec3b5074e2f725f4cbe9076a2b825e4c209194d087e5e4821f1b5a08a477d4b55a1322d52371cbb116f22ecc35f86e29957541c2244221ab5e21ca10fcbc90442087c6dd484d909a0dca2cfc7230eb90dce0b0859f24de0dca429cf631b5e3c0488b8852994f1964ae941d183a221ca63ed2d918f9327e22a8c2699374f3c57d4c9986ba302233ec67d18113256363941c905320a4a024b01ac462c040c949b993724342644c2f516b915e6ae393850af13206303860d0da213a2634c6bf2839027604e87a281bf037c6344c77875e1d3c9824c7589fa3432637c7af2a9931b628e84091f3931a627e86c706ad254663484fb12a131a659e8501166129763b895e28d5b1ab4a1f411da8660472506cc2d0a8230aa3f6ca0d17151b8e1cd87ec81731b8c05c4a21882a2972334c669243d1b3e1f686ce8bab14f42ea46dd8c321b72031c17500c5047e08f8a208a2b1e1c28a481981ce0c2c0024637887e18da229d28f08a519a629388188c830874320421b8f4e19a2100c21b0401228e0bb88a291170f544454c679832306e8f08c068163427c441825f04ba353405884cf0bf60024360845e92eb0fcc60d47c9804a3da2166c2590f0a0f8c16986bf23c223044628825101a1f24166819f12e919e61f9867898cb4a749974a2f904e0c746418a2e91db30f44768b6e98c328cc4c88ae898a737345744c3b84ce1c9a5bac3e716e9309636392d728a5252e133894a9837108c33cc82f0cf245c491085b30b6247aa60ac74107fa15d42d98624929724640124847833e211a091c167199e048c4a54c138b6616c441187c892c7099c4b14bf385d62ada54bc3e5152d107606e841c97e31e144ce4bd7ab6e293a5eac395227516462c880dd1e15250e1f3894287df1d041f74a8ba9c251b4545481fa94210321e8c78507a120460b583ab032d001e0d18007002e2042003c1a310222c5c003801500a61a3a3f6c5950e821fb4395881e97a70c744134bcb979628e25e8c5a320d52f2e1cd8ab292ef427c13084cf0bf625da5e4cdb11e5e089c7774bb9982a2aca5bac3ff16e92e2e3ed8a50941b0fcc5064b89a26a1032428c85115592e1e3638b3c970b0e6c6f64b7587fa2dd25c0c5af21992dfe96594a296ef56dc51b4b4f85a628d259fccbf0ada17ba597cf490bdd2c9e96c882f13210b160128dbc852f0a5c44141a9858a06a2226c02d08992c7e08f95fc8bab06942ea414382860c820d4d0eb1c0e1214871416d82da06a258ec1a3081d266e220844313352c5e00893c08f2b538c3ca4b15801a007c0ad4b139fbe41041398e64961f53d4715486b81860a369038b6282170a347384109821604246f446e784ce0982343c6190dce1a1c4354109821242123ffc1910ffe1b9a583c80125d5016602a8058960300e4a9a4895809a225257ec8130f2d2b9e6da8e2b021e3d62571c1ff0bc257e256fd039219609d47e74ac9a03a411416190ec958f2ab48e34ac18626032418c4abf957e3a048084abf9582083c55f8fce9583372c1068dfa85933f9c13a904a858b0b2487284871c090b0616282c0859312042418e08858b0b1474882bf1d2d0b1616482c520052aee6e58e0b04ea377209ec13d0312056a160cea520320b048204a69807a3332115cfe31b9608ac7e7489ba0823f7c13a90da8fcf4b340dc46ef8a6e1f9a084c1091d310b6e377889b2bae0b6c55846ef94d21bbc5f94aad8bba48e2347c8bf2281042e3478e070216369a545c16f06ed2a1e01f8047099d29fe76289f887ef058c1fb4895804e01c2446c1a502b51f5e34282ca8f7f044c7ac469d850243c2347c113020e3aa2158c68f10fd062e0c58b62817704a418a40b9890e197a000c619111a) (ReplayFast.packedGroup 6 0xed40a181550d8a1eac1908465058e308a0a1c3b5238648140b281430f560d1a3f1c0d110d51f7e57b8c310bc200141c987df0fc62bdc40cc3e70f0a0f544ce8147029a4c2404847e38fbe1e141d78f530a260f543d3855f18b51f7eadb8c5c8ef72bdca0a8c308c5f53b43f18b2a848f2bdc3178c310752024428983ff0f0a10543d5843718522f0462d94b9103229e41cb82468c5f2bdc3179403000918be3a7898713120e4c1538c5b09b6144a24ec43f0f5618bc24e46b7930e1dec1f78c5b189e1a7e3d786688b7b036c28945738b6616c41e743fb9446268c985809087c741dc1adc6b70b79037e27e83f101be16c42d7883f0aba43320ffc459235e46aa0fac0eb251106568ba869f29850246048803b18a9048e905913481230fec5b48c2f01220dac0f5409181222bd41fd8b69024600142f080e31841048e09183e31821048e0488af50b1e048c41788332442496c9a285e90bca311427e85b1189a32c42a0412387aa430c608409187f62da45dd929502ce03541ef81f5000a0d6c0f58573188a024462684fd02460654210842306f64b444ad419583ea0f540024123905e20cc425925b28c502462d3835b03d60fec5b48167252a2eec4c2898324f203c46089207032e0654091809106c6039c18881ff263a30822b9c1f5000a0d6c0f583fb16d24a541ef8bbb01aa26144c193450a0621ec41a87df0ae6313493c80f11822481c2929605178a10922b9c35b03d607d4002934510de488442583fb16d22eec06a83c718210d6e1fd8b69130a260cacf41f587f62da494a83df02ce178433a8c21265e0c7c46188c5103a213c2b98c45115a039c0fa835a915b019c9684573930626141fd8b6906d607ac33a8bbb1282334462643fb87f630840188c2e87f722b462c874f037630bc48a83fb0d8a001433c83d5104e108418e83911906039a1fdcc2f0f0a06ec48a88ad18b22bd48b193ef118e21bc3d086bb07f61e9c62b8573089e150462243fb95ea057c3c2898318220fec04b8c570cd23132456c93703d64f7461093af1cc657bc57a88ad000a578407387c7188a4d1443792d9182122b64568c2e926f24dc04748ad8e820ffc96388c724b622b449b81ea915b0ffca4f855b115a4d146268c5701aa31142579298926f06ec617952d15ea245496388c3103a020c5098c57184257742dc8c4480f3032c03c48eb8c46305a46fc28504de411c82687592071235645c826b050a418a448c0d31a112016448880501cd233685c88cd1ffe09e47d548cd84e20a2c83140bf817e4622436cda31c8e089c73b485b90b60a2c1448e3290b738841478efc902738dc72782251ca91ee616b86bf04b247841fe92d68163556c058475d99362b42387cd3b182d1b8e371827d05163cc2371ceef050a3bf21a1c34312ae21d2365c02511d515467138e2b04fa38821bcc4510a42128a1b8c55112350d9ea7a942d161d0c0e0b5837906e1031e063830301925844aaf80c100f21ae468784cf23220d9a353c82d0c511526280870e86cf1a9c157407986ce01e2256c43f24d2024a22dd5b9253e0c8a1b6cb8716150a7606986b927522214a2388130f361e1c317829c80170d1c3dc800b29090d1e1a386cb1a790bf6a968aa485c7233466e428da7ba359a063c2fd051a335425680c70eba0b8c5d98b490bc2335c0718cfa85c752dcb038bb2818f12b41468cd518de031c6bb96071761031e66a875d051a116c25696070a9233546378d7316f2031c5c982e30d7e1dec3c28ba111be216c56b85950dc638a41cd8bab20f64c3c4dc8d790b321b5419a846b06da419a2a4d6070a92030466a88df296e0f7c4a2894716f238943bd8d33240d1d7e49b81b3034a24d44078b528e1f1d042c693f10b62469a256d60708b60a3466a8c6f095a2df45da870f10de48848f08b968e1f141c96e8d0f175d12b666a8c6f0e8235cc2568b7b172a034c35c8d0f2bda4e3c4b98bad118e13ccadf44ad8a92237c1ef84ad16e61c3c56944ad8e8212b49df88c724b6447c6878ad48b83142c4de44ad8e8216342eb8d8518d1116e14684ad2c0e116a256d607051a33546378a591496293c65391e088b735dc52b428d851a0bf63d58d5a851b3354637828d095a1d7c586845b1a6255cca5b87b11f260bf45a588a31a49116e25680db080e0b8c35f95ed0b82067c12b845a8ebf1d7c67e8c3d0bae343c697475f8a0e156c63e886f25ba343c67b44ad851a35d466a84ad159a1d7642d9572895b2a9c66a8c6f159e2a341fd854914890a366ba8cd518de1d042a4875d051a31eca7f8b0a851b1d7414684ad0e8257b40cf8d8c8ebb35d414685490e821d746bb8b0929fe31e23aec4ad0e82101c9df88c5101a1d7c12b85c181a61ae40dc94dd05560ab43cc82fd2c4515265db80c101a61ae42a494dd0f322dc41324549999e034c35c93a729ba0aac15687990c665212256c28d19aa31bc2a484ad1aee2b2a2a4cd77151112b60dd8d75051a12b43a084071aee4efc52088c101a61ae468793a70b2a451c0dc94dd0f3207ac22281470e461522256ccd518de072ca5b8ccf176e23c406986b92bda4e9ca6e8799229a01f4436428d9aea3354637828d095a17043ae8d9718f51d763a080db080e22b47318b208b8316342ad8cdd10de488496c8d8715fd12b63a08cd518de2edc25685c118f6)))) (q (q (ReplayFast.packedGroup 6 0x21bc61e867d186507ce01d85830bae01e400285e510e620b461e8c3503571d04922417d8b06175c2f2887b106a0bdc074838482871de456841238286048a0b2c0e712b6404a0a1c03b0b06175c2f28873246e01e40028393029a520454988bb02fa30d4537872300d624149d841238076160c2eb85e510f620d403c800514662ba41f88525132203a69eb8424813b160c2eb85e510e6022691b8a2280f3050c04480790076160c2eb809d14e6179443792d9181902760a18079013a2bc409180e8813b01e40a1897b12fa02741d38165028e48ca0b2c143013a01e40d58c4b02ca44d20d5c143011201e401d8d611855059603c81430106312404e803b0116039c4b386c51895050e04e8143074e05ac3e3914b03e60d0c01d414381d2048c044803b0bae30f45764123811200ec2eb921110e648dc0a6844901e74f5c3f440e9807603a43a093a501d2022401d8d6115d903a6044803b0bae0bd2044c09d0bc201e401d85830bae2d940748a4901e62db428385e310e2451c0448ad10076175c2c185e310e648dca40814d22922dbc4828723230a039a044c5e10076160c2eb83a702d6169c0a1914b032e2dbc0448147024503ce04e85e100f22d949798b6f0e8200ec0798871228e050c9d28ad0828700ec1d3816b0b4e1c2c0cb40e9813a17840a188c1118e451c92d803b25ba160c2eb808316da13ec0748b66828702742f0808324962db2079d12300750276079809d0286020c1de41438076160c2eb85350e92050c0418c33265e0fe44638cd3038a06aa0a1c0790076160c2eb81650bc621bc910932f186630ac187852f0285059603c803b0bae14d42798083189230cc628932f08d623040b281ab86d62db20b2c7850e9206aa0a1c03b12e225bc6158c2d1a5a2d845e18aed01963ae204ec0790076050c3a4816514de084c75e8a0d0d760272109c7490076160c2eb84fd1812100c64a416582ca050a0e2d1e302c606840e284d5108506ae0b181a12b7a1e920b2c9690075048e0918546828700ec60c91230f0a01e460e886f2442301c1fe94530f42307c35d854081e700ec2c185d701e630640a18a6d0a0e178c43792211835050e079814306d62d7a0a1c03b0bae0592079c0f312de25c401d85830bae050c53785070bc621bc91091ef26562d849ac8ccd006e05c20a1c079185625bc4b8803b06d62d845e18aed1be6051c2488c350f560ed4ac340f38e9201e401d85830bae4cbc1fc88c1118e334c8a3925b23c613cc28384fb01e60dac0a1809312fe2d9c065928d242256d40d281a715e6035495b8130828700ec2c185d701d3032c07440f3a65e231c8f188d711b229d4539914301aa56d45248ccd01e603c490380e3146503a60dc80e924d101e60a1803b0bae01e424b886f2442319c8f7932f1811050e2f0803b0bae01e424b886f02862d7403c803b0bae125c43785e129de050e91091e10d7e0d7498a8b608153365438c95e280f301e404180a90e8200ec9d281ab01521d5c0a1803b0bae1d720d5c1430076160c2eb81a3247606ac5198aeb0a06178c4379221265e2bb20d5c0a90e824e9401d40a988ee01e40a181ab01521ed410980e70136091c51992e91b81091e9988dc0815306ac0a1803b0bae29f457d850300d602a44399237048e2dbc17acc3d1869091e0d1923b115e309a0d5c08300f10596980803a828701e404181430076175c0b2929110de4b64475803b0a061ed47bf81ab0a1e303a0d5c1bb09a657ea0b2c143037606ac0b28a750076175c3a08cbd14d506ae26c8a7c82cb235c34f41438076175c0a18165034648ec5dd867506d6235c46c8a6d14de1d249978cbd118629d4416927901e218a490391f114f905960418a488287050c0b284d916dd05960a1803b0bae160c28185e302ca2d7c353887282cb050c01d85d70a0600ec5b0836119122dba0a1c03b0bae160c28185e310e620b443792211096068c91d8bbb0cea25040a1896b12da307c60c927901e20bd490391f1184d050e314932f186a25bc61687b50cd1048e1da87230f561b142328d4080f300ec2c185d7186601e45b68c65064d01e66198c3d007700ec03c40f78726001203cc12315ee01e40b28c2280f3048c0a18b6b0ef600141238c5d0246050c5b5877b000a03dc53c8c3115ee16544c3808318b656ecaee8655188e039c1848078828703dc1b58a78824703dc53c89871312567c5b580f714f2261c4c481ab02ae02441a3812318ba023c9058c31107a2c6c62d8c230b7257746234123835603dc53c89871312048c0d580f714f2261c4c4920b184616a461881432ba20014205888a868f03dc0658a78835703dc8298a7881ef30c40d58c2301ee0014163c78507aa4bda0d5cc3101ee00141638b6b2b6e03dc0028c31068e31741ea874f238644d40a781550b520f9c3c28987131206ac2898c4f28a62314464884f106a250422594d5188d0d1e07b80050ef61f7c5b542c79862274c07b800518621dec0dd81010e9e0f54517899281ef03dc57b8c31058e17845b594ff048e1d0462e42c7984603dc57b816581c630c207bcc31130e26240b28b6b034633642f08bbb0122308c99788c3105a18a462e8ccd01ee490c0da416582863174618816518462edc04883ff258e1d04461882d254a0e6407387c7188e1adc2894165986216f442b41439862) (ReplayFast.packedGroup 6 0x11f421e40f780761d0403c809115f24d249358af081df1d0401d858d00f202440ab814700ca552461b80ef195d00ce3a0803b0b1a01e4048807702ae051c03280551ec61ebc07b80332a9230dc5198cf315f100ce03b807901223d842a68f5708f63bd40ab8fb9006503de39180f706f61d6443a92a91eb503de03289c5080e188a076c679197501de03c809100ee2d3406cd1510aaa1ddc0dc40978cf2354a03bc079012206cc0dc81a522f63e9c9994065800e01e4048806515a24acc0ab892900ee2dbc3998b612b6e00145db836e80ef01e4048800700ca4f6c5684065800e01545248079012200ec0328b6500d6140c9a28873244e48dc03b84dd16dd01de1cd806280cb001c03c809100ca51845b7406580f2024401d858f07360194aca8873105a30dc391926a80cb01e40488599000e0154524892b125a00ec279850709fa2db45b38bbd08a24d34a26918b096a2d7c28c89b280c7163c0358503268a21cc4169227246e05e461b405580aa414a02dc3930915015603c809102ae001c032807700aa24b4495928902ea2d7c0718b6080ab01e4048815700ca01dc2b688fd02ba051c01d8097095a4a240ba805b00aa3524031848a812f01e404881dd12de35bc977854d2366263203bc00700f20244568890312024a240ba80ec80cb048c07b80790122055c01d806500ee0dec04b8aeb27ba122457d831d0b3623f46b787710e62214a04bc37b0076025c57d83a9000a19e421083d515d9025e1bd803b011e17dc1d280e70106195457c407780f2024406c815700ca240c9448011024603dc04b80771ea63d147418f47026a2bac0bf8afb011e10b4574825d1e4e0acc78b417f9ea6353c03c809102ae14dc2cd874f11fa45bcab188751b662bc42a6876f0e7104d603c809102ae00ec9ee848915f60cc42cd88fd1de501de03c809102ae0194091807701db2bac0188aec80ef01e404880d902ae019448192890022048c04b815302b205fc57d8fb9011e039c184807703f603b45748437026a519c73f417f80f202440b2c59b11fa1cdc43a4065824603dc06c809700f202440a3803b0b1e057c2458d6922c6455c0bf88c700ca1e8435d87172512018e1bd803b1cc6057c5e1858f00f202441c98397000a039c1848437026a13cc2f4886f22e206fc2d9816511fa15a42cd8063193d059643a956104aa1dbc613412381b2048a0a1cd6f06c6234c77b4123800e01e4048803b0ae2484c5b28b6116da474c22740d9800e24ac06c83ff12dd025e04b80f7800e433c00383ff193103be00393ad15a1025e03c809102a605640ab803b01b203dc04b890315d2302c579818f09ea15c4578409781ee01e4048815902a6051c01d848b1786057c6b480ef12da301c04b8c0b183d03de03c809102b2054c06a8007007624b45ae8c0b16ce1b1c2b88b6508c613d443b85b106ad03be01d858f00f202440ac815301aa3e6c7318d6922c645c4463886f0f4217a435d84f309d2302c387940301ed036603c809102ae051c003803b120224ac5e18e6322ae11244b5898d06f61d3ca70400786d603640028007024603bc03c8091120624045748aed2b6e0f543c28afb0abe1d3c1538af8824703640028007081a4a5457582c715d903660038079012200ec66c85e114662bac3a48ebd15da2ba49c7831f118e036492d934515e21664228870711fa3cf47a18ef1085600cc1048878800f050c2f0803b0b1e01e40488123000e29bc6048c1905c61d241c08ebd186633343d7858b1ec6051c1b98c34800f050c2f08165024600ec2c781770f0a038c5368c0707fa1b6419381d1183a001c03593451b8221bc3da9221258e309a0e8c079012214dc2cc845903a221bc91094530f3e1e8460f873f0d7611ac42841d180f2024401d85e909fa307c35785c082cb25b40718970828700140a183a1000a00ec32295ef084a56dc53785251811050e0a18c3500f2024401d91b3261211140a38a6f03a211446154143800a17740a181650009074628181d1268905961c9881882870f9c3c28079012200ec1c98a7d131a263c36783d51e96309c90784f30a061cfcac98c4a824725bc071896a81df01e466c809080f303bc0a1816500f20dac53e407981de059403c8005024600ec891887b106a305c1ea899082cb048c03c80051aaa00ea0a1c079000a048c077803b0bae23b2091c0ef007630d4091948115d9048e0778c3503e62d840d18079000a00ec2c1925707be32bc0d540ef80f2001401d85830bae1794437887110f6208c9109147106a03bc3c283e70f3e1e8439f87470e8a048c2d4814302ce0f54549842306f60e44902819b01ce051c45d85450e461cb41a2832f08761df41e58d6d046e075415a86890f263baa0a1c079000a07cc01d85830bae17944379221265e0f9c496892b16be05ac549839101ce12349338b6d02fa2922091c0ef03e601e4002803b028600ec2c185d70bca01e4002887b106a1de41ea836b18c103be01d85830bae17944379221109607cc03c800516c2068c0b28aed24c230640b981c9181203541e38c2d01de048a0b2c1f316c2068c4b789710076160c2eb85e510f620d403c800524ae0f7c1b58a6f02fa30cc246816483e701e4002803b0b06175c61e85e508aa21cc91b81f31832084c3d383fb15da470c4ab866a842700ec2c185d70bca)) (q (ReplayFast.packedGroup 6 0x760ab800f0b1a42544559147028e50144549221265e1d0c0a78155003a2eec33a89d52802100c9b38cec803b163484a88a924424cbc5c8400f8a4e12b400781ca802f13141b3400f80a203e42c680f700ca10fc8b68093001e2734488839b01c626dc0b9951911ce018c08d89eb08f21b642cc864f231627e2007c065087e45b403c8093001e18340108441003a181c2ff8017018e00142f093592686464c09282070ac6048c36880950cee12fc48d88cd085e094418a40f981ee019421f916d01f2047448f89db022e27d207cc065087e45b402880f9123e276ca96894681f31edc03240f780ca03dc07c87b713b50476032843f0b2e11fca5f40f9ab6e014207bc0512b6e03dc20a805111c6023c1d140f7882a0144049843f020203e4391811d074204d40b089d10ac603dc28589df062e0bdc0ae416180a203e4391811d0742163483a413580a24d1411085f4823b019421f916d023a014207cc065087e45b402880f9023b56dc48640f980ca10fc2aa81472aba01441d080f92b6e274207cd34500d61aa2028c06500f210fc0288a2b0b2e52fc07c89fd22da11fc4f18927282a253a028c06500f2024c2ed843f0042185400e916d13c6249c2c7811d13fa0f541c9941500a2253c4e4948d02e61e0ca8c83e7241e23e47a5873f0a0607fc505411d80f2019421f916d124e163c4f18785026a27242f0894f07fe4fbc8b1886f118e17a408e87a0826b01e4032843f22da038c493411d89e61aec27440f9a152019205bc759214101de286895280cb12b403b812500ca07ac03c88f911c606ec05b92c7118620b42c38741012610fc2b188f5024623a4329887c816f0f9c1fc877f11cd019607b948d01260194295850d0f1a17ca032c43f0126158c03c8123002e008400e800f2686001403289db144e375c50382ef0a0a02dc3dd8134816f276c03c8a2b0bc2046c635919680cb10fc049856302464d6400b8021003a003c9a1800500f2176c30686110882181c05b85e1064a081c368855300ca12fc077811d0b56563c0e380f8823b52343c5861100421784192800f0bfe4a548c9842d0856187a077cb23119902de002843f0126158c07780790f764d6405b8017004200740079343023a04d600280ef02360c5ca9241238126183430386d10a81047621f80930ac601e44f189d713be1d042eb85070bce15e406a914313a101e6256852700f103de35c80f6823305344d3407980f21ae403c80f781a64a3a03cca7b0246001407780790126110408e80f7016e131425f899b05f61aec06a83170232058409a88f282c301e409180ef016e0bec4cd80d5023205940b089da82cb01e409180ef016e0bec4cd80d5023205744ef816187ae250a0aec5071e590466473891113f204644fa413581de07ac46888e30bae16241f383d7156d0476091811d062e003c010801d002e4d0c04c411d94f6048c00280ef00f2024c05b852b0b8a142c09a815d07ae24344ed89d111c6275c08e912282bb239c48889f913ea27ac08e911e826b003c00b8021003a4d0c5018004824710fc04980f70ac6048c2628c8082471eac21f91b300f20084a5483c481ef01e421f91b3255e06e203cc00f0c1a17fc03c80f7018e00148c987ab03fa50f207bc0930bb648fc25c80790126110c3068441003a181c00b80f508d2099427886d10dfa1bd404cc09905560012077ca7f05de0bb447340e791aa22e4818827921450246194832f1ec101e603c84410b52024c2ed853900ee059c2bf87690ed6184404985db247e0084192800f0bfe034c8c9837480f3024c007860d0882007430385ff00f2149c36884bf01a609740029193123501e6306887f0882024c00786070bfe01e436884bf01a600148c988cc80f3024c28784e90dee171203bc0930396143c234406582361a04063800505aa0b5c47a4025804a3d7478c826d1e51016e15682050009015602a8b7307e631c202ac40707e22e32028c3e1063e108441788331046496c2b985e4807706e46bf87e28067041c0899454800f05849bb4005800a00cc03c8091280600ec002803300ca001c028837b076a0ecc5758e2301ce3104629405180f202440b280328077001403c80910066019402a803b17860144a018a6c80a3019401d8bc302be00cc03c809100a2016c07383970bea518460e405b80ca00ec5e1896b000a00cc03c8091076612748d94051800a01e40489403006500160198065007600141f9805122ae0fea028c00500b61c8c028890100aa28cc03283f3007619e403c80910066166c47e858b10ea2be41bd843880b701e4048805100aa28cc032803b00661cdc7c587a715f2156c5764051806601e49ed8090806701e4048807702ae00cc57d805b072e039c02880050076163c02a8a7d00ca30d42ad8d5f18be01ac3398c4a80b7019403c809100ee055c0198afb028e00ec5d48c3480a301e4048807702ae00cc57d814700ca00ec1f9805a806701e4048807702ae019402a803b00660014afb8395146657a43114033806600ec032858d00f2024403b815902ae0154028839b067a28cc09187af15f2337443792d90c45014620a8079012205640ab814700ca00ec07787230696014407b87af0247119478040518e8216340af8d592a5a137c91b87cb07ba16cc2d68873116a218c4158d292b2a1d9431d805109aa) (q (ReplayFast.packedGroup 6 0x448c43891470151063e0ba87a70e6e063a0e5c3e507aa01940ba86790396076c0eb8421084a0f5c1678467000907fe18f840b218105d60ba8065002e177c1ea81cb03ae07746b78f450ece192a0e5c1d703ba1d6a0bac17500ca277449a867907e6072c0f9c3950726278448594a106fa26c20e5c425084e0b3c17b80050306032447041758396019400b81f3136205d425c890a82eb0fb43a485df0e22219c1ed819f02e907ce0e589dd00ca07cc2d881ff12160e4c2c785e5132a21ec1f882e125b507fe03285df002e184c30081fe83e7072c4ee80650bbe005c309860103e6242c0ffccd929421cf43dd818e83e70e4c4ca83f105c21afc2be41cb802e56dc0f9837b06fa0e4c0ff81cb00ca177c00b861303ae18040ee87bb19b21cf415c41ff83b20774492890902e6331a0f9d5b707aa01943c283e703fe4bdc210920f03e620bc4198559145a271c910925b19ba05cc46588f72a3228520f9c3e70f0a0f549158421241e20c441985610ab248dc92d81f32612051c0c08921089e518448941f383e6287a0ffc3d519b207fc5498a1e83ff33641f38785245607ce2af89a08397528425c419faa7600120c7c1d703ba36520bcc157169903d612c83d7209d036e442800480cb005c0e58179031e067c032800d08222b944cc893903b6075c00d81d903ba005447280f501b60b0474783311d390756448800483a34c244f741cb82f2063c0cf8065059e072c0ea88fb28be1ea40e841d5859e075c0ee8177126a06c44a687a92bc6365439b8b1483a325340d889348397063c0cf8179059e072c0e894f103aa45544f041d1859e1eb4a2f92831216233c1ea81a11aba06c448489250f660e2c47f841d122d072e0cf8179059e072c0ea94f103a227820eac39307aa2a5a0e8c39303ae07742128125028e3b0c52e8ed08397063c8fe819f031e05e416781cb12a624940d8890a8397063c0cf8179059e00340e58ae511ee06c447041cb831e072c49093570a1a245a0e5c61303ae18040ee8d6f038f2d340ab873c83630f545bf406583ae007c00681dd199a068c0d888b1039601941e281c706ea254c94a83ab0e1a46d20e5d1750b2e007c0068ccd1162068c9ac85d903961b043c584c324b9072e8ba84bb26b1071e00f81a3002e12e41e241b1a6b204840958b2e833f005c0cf89cb07fa26620cfc3f107ce26520c7c01713e6063c1f889a4831f005c4f9818f02f20b3c0d881c7033e0fa420f419f802e27cc0bc82cf033e071e1ea89d8833f06c40c7841f105e48840cf41b18f0a27620cfc18f26e228a43e0891d133a051c0a693091435063e1be818f137d05e60bc81db03ae067c0b2801713e6060c0d689d907aa072c3c881b1038e001416989a4838f076c0eb81c68397076c0eb851d211a00140e3c4671a6a289417b88f0837f159c2f7417983ae076c0b28183033e06b40bc81ae8363075c0ee90691f620ce484541af83ae07746b7419f83ae076c0b2819f0f22085a0cfc1d703ba578a0c7c395072628a4a50891c8307076c0eb955f142e00120bcc01f001a06cc3c888b082cb0aa448d800480cb184c30091fd0e79005e00b81db03ae07740bc82cf085a10a40b28065067a0ca47e64179818e00140ed81d7123614740eb81dd085605fa0bac8e113b2141c4ee4165818e00140ed81d703ba3fac85d904f0a3a0cac13484291371005e00b86af0f5e031c00281db03ae233200bc0c7000a075c00d816502ea063c13b827904e205e419a83290306276400b88e101961c9c723842f1c79060e30981d7003e003430081dd0f6247cc85488b10305005e4ee80c7000a076c0eb8507033e005c063800503b6075c48d88cd085e3f5a0cfcff11fe61e447fa417993ba031c00281db03ae077471d8fc7098a032c42c8fc502f223820c7c9dd0c1e076c0eb860903ba1b444ca86bf1f520cc481b417583b6277430786090da226540ba86bf209505e628389d882eb277430781d90c121b444ca86bf21ba0afc8104165818e00140ed81d703ba0f640b2817502f23f0413a83c30fb210bc0bfc79106e905e60ba80c7000a0f640eb83c910ba10bc8704175818e00141ec81db03ae07748198fa1065640e421787d882cb031c00283d903b6075c0ee891b02ca40cc7d08339209a1e4421a416583b6075c0b283c91f6609a47ef416583ae077458841618196285a0aed0a902b90306060800482bb003c8dc856d10b2068c9ac9141078a22942868012826b03240024125906248dc417922122e24cfc0d792fe82472d14002411da81e460401f809882371eac42f4117912e4664ab340f9801e169c04693b681ef069c2734095801e16a4a528955032648c40d84093801e06d40dc8155229901e612992a90499019606380051fba26e4138903e80c74cbc460882507f2031c00283d9063e01441e5819f04b2201a028c3d9158900863d79496803b00848b68021003a163484a88a924424cbc459925b1156451c1a9800f018e06e466681b3126a0c845c881a7034a4b7440784f301a217445c8918119e202a43c884c8804300742c690951152488499788ab228e11142a18021199a2e42010c00f018e454400e858d212a22a4910932f070600141a987570a6e167439d92b10e6633640dc81b3064624d4af180410b8e174c0d38ed1195a1ebc2bb875f085e562c5ca865505d1) (ReplayFast.packedGroup 6 0x5ba102c00f08c1080600793b283ff003c94441f7801e3b3a0f9c00f16c50786007889e83bb003c99a41c3801e482a0c5c00f256d052600792068263003c8f2412d801e453207cc00f0d49038600786168047003c01140b7837250448a893a681170dec1679572810702dc007808307620c24218808b2b9605247678412816f020c1d883090116052406380792b9607ec046c00f01ee481a041c00f001a03dc04185a9076a255490380948107031c3fe9181296e00340948083011a30046028343010602340bb80c7000a0e9c5ee8be906420382041c00f016e0034094808d296e03dc3fe80830b7237cc07c8bd917b6051c1bd872b07a5020ea5b812d001a04a4041808d018e00140988bff17fa2fdcaa88bcf0a0237ba098d4b7011a04b40418131180635845f34131a96e0234096813117f235845f04131a96e023409681312bba2f92098c72b0bae4262096c0b7001a04a4041808d28ae042c5ab8b5b16b22d442eb872b0b722d5205bd4b7001e04b4046800d016e567c5ac412d811a003409480b7296e2ff458d8be4816f00340948083011a02dc5ff810b16b62c6c5f3410b801e567a05bc3830e862b74007808d018e001400681290706567c5ab810b0cb602da094c00f1f69042e5ab8bf72aa210142a440b7801e0034ae2808d1be6051c2488be28153426c05b9078814b37147c682191f3d0236063808d01520ed42d481930412092c05280830f56042a08ec28b023a37fc1068dd8823b088c1079014814b22dc05240a9823a02a44dd80cb015202340418209018e00144f8810b025a078411540a9819604c4094808d023a020c0638005031602a421781c307b22f24675865719f9070e04685230491062e10480c70fcd02a643680a900360a2414b8faa8263023408e80830412031c002867b0cfe032c09680a90036148c09881e128b23eaa096c083041255bc08e80c70cf60014096825f040904b608e842f018e19ec3c888748253047410480c7000a04a4096818b284e3fea0c5c1df05164174888868d10fd04b6046811d0412031c002842f13e204b4138828b0316088c86a82632075062e70a82631bc504b608e842f018e08244f88efa825308240638005025210bc4f885b503ba09dc14482971f4904a606380051cee0a3c1449111281e3fea046c11d025207dc007811d025204b40e1808d0c6201d410881d90f0206d2046c1c30316023408e82090f56579a0eece6b1c8609c414b88128387031c002811d0252005c08e80c7282d062e08e8129018e00140c59417002d062e08e8631086604a406388830175042e104810b04020dfc0c58225044e380a0c5d2fb1fb904760e183b5010608240c5867f011a04740ee8523026d0476063811d038608240c5918f000a123c0538083076a55bc130418b823a08240638d39001e070c006821f00ea02040c5416182c23f8c34e908682c3058413e828b213505867fb82851f6d047610480c7023a058400241dda39a19fc23684c7098a52220e8c0c726d1070e10480c713e2070c21b8791018e00141ba92cf02c1071e69c811c8387031c1b88004835f031c40d8004831f2fbc76e8aae82f33ef483f832b20dd05d66c78d710656362a09dc72f14c9042e6ab81c3043234da066c0c700ca001205dc42d018e001405480ba8037006c7f58e47051e3ffa00dc01b021643ea00dc28b003502ee21682cf018e001472c8fab051252aa032cf631e0209c4792401b851239e200bc85b0c91005605d8192801b005c00d800d002a24e425c80170036003448789b501c6272a00fc6b10009005600d8017139600344da80cd13f6019400a89ef27b6243c1c0813a802b272c1ff81a1037626d418f81d703ba005400f840f0f0a0fdc7e183cf068a20a200fc015136a058c4e583ff03760c7c0ed81d703ba103c3a4943b067a0d2c718835e802b06ec4da89cb063e076c0eb81dd028e00541a4840b287500564e583ff037626d40eb81dd081e0cb41fb400d802e006c4e5801b002e03344fd94a1001a00540ba8c97002e006c06689fb03ae007c0ee92b51add05d6032801b002e03344fd94a1121e06ec09d837b08224e6209dc3ff034249cc09d814703a103360d7801b002e272c391801700360334487839b00ca16343a08c37115248849c78998819b005c00d875700ca05d406692b30e5627ba0bac61303ae18040ee81c6819b075c0ee92b313de081c45d40a99e0209cc71a401b803600141ed81db031e02a40bc89e100ca006c00283db019a190a00dc0a9003605dc0ba801703b6075c0ee846706020f0444c418f859e00920bcc065003602a41c983d503ae0764adb878507ce1c6c4ce84210b6620bc411922107a20f3c3d089ad066e0b0c7c840a9803605dc0ba81d703ba1e9c0c78b152bc5006e0ba8017003e003400d81dd002a02a40bc87a703e623eca50893512620f840ff41f382ea05e43d3806503ae084c0f9890b252a4f6ca5083df13aa19bc9ff922a84270f9c1ea8179034605d43d3801703ae007c0ee90e11b2a1cdc40f83c482f302a430981d70c0207740bc894d124a336439e8d6e82f3019405495b702f1072e95981ea82f30e5449a890b19b21d0456e89d48153072c05481d703ba05e448540a9839601940ba861303ae18040ee80a90e7a27544f0872b177e081e76b8f4081531e9c0eb81dd13aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12161c26723250a6614c8004853f0a7c00242a385460012069c0d30009033e067800485370a6c00242938526001214ac29500090b061338310856b099c18942af84ce0c5212ec3070009095e180800484a70abc00241e783ce0012112c26704b9082e17f800483ef2f1c00241c58d720012039c073173505769ce8737236613043cd406b80c647f403540c9844a13ba054d30903d501ae032806300d62ac45678aa52946230c41680a901d2310c0f540a995622a94a5188c723c6230c416874114861654a2092530e4629649ac81ab197207aa039c20b263501aeb01806280cb018c8f99603018e0014a5b87b11f2602a45678b4b1a4a01ac4518dc100e62c5cab982a904760192054c0632c0647cc3d890a910b207c47c994b701522a945908ce9172a2e142868cee8153018c8f987b1215221648dc81f109e61604a5b815d038a02a45a18ad90a1a547c59e88c1118a118c8a3884f2a8e16bc06441c580c60574b0191f30f6242a442c91b903e21604a5b8a4303d6296429a81c483e3031c00293590812131407741c58e82018c0af951f118614344d48860815302a4031415d8f623e4ca5b8b3701531d04a7f80a881930324391879b24fe13140da40c98a8e051c0d98cb3037102a642c87b11f2652dc8f99603001a057452c8bb517462e542868ba707de2dea031c063018e00145128cf907b202a410b8bb107fe068487087ab1a621d042ba8ca08153018c063800519f20f641ef80c91ec61eac2158d31258e230441280a90386095c1e583d1063e06841938bb0838710ac0638005035e285c6a282b50f1a1e44159825a8153031c00280b7018630e40688777257e18aca7587990152526c46f81170fc9032603180c7000a0e3467c406380c62d1c67c8d1307aa0f9c3c283932b6e2674698814d019234aa031c1c30376018a0e1ccf9141e344c67c81c32b6e34c20e1cd1319f20f541d781c318060e447a241c38e9e33e40fb8bb082f3099c8138d4d1106241c24740c9a612051c5f840639762018c689806100c64a542068cf9252a0f7c0b38d13019214440d88d31075e1d3c89a91ff0cd6470c0f8889702f21dcc1bb40c9944a042a031c32701922d1c0318cf881930c9c0718cf880a31ea43d5801d1a264f6c68880511562448c4e1886e80a31eac3d48d1327b634442eb85830a6a003400e825301920ef4202805119c1032600e87ab04a600340e1913480a306843a48051265e542400288c709e607140649611011a205c6864253a3862d1467083bd000a068402841f797a6320a00ec20b0f560074666806104a6344c00e800d177603540aa814f02ae07dc12f8d111562343427e89c111dd094e3d4820a849b2eec8e19135057205540a7805326b2097c938420b803a4a541ef8bbb00c2065468a89f719b234442c3872b19c2321c3dd82b90f0a33344a98741258e2ac40a38155029e13cc460825f228e34345c08546832b2eec94a80c70bc23364215842d001a33349ac805700a6017403c827301b2350200ec061173600743d88bb080af0344126401d80c22e6c3d58bb500ae0ef400e87230e56065202bc08314b22edc5d6820b00ae2e52105c1470bae1d0439583d31b72124c1cc84f30a0613f43278b5b17461a6c5d34057976e2eb42eb83a702d6020c52c8949032606e40078d7d1746015c28194b4832b4acc5d640e982ae0652030c415058205ac1298b7b07e20b0c3d493db0b520ebc3a7913523862ec45d6818d01d229644998d3516b64b34189880507220184208820a81d3175c2c184d7224621ec55b883501d10b0e1608253176a0e545bd83f1082a2e5420883d50362432416c83ab16b50b061298b7b077a0df43a48b951da64e3c1ea83f484a7105494a840d082a0ae45dd92950bba00341608ccd26b2254c2d18155029e028c272825f00462c7c02f854f07560da418c82db04a6360c6bd83d518f61b1c67742c1801a2eec0d187bb226a470c029849502910ae6006810a848f091c3be42b787ae264a15acd431a8d08fe50480a702c903663c880d8845f254c00281b30372069c0ca84c5141203660b28b7126d1019e11c8241047e08bc1048067074a0364133915122ee14fc15a842b05723d6c1bd89c50a7e36d415b9083200a11340268359160e20e215bc53f1eae113441c88011e120adc0e942b9a0d242bc8588df7201642cc22682b7127e20e206cc23900ce0e94133917704ce036415c826b050a11eca08911b254253749b49035066a418215cc2670572504488d92a129ba4da4a6842b984ce03620e3c267038d0ad61338465001200fc15480b2854f0a9c69842b3835a46ea156c0c703f90aae71382851c6501b651b8ae100da2c62154c18706c90a9e6978cfd28ea2ed214bc279205109ce063826da33e503ca139333036902a6054826d04f232144d5907084db40bc8128759205500ee3718f5d1dea0a04794400f801e00ea134c00f1ac907d600781f484c3003c656425f801e500212ac00f1515094e0078ac6849b003c435424b801e2ab2124c00f0d1d02b600780ac8437003c10d4247801e483211bc00f101d08ae00786a0844f003c9db4225801e302a111c00f117d0886007926c843f003c2bb4217801e531a042c00f0109084e00795928423003c56d420f801e11720b8c00f02e108360078774840f003ca79416f801e) (ReplayFast.packedGroup 6 0x2d2c59080d52b5900960318085004a2b62030c08515b201840318025964230f401885d7004a0ef2030cb3d0bbe44fc0358b3723fa021456c8087165a2d2c03085910779021659081a3010e2cb4490809500c601ac66693592c060d5c01e80c307ae0bac12481e3140202148134095834602541de81730392035458580250bae160c0438b2d07ce1e141ea80b12a322cf41b69453118a0c244068315079902c68ac8ab6812b021c1638b2c810f031c5908087169602541de83f92a160f644e24095810e17840308ad8810f1eac59080c707b22c2c0f7942a810b0964585406581a607144af4061804a018459680650bae30f4590406196960184a8f8b2080c3009429f9543118620b40d5402580222d0c0308011004a021400a8ad8810b018400889210bc205cc5968025148632fc0cf80eb245e0c541ef8221164206c45a540618022018c032806b02ba2cb40808b4b00c24f4c590915907be06c2030c06500c60044596815d16960e540358ad92bd22c2a012c01100c2009456c406180222c8400885e1165a05cc2ee83d52b6e2d2c3a786ef161619c406f8833167a496c2359345166d0096008800d16424fbc1ff886f293e4d1459e8b370a1612bc2358599277611448a184cb0946030c0298206802b00540dd80110b2600940308ce1164257dc1c9915719fa4c2c22440618022005401281bb0b26003403094150b1e057c6b4916315624bbc9f788c71a2a21bc3d093090e6e17a435d815302b249ac27980c9033901860088015004a06ec2c9800d165a290c1ea86790c4256dc413842109e62d2c18e837b26121d3ca30815928e625442bd84b702dd0096012806128ea2d0a030d41528ea3442012cce119ea02745904015802200540128cf51642175c0a68cab01e6021a012c0c707b206ec2ef80110fd230f415385d72a5a2d0a00ed475154900560089403002a290c17e8ace802b03dc06380cb016e08941b3401180a200440328061003a005414683bc802b00441d38bb700c2014403280c7002a09ec042814710d21f1c04383d91aa202c4012408799fa2efc67a4085801a031c0dc81b303260cdc0d281a7006a070c11b87ce802b0e9c063842d0606020c0dc819304660052041c3a702aa0c0c041800d018e0abc0fd8073825a015c0da406180a20044041800d018e01845db83a7086610dc0f782af010a01cc0439567112e4a7a043c193010e01ec0f94085818e0d745918cca80e7578c6ca8175035e01cc05d40618022019402880612b0e116c1de80c7076209ccaf1814702ae3d8c1ec8cfd092233d2039c62d0f1e1cf429d82b280c3020c00680c70bc2068c0b39257177633646669359032a116c0f88347014605540a780ef1646015c28e84c71b2a014c02e8429055e021440a825080a30044041800d018e16a43d583b50d8a046c2198413055e4d64497805680230184670807300c2025455880dd011e3454028801081bb01844fb810b17350256039806300c202545cd801d0346495c66c801107be344468a85d70c49025661e85d727de34444379443268a3412039c0610bbe47f44a985a300e601ac68a84f3037603a43a08d112be2147c29a85871a1a341406e84630b26338407e92c702c6230446188c5077a451c0a5884f2c2e551c40885af2bbd01861018061037602542ef91fd0b4601ac00680e904ce05ac2c982bd07aa0b941bd819710d209a44c982eb01810b961ea91da857b254c27985df00d6168c67e8cf5072a211445495f11faa33ba133c09501d2080c8fe8061077a058c1f5837d147e33f461f8cf4812b003404a42558e961d3407cc1dd01f21e6204ac20300c2018c3dd82550376164c04a93db07aa33d455293d72bd231ea04ad3db012a0ebc1ed83d5077a0c244238cf484ab080c03080630f7606ec2c9825527b619e421182cf04ce33d4891886f057a31ea04ac5a90129099e2d493db0c4200c441384f3077a0c740e280d3099a13440b585150132094c2e485c30d2618da12ad3db0b5219e421182eb05a60b9464e85830bae115461e83bd154a24cc5f34095812a02364aa808c8407517c10180110c95080e008800507b60f64670401180c6004400693db077a09541018cf50b06175c1f68455172a042c1a28aa507b62fca101c20304ab0ef4670831f068a116ca054203858e0ef2008c74f23fe0ebc0b5866b238644d40aa814f112e09541bb8011077e080a0aec7a902b9036613380d8845f099c117426d84ce09b2154c26705510a7613393688273099c09c40b784ce02da00ac267002901e613380788163099c0584005853a00121b7c6ad00090da63598004818f031c002436584ce31b21b1c26712ed07f613381fc86c3265c002435fa75200121aec26708c90d66133840883df099c0f74357abda00121a9c2670eed0d1e1338918868b44840024343a5ea001219ec26722710cde1338d4c85cf099c173418784ce061a198c26725990cbe133918c865b099c33d432b84ce30e2194c26710110c9e133955a864b56cc002432384ce427a18bc26725410c561338f66862715ac002431184ce5042187c26711050c2669a8004860f099c5384301a88e001217fc26722f1078e13381e285eb099c23d42ef84ce4b3a174c26722310b8e133917e85b7099c44042d984ce12aa07cc0f900090b56133911a85430a8400241e583ca)) (q (ReplayFast.packedGroup 6 0x65c52283ff258e23144508a350f721afc06a82110fde450c51d419782f605c451c80f50f56065c13982af06c9065e0b88a390f5603d41d9843307b228d40f781c682f703d401282d71469022e0b88a39006e28c452087b123e642a442c8f93148a28ec93d81ed0a1a009451e8a370ca613dc045957082e300dc51880f5146e05c452081ed004a0bb415b417181ea05c451b40b595ba07aa01bca37006e29040cb8a3923fa42a43d881f110b100de0bd8a39028203d40bd8a39119e085c9ac8337006e09646a381b10b9e333401e81a3035e019c1398021004a1ee406a80b5049106c69ac8ccd034617748dd82f9035d05ee07a817187ce0f5c0b881eb0bae160c0bd4171919e06c4522858b02e106c607a83d7182a28d207ac8cf036207440f6801f0f4e162c52087970f3607ac51b87230bae22ec61e8147146203d40dc41d1818e28e40b8c171004906c652280c716ee28e20cbca4103da065a0b8c6db02e2065e5209159146e47f40d88a4482e31b6c51a915907e205c491091e1146d05c6437882f082a1094891844f03d628eca30819681eb068c4678789146e0a2410c81b302e200f412481d101ea28e20e8c0c7006e0744a0d40f5946e068c51a869101ea0d5a144ca370f061eac3d38a39004a0f544bc421983462bba029c0530045016602c812c827f04fc5544203957a13d456140bb81762a02054c147015105ee5a78ab6822b1e9c0d1874f022a3efc89a91c318ee51ea0adc565053e05ec2b2803f043214dc29e82bb02b6080a13bc23d056908662b2829f0472173419881b28007186431e8002840717340d9417f84323e8c144817e8283080c34681410559080e06382770282080c0a081b884ef020c0a080c70372096c17a8a7684b705041624219962609dc0bfcb131ca609c4720406780ce09ca0a0c263014a047e13192bf0199045e5008f1505a60b5c5584085914e0212052c0831a96031a041c08301960a32041c25b0282020c1468219085e031c0528117023e028c2f585572bf211cc12887d50de6206a08fc81b095e2f7c345817e822f050410c80c7022e0aba052c14101060a3410c842d085e031c72292950bc203c415982af023e2b8c381811d014a2152159c42d197e15ec12d80830616085c3ea86090c1e1b4212dc0c702820a3410c84c5103505fe27584ed08e21bec3684141818e0cdc14641178e06206a041c28d062a031c10c81170366020c2e485c30b9e0acc40d4117885e0a3418a80c7043206b440d879104b5020e216842f051a0c5406382fd1c8a08640d98083238205fc050811c810706cc216842f051a0c5406387af0432020c08b817f1035045e0d98117112e05043c683c50ace131c92e4315866e031a17ec0fb2126085a162c367018d0a360638219051a0d9a15fc1490b5224ba146c28d018d0866063821904e608ec17e82c5085e10b410c827305fa0c5411680c7063e0ce413c893b1e1e031c13b827906761f2415f8803068239cc1a9910a86771ef4063433985fa031c10c8a02863f086417e8923018d0c7624286ab005a387a18ac23d018e248c0638a03018e09e47c043039c2a382413c8de285fb07ec45380c685f30bd43cc4219818e0864146c1b5034e089210cc87f00e717ec195400f80e6055400741fb808600fc0dc407d9df23de41458f5880e701f4039411d851a226a052c1fb157e047417580a5043209e47cb42eb9b8a09e46e742e5a0be43dc1388ffc857b0c8c19391cb04490a9e2e9829b86ce0cf400b40e7836a069c07342978d1a0202059c0b30a390a36146827904e23fb2146cfa305164142142c035007a064a140c3270f2d071e12c94aa81cf071c61d40b381ce4afc059427f875e086a13ec3ed084a20bc419922124b6507c90e422b9ec63e1c1458f00843716a43d3821b0cc217ec305822a82f30b4c1eb825902f10386228926b17da115c39984b101c1021e2fd8086848f0034123427b84ae0dba108cb0511790186016806080cf019c06340078b12001a0d8c3e7036107662cc837880bb076402e40818dce031a03ac08100ea04b40d981b5029e0842135c18706c5000e137800284cf031c1b0425381ca1b1c1f141ab8d9a06aa125c3e70f0a0e4c0a683d5133908deadb8b8e845708ac0ee87968467123c129422783b6180c305868d08a5088620386c706b61e8a05ac0c30169080e04c8311142d01a60348a1883f72b7c0fd8f9f051640f20fdc27104f23f5a0f9c1f304fa0a2c6c041f39b220a046bd41cb83e607ec0e58dc683f70a041428dca83e737c46e7827d1c15072e1458de88387070c2a8828304fd070e2a88f2905123bba0d5c4710cca0be20cec18705350176051805d0045065e5e583951489065619184cc82eb3d6471782891df1052e54d83fd150501565ba80548237052c08d416f82aa0524631822682c71c74ab3414b82963fbc19d8fc282970d3c85f411b9daa3b2419c8ee6821703cc63a8ab081fb03f42838503174503f6529850114b103ce0798d0b09fe2aba079c50709f62aaa075c1a107ca337c4178c1324a103760e58a368193056429b82070492017c12540bb87e21db2058c6190c7a087432e4095812a02c4848826b20a102c61428296812b436c820826f2101021e30184b1040102163de84c880c3186c2428640804b021456c8061004a57c42b485a122a6) (q (ReplayFast.packedGroup 6 0x1eea059c15501820832040c00b081501ce187805480cf0a94a69403f814e01cc373400b818e02040f78081019a02cc063808106ba09cc033803f00861e5416d81e9001502ce04080c70166020406382a906b200241ae8f9c823f1e6417a81b680ef12ccacc4055823e032c0a081d506d6104402a8076823f0754298814b0d5e047a0a5c81b03a9047e08f814183aa096c40d411f9402075208ec6fb0da9046e7f390ed21e61ffc706411780260092085c4770d6903ee35a905281e706b40df4001821e0002077c03f058617ec14e8d4a81d303a419b881a81d3016c193879880a7173415e4023804607aa01ac0350146014a073c6050bfa07740fb40e184ee0a82041c0830025033e0dc888d0369020e06780c701060cac040811e819f0204a2f8e290106031c2ec81b9036a0ba415340a59a7e04c2041c1410bf6031c8f98081281a52a40da829d01dd020607080a5014e020c0638297007600fc067808081c3020c0639127018e020c06c81c3036a069c0ce40d981b23d7479882831c65036606c828f0555036679482871c55033e2fd82c280b3372402c86e90dc2440a02cc05922010256680814d164902362cd92ec80bf003c1c9802080bb042c079806280b31b9488240498a42166407084510cc61282011c14d0041004e2d1928512a601740118183098a004a011c08d00ba0164a2f895302ee17640748023036606d40a786d300be131411f81cb0f16194426180570d9207cc02481611ac635ac114831c80bf016401181b3031205540da808d00ba47f42d182d506220cc418b82c3053a0eac3c385f90eaa161402f8bbb0802103c04a4023811a01742e981a7004606e418b8c3a804706b40d180cf08022c740d281a701d2023402e80590b4647f4a2f83bb0642403c01181fb01b2046a067c08d00ba01648fe83ab01ce09b40d6822e8187034c0e293a6811b0234074913f01a607148c893a68127034c0dc408d80ba01a60e280d304650176034805d038901de0bf8b1280d3517c4a9915b00d201641d584b900ee03ea02fc95300be138c938809280d3016400680e9047208c412283ab23fa01a404680c103aa0d5c1328b7126650236978856f0af62eec074808d036a024c02d81a729b609aa046d45f12a617640d6811d0f161942034c059001a08c412285a329ca024c02e80c1019e078202ec5a30be2280202cc00d00d201640a78155004601742d185f1011a280406040698b46003402e8059011a517c4a9892f22b5017602c805d28be1e4403481ad0f16168c04685f112a6176406980c30ca207cc1a9826905ce358a034c5a3012608cc4978b0080bb017402c85a30bb20c840b1875117a20634577816e80bb01641ba805d036a21a413480c1014e352a02ec05902aa069c9998269234501662d185d9037206cca738d7d03260a1402c401383ae076c0b2400f91ca003c557805d03d6004c08b80210b1e052c0a3816d155201a45488305246e21cc227858b156101a6009874f02da2aa40a58117004201740f5859b001e2abc472858b23661cdc558818f089e21cc913923709ba01a41d6866d2362199c0ee879903ee130418884c702e905b602e81eb28c2004a0a5c05d03d64c24009411780ba07ac9ed801380ba07ac0078aaf11ca2acc009858d19b2485c0ab8261256629440d381a515521c8c54d820f1bea1964531405d80ba003e0f691fd001d034620382528027034400981ea81a32acc00781170346239406885dd03da1d04557816d0a422aa409f814b155503460078ab3022e07b455780210b2a1d042e792d517961c8c3b08ab301a232ba0b6c8e50bba068c09f8aab0d5e4b7c554814ba7422a0a09fc5370a1e12bca26944f04010346472807987be085a009cab3001e05b403c400f95622acc47280d1002604fc007805700f235fc0f5814b1551034655888e50042073c52881a326b203441ab80c30492035454d87b91505073e3a094ff1535004e5588ab311ca04fc55787bb0026015c0078d7f295a2e2c2cf8aa8801f2acc558813f155e23940a38157177207ac6dc83d3031e0dec007405780ae024a09fc95309e604fa0b6c11703da004a0a5c65308ee1b6c3a08757155e063ca25934910e62f2c41692270b3a055c39a413f8b4657c489f8aab039e2aa208bc02114a207b455787db1cc501e603c8ab315221f7454d4079a3fa017655785d7155e2a6c4728c3d14a2085c009840c8033103410b401380262a6c0d18aaf11ca05cc0a58a8303921e1406a827104be2aaca2988c1118e0d5c66681b5104a496c19b825924e2017458f8117184a017c16782d114c600641ab83c52a2207642d9813e80330eac03c4013803205b454180130a7a2a6c0d181b302a61fac1ab82d904b20f6408b904f0f4e1e2c5dc904c84e329a49ac40d181a206d210cc12d15de081a108c1b903664dec09641f195760bac14582711bc904763cc8401081e1e2414e811c83a33f843868fea838f0b2417241b185c61342099c5d7026506be2818cb6832f0534482417b81060ca20b8c88910761aaa037c021073a0e1c52f406d80de01b207ac84f09c101be0378959280d022e06984ce806f034c9ac402182e228e401b8a3101ea022c3d78a3707fe00840338365085228d40f7876280431ebc0108273023f07bca1e811f035d022e51b8025011600dc51880f502f6) (ReplayFast.packedGroup 6 0x54401480130326002c00c800702a2004c93d807500520e5403c8bd503d501e6351802880eb00a403a8079000e05440f6811500d6063c93a4079800e05440f68ce880eb001c0a891fd03da349200cc00702a247f401485970be2006469295b719d10066005800702a247f4014801919d6004c0c940198052006417b95b707aa264c01ac00702a247f403a8ba48033001c0a891fd005256dc55e400780520064003803500f2448c88f808f012207ac20d93088123001c00c8079223a13ec0a684f32246003401a809d01220dac5cf409d8e6e46cc0ff88170b9e12f2047c007003201e488e84fb029a13cc88f9123001a339454e930303fd01e60038029011e065c00c8029011e0e4c43d8835001a05542128079171d023e43d883510e648dc4379221000e1b6c01480190f0a0f9c9f78981228a023c01b802901fa035a047c0190b1e00a48fc8122800f001c01ac0290bbe0334675801902ee02ac5108ba507aa12a41c44007805200640038ce904960e4c1ea8d2126160e22003c02900321e9c7b183d5139e162c672912310e648dc0bb8393013a0f6c00381191ea62e3c0cf818d075a01b200cc0290bbe033400c803516322ce401287a707aa3d8a01ac0190052177c0668011006a023c1f980ad022e031a056c00b0f4e003413f95c2811f00d401485df019a2e3c49e8ba507ce1e9c13f8162806b002c01485df019a06ec94a9359199a2eec006803d029e097c0a6840d04fe03dc06f8c928033023c00c802916320f540568b028033002c00686db0052177c0b383d50c96002c006816700524f6c0be803500320c8415c840f11162e0a0bec02907aa0f9c0be80ad191900660058a53006a00620b3c0290bbe03346758b8f27b6059c90c8ce4811f00a4047809709b60f546394091805219e41f986db19ca42f4310855b1a4e0d0c0f5408f80521b6c0b080290bbe0334060808f07aa4f5c6758b1927b63392047c00b001a0dec014886907e606ec2ef80cd0c963d5420781a1163251d4413808f0121068615f91c282c30bb40b0419d801610320cbc2e118e5063e16f8c90831b00a4654824b1985062e10d8050827f10942db857c82770714069936a822f00a467583d707ce068415b831b104a0f44357826f1eb9045600581ed022d02b61f8899f0abe0b842ac85b1156d02ae014941519d502560d087850fe2324a047cb390e6e2cca03ad1fd19d6002c014801316720bdc3c28627199205cc64982cd006d00a600580ab011e054403a89e7005234040fa8aa919b22c942c78d0519ba21bc9108c7f23c2336a047c00b13ce00a4680858b1a0e02ac0a8807519b22c942c7839b0bba068c0fa8aa9011e4474439882d186e1c9439487230e821d9491b886f24421b6c4f489e5027e1abc96a814d0f061e7431c86c30f86219444988890d3219747ae833f2799023e005813f035d00a600580ab02a2160c2eb853f00ea448c4389147011e341c01487230a8e051c20c80948053002c66d800b011e341c0558151224621cc91b886f2442160c2eb807518ca32d463f91e106d6341455481150f4e00a4592819717d5023e0558151224621c48a38b41095201d6005807515522e64055815113ce336c2ad8c3d07fe34142eb949f1a02053429b944d0d5e12bc2878563064a176c056895d0f3217543de95652a7901d60058b99011e31fc66d800b015605444f38c3d0062175c65a80751a022c942c591671a09023e005808f1a0d02ae00580ab0a1a062c5cc8013164a580c55481ed1a0a0bec68387410a3631fa055c00b03162e640f68d052c062aa40a6800b027602aa0c5c00b00262c940f68d0519b6038c65a817318fe450406a87b9006d03de5d282b9157900d6006913523861d3c0c6814f01ee2eec01a81b481ef294c07b818a82cf2eec078818e819b059c11b875702a20334063419396324ff4639418f81aa063a0b3c151001a064c0ce95b702ce0fc4639416783ea2a741ca95ef02ce10920ced5b719c9064e1ca874115ba05420c7c715029903c65dd9279199a03c40a4418981ca08820a8cce70016340c5028151157206245d081a306124d6407b80c50446127c0bc8c8e8313002c0a88ab91a060624a948d228313002c681818f0016340c0a88ab9140a357403a8cc482a3002c68183d502a206245d04151801605446918193140a2eec94a9359199a053c01a8b8882a3002c0c98d032946231c8f1819d17420544647419d8016340c66c8d1f27c62f520c9c00b1a062cd43c283e703262e840d183d50726486c4ce419380165054681418fa82a2cd20c4cb27191d060e1f9862e82ff002c500407580ea44d20b3c2df18e505360a68d1902ce47f468e41678016059a0a6c00b029a34740b3ccff2b6e338a0a6c00b02fe2e744ff8cff029a345c2eb818316622eec15c8167199a4d6455a814f006a44d487c8c8b19820bc45fa41838016053468b8cff0496338a0a6c00b02fe2e744ff8cff19b2162c0fa8b311a362ad41c9814d191505fe0058cff19c6505459894752b6e345c9ed8d1c82eb0e1c13e416f84660a740b2416d80160ad20aac3f302a9058e00583d5081a43820b0c3db12e9055633c8424829b0bdc1f886bf084a15f441985b10485052e00583b882831f4436e40ed87aa0e4486440cd87b603b2063c00b01a60d5c1a281c503724e9c13389732852)))) (q (q (ReplayFast.packedGroup 6 0x2a948c2866d0cce001c0ee844f1eca07da018c029001e0224551801f0026532c54787490e22219c1ed84f324c207ac39b81f701a607144474029803e004c044800f007a00a401083d501c6017c0248a94805300f400f801301124f6c07581eb006200a201ec00d003e004c00e8089001e0eb401e818b07aa00841c990d10f4e018c024c77901520e2201ec01f0026007401e8049000e4614391873703d622ec0a3914f0045012601e800f07ce0034227850110de1884910882123c2292c54283d51e9603c4010403d8f0a022400783d50abe2a2200fc05111c201243a0801d001e007c1ca803d0169007e0078051072a01242c687410042007ca658a8f2bde32bc4268420803f0144024800f004257dc52785dd290207ac1ca806d11c216343a0801d12ca2a0407f93fd0e462a9400f827b0f321e0c0ee937103561d4c4638a9f24b64e842f4800709e6084a036c0510092003c1ed80ba809302240288aa2803b0224007801d002626bc037808503d6336400e80c70026003c01083a10112012405690d107b60012024c08503d601b4006804880db0074009800f00de02140f58cd9004256dc53080c70742001c04d806d0de219647018dfb154a17dc6fe84170e12379a042c01d00261d04044800f2b6e0e5456e8aa280df00740098089001e04540378a4f154629843e2858d073e03fc6578723108a0372037c01d00260146adb800e806300c44b48a56805302245268a8f28ea2a5200ec029001e0074a65808900a229345478a9514be19e41ea898a80a30224007837d058e293c5518489012e2f0c19a8333004222ec9ed81ea805300740ce801d01d6052c007806f0042532c04490c921a60f543d38a8f15462984552858f05e605d200ec00d003a093400e805103d6003c4b2802880a305cc006874f034602140e44029801e00841c980510e9e02241258aa314c2448c099887b00da20d49b1842505e62a9200ec051022a03240f58029003a1e9c0558f6e819346cc8cd814310d100a608a8089001e14fc014839105e621a41d780210046092c2128125149d00760448063003a2962028c00d0192008413f85a9075e014406a800f01121cdc0f580290722034206ac1a3177603c40da8b1f20d5034639b81eb0112003c08a802905e6034452781551545034605580ec819305dc39b81eb0e46022401180c911762a8a064c73703d6092c00740898112020c01085df03da01ac00791fd0026060c594934b028e0bb439183128113020c01085df03da01ac00791fd00260e849fe808914964f4c1ef8a8101924af2044c00f23fa004c0448bd6819347f4009808300420f5454086bf20aa44fc0034089834647f400985df03da01ac007819d042e2cfc0e688db212613cc52a94cf000d01fe03f8006810f034c04c40858346166c0d981b50146032201ec1570b3a403c108402994ce2984a3a8a468027004c041802103da038406880e5024600a454c83870dd62a9a014c0e5002607b4068802928a205fc55381e3022e2a32014c01303da0384091803d15861af40148a5a807b00f4a2880d1002607b407080e505da02141ed808300420e4c20f8147024a296a01ec0e5002607b407088f701a200f4042815302b2097c1ed8646810b004c0f680e101a203941768ccd14b60adc553403d81aa004c0688083004207ac01e8ccd010d00f60098083004207ac2c4803d299e0212043ca5b1f3602243f9403d828e004c0f680e101a203941768083004200f49ac83db0726296c0af9316810b039400981ed0bb223dc257850d088e03cc0d685cb11ba021c0bf878d010a05ba072c0e5006e296a014c029151903960098083004203440f680e1151a0e4c26d401381a22b340728acf0026046452d813900422a9c310947509e607ac0ab83688273046452d8a1101a1046601b801381a2258c0688961159a034400980210b1e04640728acf11ee2adc21185d7106607ac92d804900f2158c101911c802704640098a9901a22a9c07587f714b503ae0ce929480270464553816b01ca2b3c06880eb14b6252c7b18a8d00263d72075cacd01a203ac546411987b60342072c6db015a2b3456788f701a203940108119158603c452d81610009046608c8a5b1776336406a85ed03d5046635e84fb01a24e1c0e081eb2886001a072c11901c9048e4b080d081cb0344566858f151a0fc456780d101ca2a3435f813e82330e4c068411787ae0964169902681c3177c035400b8016038202fc00b00bd045600587ec801f002c007405d8016017207ec00b027103de0058ac081eb002c2c940ef80161692074c00b29f50396005872081bf002c16040d780160c62068c00b156503360058d0c818f002c1e040ad80161eea055c00b082102760058c86812b002c5cd409180163452047c00b19c101e63de80790122023c35a40798f7a01e46b7809d0a761c7c04a81b5098e03a204ec7bd00f2559c6b740958b8e06b414d408f8f7a02442a6808f00aa2dc40a286e6812306cc5a681a522f5023e3de87a700aa1abc140407980f23d8477a834f1d6d01e603c8eff069a3aba03cc34b06923afa03ac03b01de036201ac00b05820a4a014c0d10b7e039406881bd13da16ec3fa855d01e900669dd800680271c0c0bc801e800f001c0a89603000e05448fe8075002633ac55e80950069004e0058075000e) (q (ReplayFast.packedGroup 6 0x171c15e4003803e000600080a70196007400080a705b2005c3cc8353000601f200ec17b0551005e00080a7030d000606580df003a015411e823b00524afc00380550006005c3de80210001007600e870501f9007607e870d004e1e6a00bd059221a09e487540038006005c0f6817e802f00b40038003001e141428180df09e6018c357807909920c8c02a823d0476000400b8303003a120c13c9056800713cc00180bf044a00d42798003005a001c02a87bd0d9500d62798003017e089402a823d0a5a06c2001c4f3000601ca016c4f3005a00d4014833700a900d601684f3006a00a60208028806b00b427980350d5e05fa01ac19500a900b6279800300aa032c11381fc805706d42e685c7054d00a606f823b047a1292013c3530455008e2d380068043378413c82dd220d007670a84832211005e24384811c2209e46ef400b83ae06e402b81fb0432033a001c0cb000613440e280af0086229c26840038006032c004c9730369000e02388a70389000600480290006002c296801d025605fc014800b00060024296801d0256000406f400b8052000c00582b100a9002e01480030012005c00e812b0016098c0bd8280802f00a400b803d02fd005e0148003024204ac0058021041208d41318f5d002e014470686df1c0d005e0058029000604ac010887f0d06098c7ae8235041204840048f5f002e438c753901b0dbe0b2a010c0211ec5005e7ae812102563d642848e848017005c005802902fe032c00140179dea000c0148f5d038e09d48278017025605ea00bcf5d04ea00a4004800303e2413c00e90450e12008c090817e8007005c001801f8d1a07f2001ce2b000653d200bc003002d002e004801f0051000e00480290006002c00fc7050dfe0072005c009005201b4005832d0039002e2798029059e077c001869700160a44405889d1b6a016c724804d0012399c0168101024e386c0138e6b006a121410e80710f9a200402786ec801700a46da8003003e002c0048029003a00ac0368127009100ae003852302fd007e6da80090206003c015801d003e00be2918006803f002400f402b8006009e0058028800736d402d8009000600a47ae801d00563d8c00f802f1cce406c872817f043a013401380070202145c0a0811d21cd00be003817f0202049c28b804b005e21043e980671d563a4410e889480cf00bc42087d329f208240b6404b805a386c7358e49009608740a0811d1cdd00ae0048003003a00a437e870d1eba016c6da802b00ce43a487a90fd02e21b72001c029007a000c014405b80523f4c5018029045a00240b683070e0a0072001c23d02d90006104822d047208f4001800080130024037404180f205fa000c00121a1002603a808500120104023822500b5021603a8085011a148c06584cd12e6223c08f832300a902368c8845f00aa17ec06581fc810b01d42288084811325cc59d81b6810b03ec999928c80eb131c18787bd06cd01be03c806d82fe00a202fc4a7000d00a601480cb00bd0186131853080bf017c0078db50f7e3ca202fc075098a00a606c9127065e00a200dc521000d000e00d800309861484003801f9b6a3d6c2428f568037000c3808f5d0df21c3436d801f0a52003c00d8db51e5204347358e6f0c321a1410a40359cce0184735401f80061c0438680d880373754802810d1c91000e00d8003026e007403c81348007006c007801f003a00d495f8f5d0db601e414c805f0006421c80290850d0e409a001c113203a43ac001904480bf37a46ea8e090006377200fc01b001e042401a80a3049e007c389816505fe034a01ac03500be42140878e5a80bf044c0868e68806b37a470381111b3d006e02f801b01be003c0698ae6805743d4707821d2045006e00e807904ad00061bd803d003600ac00e800101be1ef41284001807a07b400d802b1ec61c0c7ae86fb0db6095c0008f59001e140c27c80d312ba2fea000c0011c1218fc7064001806a408480e901f0dba00044448e490ff60a7c0c88f90806b3d6c00780b1110e222440087fb03a606440368ac9006a3f82036cae70c320a7c14a811b01723e82015c01b007a1b6c279870d0e0a1bf487a8e0f20463d7487e863d0c3200ac12b80670dba197c443904f100207e41aa82ef2175019e03c8a1c80573d7470786db01be00ac1c781d080570a4c14f904f013e39c200dc03d04ba0c34015870d02561c14297801b000e0b8c50e402b861a0974080803d0db60074171805f21ea383c81190ef1fd6121c30e802b0c81017e186825d003a0b8c0108703002d014e41b8053036901466ea8e0d1c0e1f5c6d340499d561214753403d8e123d8a018cdeb1cba040c74d4029825e0d44007401f8042034c00f8337005100860108135005200c4131803a806304d406287ce8053019c2984023a086142474b4021817a04d407b8703044a280a00fc0df0545007625281a9000d004e0b4812d043e06d2007c089003e004c0148aa300424f6c0f585d70b06003c54780eb08aa293a007c01f00260034010801d076e062c9ed81eb0b5200a40448aa3001e035452793870d7e2a02010c02901122a8c00780210b1e0e4c01881eb0046448c8f685d710de21cc3919221246e06044b28aa1228a0f6c3c181f68063007400f801300620eb43a78029001e0e4c0448aa3001a162c39b859b011a) (ReplayFast.packedGroup 5 0x15400080052c46024a002c055000e00040f280050002020c06980ce800b015431a8007000600040f2803101a6001401a80010132095c26784af0065001e000800700ba001c2cd8597006a00043cd80ad0e1a021a003c035000e4ccc92e84c30369001e01a800101a600dc2a693a6800b00d4000805300a20262001c01b0006016c00280270056497402a80192c4600d402d8537000200343c580e901a601dc1038099004a01fc11e805e8007000c011800101261f8402a800101a6002a001c03900aa010c00e80070036000c31a9623007600fc01a800d015a018c01c805500860074003801b000618d4b11803b007e02b43b4803501de00040108060807700343c487870f16077439e80a500421d34020400380aa00d4000800d009600ec3cd8849015a000c00fd19b0115000e3c48043000200340f382050006007c1238021008304f42c24039809200e400d801d015a010201cc0410f16006c0038035001a00e4031c1310daa1a5201cc76f00aa008403180470072017a031c0210ede1da40038055006a0004a9a8061810e08b4a33864c80830004020830080bb152c049405b805646ca02bc07b00ad00de000809280230044000803680670404019402f8202035a007c02f001d014e09a800e80a3082c007404f800202ca002c00100090136000806880970004073404980020c4a020c00101b500fe01a8796807b0004060403b800207da01ac001038900ce23b8532806311dc22f40078a16001a016c49b000d00ae22880068053126400340278b32001a012c46f000d00862368006803f000412a40158252003a008c01f002a0044035802900490056008801f004a040400a802110de009c01585d3005a1ea400080d3038a2bf47c983010d6a1e6a016c01f004a00ac07a8015011e364c3fc88c90f064dc4048402b803e00540808025004221bc013802b01221d0404e800100ca0624066402b80021ea41af4021804a057c8b88020804f0004031911d09e604ec02e4021a30e027200ac01f002200940af802107e60e4ca78802b077a00b43d480630b1e455ca1b8027002900b60568ca50bbe57a4035402b802200945e1932300c601ac16f87a9194900a65e180150779009e0198184804300041a2401f804e00440128095072600045ca80f507aa092c010815d003d009e04a8bb52b6e2e52010ccf525a62eb200fc39300c62a847a5922b0b6613cc23a8bad01a60714044401d8a3e001a00bc031002e041c0868e1c802f36840828da8800703e4000c003000200ec00b80030002018200bc02b000702dc01f8d4b000300040018367000202da001c3270002000c029815b023e))) (q (ReplayFast.packedGroup 3 0x11c005803d0005002e011859d0061000e006800101a6001c00e919b00ae011c0018293006a002ca718ccd2b9a004c0cc8241002e143c008808101421b5c02c401781420204a38801680170034003801d2336020c02380050c6a153408581490036002c00c892e803b000406140078002034c01a93a70002034c00280370a9a011406780050c66013400380370a9a042c0228029001600b400e800104ae0034027819b00331dc4056400b807600fa003c00101a606e4002810b001e006c0174005806a00049998356800700d400080550006001c0028849150e002c0f380310115002e01a8055000a2124000801e800b) (q (ReplayFast.packedGroup 1 0x40698007003a011c00180050056033a002c01d000a0004069810b0371000e003801d008e001431a800d0006003c00a8030800700140038635003a) (ReplayFast.packedGroup 0 0x350006000406980088007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34929 : (runProg 6 (evenMask 217) (s34929,get4 s34929 0) p34929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h78 h80 h87 h90 h93 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34929 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7488 u64 64),(R u1 Z4 1)⟩,⟨(R Z984 u87 87),Z4596,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1589,Z5405,Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z6846,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z178,Z3769,(R Z7652 u94 94),Z178⟩,⟨Z1108,(R (R Z4815 u87 87) u93 93),Z1108,Z1108⟩,⟨Z1849,(R Z5544 u87 87),Z1849,Z1849⟩,⟨Z2680,(R (R Z7056 u16 16) u80 80),Z2680,Z2680⟩⟩,⟨⟨Z353,Z4062,Z7808,Z353⟩,⟨Z1240,(R Z4969 u87 87),Z1240,Z1240⟩,⟨Z2066,Z5755,Z2066,Z2066⟩,⟨Z2880,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z588 u16 16),Z4344,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1416 26),Z5248,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨Z3104,(R (R Z7388 u16 16) u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7536 u94 94),(R u65 Z32 65)⟩,⟨Z1002,Z4680,Z1002,Z1002⟩,⟨(R (R Z1648 u16 16) u64 64),Z5448,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,Z7683,(R u1 Z206 1)⟩,⟨Z1134,(R Z4853 u93 93),Z1134,Z1134⟩,⟨Z1884,(R Z5577 u87 87),Z1884,Z1884⟩,⟨(R u126 Z2762 126),Z7129,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z382,Z4106,Z382,Z382⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5008 u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u102 Z2087 102),Z5803,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2942,(R (R Z7329 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),(R Z4398 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1432,Z5280,Z1432,Z1432⟩,⟨(R u107 Z2274 107),Z6723,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7414 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7597 u94 94),(R u65 Z68 65)⟩,⟨Z1030,Z4746,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5470,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z6938,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3882,(R Z7711 u64 64),(R u78 Z281 78)⟩,⟨Z1160,Z4885,Z1160,Z1160⟩,⟨(R u102 Z1981 102),Z5673,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2797,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z440 65),Z4228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1320 26),Z5042,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2175,Z6148,Z2175,Z2175⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7351 u16 16) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4496,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1465 u90 90),Z5320,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R (R Z6778 u16 16) u64 64) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3319,(R Z7435 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7628,(R u65 Z130 65)⟩,⟨(R Z1091 u87 87),(R Z4788 u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,(R (R Z5521 u87 87) u93 93),Z1784,Z1784⟩,⟨Z2659,(R Z6981 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z315,(R Z4006 u93 93),(R (R Z7775 u64 64) u94 94),Z315⟩,⟨Z1210,(R Z4941 u93 93),Z1210,Z1210⟩,⟨(R Z2022 u47 47),(R Z5713 u93 93),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2844,(R Z7257 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),Z4288,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R Z5211 u93 93),Z1385,Z1385⟩,⟨(R u43 Z2224 43),Z6296,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3075 u64 64),(R (R (R Z7368 u16 16) u80 80) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4542 u93 93),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1573,(R Z5364 u93 93),Z1573,Z1573⟩,⟨(R (R Z2456 u47 47) u64 64),Z6812,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3403,(R Z7455 u94 94),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z7507,(R u65 Z20 65)⟩,⟨Z989,Z4608,Z989,Z989⟩,⟨Z1604,(R (R Z5420 u87 87) u93 93),Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z6851 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z3794,(R Z7656 u94 94),Z182⟩,⟨Z1112,(R Z4821 u87 87),Z1112,Z1112⟩,⟨Z1858,(R Z5548 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z4074,Z7823,Z360⟩,⟨Z1244,(R Z4974 u87 87),Z1244,Z1244⟩,⟨(R Z2072 u38 38),Z5768,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2884,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2884,Z2884⟩⟩,⟨⟨Z594,Z4352,Z594,Z594⟩,⟨Z1420,Z5254,Z1420,Z1420⟩,⟨(R u43 Z2246 43),Z6528,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z7570,(R u1 Z37 1)⟩,⟨Z1008,Z4698,Z1008,Z1008⟩,⟨Z1656,(R Z5454 u93 93),Z1656,Z1656⟩,⟨(R u113 Z2551 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z7694,(R u65 Z227 65)⟩,⟨(R Z1143 u94 94),Z4859,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1888,(R Z5654 u93 93),Z1888,Z1888⟩,⟨(R u126 Z2771 126),(R Z7139 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z391,Z4192,Z391,Z391⟩,⟨(R u26 Z1308 26),Z5015,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u102 Z2091 102),Z5840,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R u26 Z2961 26),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4406 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1446,Z5295,Z1446,Z1446⟩,⟨(R u107 Z2278 107),Z6740,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3302 126),Z7420,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z88,Z3656,(R Z7601 u94 94),Z88⟩,⟨Z1034,Z4769,Z1034,Z1034⟩,⟨Z1746,Z5477,Z1746,Z1746⟩,⟨(R u113 Z2616 113),(R Z6950 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3886,(R Z7733 u94 94),(R u78 Z287 78)⟩,⟨Z1165,Z4891,Z1165,Z1165⟩,⟨(R (R u102 Z1990 102) u110 110),Z5677,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2810,Z7194,Z2810,Z2810⟩⟩,⟨⟨Z463,Z4238,Z463,Z463⟩,⟨(R u26 Z1324 26),Z5048,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2179,(R (R Z6244 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7355 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z772 u80 80),Z4504,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,Z5324,Z1477,Z1477⟩,⟨(R u109 Z2322 109),Z6783,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z7441,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z158,Z3724,(R Z7634 u94 94),Z158⟩,⟨Z1096,Z4795,Z1096,Z1096⟩,⟨Z1807,(R Z5526 u87 87),Z1807,Z1807⟩,⟨Z2665,(R Z7003 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z330,Z4016,(R (R Z7781 u64 64) u94 94),Z330⟩,⟨Z1214,(R Z4952 u87 87),Z1214,Z1214⟩,⟨Z2043,(R Z5721 u93 93),Z2043,Z2043⟩,⟨Z2853,(R Z7271 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z547 107),(R Z4316 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨(R u107 Z2228 107),(R Z6316 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3079,(R (R Z7373 u16 16) u80 80),Z3079,Z3079⟩⟩,⟨⟨Z925,Z4555,Z925,Z925⟩,⟨Z1577,(R Z5370 u93 93),Z1577,Z1577⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6820 u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3436,(R Z7459 u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R Z7522 u94 94),(R u65 Z24 65)⟩,⟨Z993,Z4660,Z993,Z993⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R Z5425 u87 87),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2518 113),Z6865,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3811,Z7663,Z187⟩,⟨Z1121,Z4839,Z1121,Z1121⟩,⟨Z1863,(R Z5555 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2725 113),(R Z7086 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z369,Z4084,(R Z7845 u64 64),Z369⟩,⟨(R Z1248 u87 87),Z4997,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u102 Z2079 102),Z5775,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2888,(R (R Z7317 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z611,(R Z4374 u87 87),Z611,Z611⟩,⟨(R u26 Z1424 26),(R Z5262 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2250 43),(R Z6586 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3195 126),(R Z7402 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z7577 u64 64),(R u1 Z43 1)⟩,⟨Z1020,Z4734,Z1020,Z1020⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5459 u93 93),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2555 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R Z7698 u94 94),(R u65 Z237 65)⟩,⟨Z1149,Z4864,Z1149,Z1149⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5659 u93 93),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u126 Z2775 126),(R (R Z7175 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4206,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u26 Z1312 26),Z5022,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2095,Z5863,Z2095,Z2095⟩,⟨Z2975,(R (R Z7339 u16 16) u80 80),Z2975,Z2975⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4470 u93 93),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1456,Z5303,Z1456,Z1456⟩,⟨(R u45 Z2300 45),(R (R Z6767 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3306 126),(R Z7425 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3686,Z7608,(R u1 Z101 1)⟩,⟨Z1039,Z4774,Z1039,Z1039⟩,⟨(R u102 Z1768 102),Z5490,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2642,(R Z6962 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3976,(R (R Z7740 u64 64) u94 94),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1202,Z4922,Z1202,Z1202⟩,⟨(R (R u102 Z1995 102) u110 110),Z5694,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R (R Z2835 u87 87) u127 127),Z7238,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z489,Z4254,Z489,Z489⟩,⟨(R u26 Z1330 26),Z5196,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R Z2203 u110 110),(R (R (R Z6260 u16 16) u80 80) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3041 107),(R (R Z7360 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4520 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,(R Z5335 u87 87),Z1490,Z1490⟩,⟨(R u109 Z2326 109),(R Z6792 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,Z7445,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z164,Z3759,(R Z7643 u94 94),Z164⟩,⟨Z1100,Z4803,Z1100,Z1100⟩,⟨(R u107 Z1827 107),(R (R Z5532 u87 87) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2672,(R (R Z7008 u64 64) u94 94),Z2672,Z2672⟩⟩,⟨⟨Z341,Z4030,(R Z7787 u94 94),Z341⟩,⟨Z1218,Z4957,Z1218,Z1218⟩,⟨Z2048,(R Z5735 u93 93),Z2048,Z2048⟩,⟨(R Z2866 u64 64),(R (R Z7296 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4328 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,(R Z5223 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2233 107),(R Z6348 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3091,(R (R Z7379 u16 16) u80 80),Z3091,Z3091⟩⟩,⟨⟨(R Z933 u90 90),Z4568,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u63 Z1581 63),Z5377,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6825,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3462,Z7475,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7531 u94 94),(R u65 Z28 65)⟩,⟨Z997,Z4664,Z997,Z997⟩,⟨Z1630,(R Z5443 u93 93),Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R (R Z6885 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3825,(R Z7677 u64 64),Z191⟩,⟨Z1127,Z4846,Z1127,Z1127⟩,⟨Z1874,(R Z5568 u87 87),Z1874,Z1874⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z7109 u94 94),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4096,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1252 u87 87),(R Z5003 u93 93),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2083,Z5797,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,(R Z4382 u87 87),Z615,Z615⟩,⟨(R u26 Z1428 26),Z5268,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2270 107),Z6664,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7410 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7588 u94 94),(R u65 Z64 65)⟩,⟨Z1026,Z4741,Z1026,Z1026⟩,⟨Z1678,Z5466,Z1678,Z1678⟩,⟨(R u49 Z2576 49),Z6934,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3868,(R Z7703 u94 94),(R (R Z271 u14 14) u38 38)⟩,⟨Z1154,Z4871,Z1154,Z1154⟩,⟨(R u109 Z1936 109),Z5666,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7180 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4214,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1316 26),Z5026,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6044,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2986,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4480,(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R Z1460 u90 90),Z5315,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2308 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3310,Z7430,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7618,(R u65 Z118 65)⟩,⟨Z1044,Z4780,Z1044,Z1044⟩,⟨Z1772,Z5496,Z1772,Z1772⟩,⟨Z2648,(R Z6970 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z307,Z3992,(R Z7768 u64 64),Z307⟩,⟨Z1206,Z4933,Z1206,Z1206⟩,⟨(R Z2017 u47 47),Z5702,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7247 u64 64),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4272 u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1371,Z5203,Z1371,Z1371⟩,⟨(R u43 Z2213 43),(R (R Z6284 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3067,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4534 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1524 26),Z5357,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6802,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3392,Z7450,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z174,Z3763,Z7648,Z174⟩,⟨Z1104,Z4808,Z1104,Z1104⟩,⟨Z1840,(R (R Z5537 u87 87) u93 93),Z1840,Z1840⟩,⟨Z2676,(R Z7033 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R Z349 u87 87),Z4040,(R Z7792 u94 94),(R Z349 u87 87)⟩,⟨Z1223,Z4962,Z1223,Z1223⟩,⟨Z2056,(R Z5743 u93 93),Z2056,Z2056⟩,⟨Z2874,(R (R Z7301 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z573,Z4332,Z573,Z573⟩,⟨Z1411,(R Z5230 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2238 107),Z6456,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3100,(R (R Z7384 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨Z960,Z4576,Z960,Z960⟩,⟨(R u63 Z1585 63),Z5385,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2506 113),(R Z6838 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7481,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7492 u94 94),(R u1 Z8 1)⟩,⟨(R Z985 u87 87),Z4600,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u63 Z1590 63),Z5408,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2511 113),(R Z6847 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z179,Z3773,(R Z7653 u94 94),Z179⟩,⟨Z1109,(R Z4816 u87 87),Z1109,Z1109⟩,⟨Z1850,(R Z5545 u87 87),Z1850,Z1850⟩,⟨Z2681,(R (R Z7058 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z354,Z4064,Z7809,Z354⟩,⟨Z1241,(R Z4970 u87 87),Z1241,Z1241⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,⟨Z2881,(R (R Z7307 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z589,Z4346,Z589,Z589⟩,⟨(R u26 Z1417 26),Z5249,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2243 43),Z6482,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,(R (R Z7389 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7538 u64 64) u94 94),(R u65 Z34 65)⟩,⟨Z1003,Z4684,Z1003,Z1003⟩,⟨(R (R Z1649 u16 16) u64 64),Z5449,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6918 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R Z7684 u64 64),(R u65 Z221 65)⟩,⟨Z1137,(R Z4854 u93 93),Z1137,Z1137⟩,⟨Z1885,(R Z5578 u87 87),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7134,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z383,Z4108,Z383,Z383⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5009 u93 93),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u102 Z2088 102),Z5808,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2946,(R (R Z7330 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4400 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1433,Z5281,Z1433,Z1433⟩,⟨(R u107 Z2275 107),(R Z6730 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7415,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R Z7598 u94 94),(R u65 Z69 65)⟩,⟨Z1031,Z4747,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5474,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),Z6941,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3883,(R Z7722 u64 64),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1161,Z4886,Z1161,Z1161⟩,⟨(R u102 Z1982 102),Z5674,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u63 Z2801 63),Z7191,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1321 26),Z5043,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2176,(R (R Z6234 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u43 Z3009 43),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4498,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1467,Z5321,Z1467,Z1467⟩,⟨(R u109 Z2319 109),Z6779,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3322,Z7436,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z7629 u64 64),Z139⟩,⟨(R Z1093 u93 93),Z4789,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u43 Z1789 43),(R Z5522 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,(R Z6983 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z318,(R Z4008 u93 93),(R Z7776 u94 94),Z318⟩,⟨Z1211,Z4942,Z1211,Z1211⟩,⟨Z2029,(R Z5718 u93 93),Z2029,Z2029⟩,⟨Z2846,(R Z7263 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),Z4296,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1387,Z5212,Z1387,Z1387⟩,⟨(R (R u43 Z2225 43) u47 47),Z6302,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3076,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3076,Z3076⟩⟩,⟨⟨Z906,(R Z4544 u93 93),Z906,Z906⟩,⟨Z1574,(R Z5367 u93 93),Z1574,Z1574⟩,⟨(R (R Z2457 u16 16) u47 47),Z6813,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3432,(R Z7456 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7513 u94 94),(R u65 Z21 65)⟩,⟨Z990,Z4612,Z990,Z990⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5421 u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R Z6852 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3799,(R Z7658 u94 94),Z184⟩,⟨Z1113,(R Z4822 u87 87),Z1113,Z1113⟩,⟨Z1859,(R Z5552 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,(R Z4078 u93 93),Z7828,Z363⟩,⟨Z1245,(R Z4975 u87 87),Z1245,Z1245⟩,⟨(R u102 Z2076 102),Z5769,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2885,(R (R Z7312 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z605,Z4356,Z605,Z605⟩,⟨Z1421,Z5255,Z1421,Z1421⟩,⟨(R u43 Z2247 43),(R Z6532 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3185 126),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3604,Z7573,(R u1 Z38 1)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z1658,(R Z5455 u93 93),Z1658,Z1658⟩,⟨(R u113 Z2552 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3859,Z7695,(R u65 Z231 65)⟩,⟨(R Z1145 u94 94),Z4861,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1889,(R Z5656 u93 93),Z1889,Z1889⟩,⟨(R u102 Z2772 102),(R Z7140 u94 94),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z395,Z4194,Z395,Z395⟩,⟨(R u26 Z1309 26),Z5016,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2092,Z5853,Z2092,Z2092⟩,⟨(R u26 Z2962 26),(R (R Z7335 u16 16) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4408 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,Z5298,Z1447,Z1447⟩,⟨Z2294,Z6743,Z2294,Z2294⟩,⟨(R u126 Z3303 126),(R Z7422 u64 64),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R Z7602 u94 94),(R u1 Z89 1)⟩,⟨Z1035,(R Z4770 u87 87),Z1035,Z1035⟩,⟨(R Z1754 u38 38),Z5478,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2617 113),Z6959,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z3918 u87 87),(R Z7737 u94 94),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1167,Z4894,Z1167,Z1167⟩,⟨(R (R u102 Z1991 102) u110 110),Z5689,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2816,Z7200,Z2816,Z2816⟩⟩,⟨⟨(R u26 Z469 26),Z4240,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1325 26),Z5051,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2197,(R (R Z6246 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u107 Z3028 107),(R (R Z7356 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4514 u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1487,(R Z5328 u87 87),Z1487,Z1487⟩,⟨(R u109 Z2323 109),(R Z6784 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7442,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7637,Z159⟩,⟨Z1097,(R Z4799 u87 87),Z1097,Z1097⟩,⟨(R u107 Z1815 107),(R Z5527 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,(R Z7004 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z331,Z4024,(R Z7782 u94 94),Z331⟩,⟨Z1215,Z4954,Z1215,Z1215⟩,⟨Z2044,(R Z5722 u93 93),Z2044,Z2044⟩,⟨(R Z2861 u64 64),(R (R Z7293 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4322,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨(R u107 Z2229 107),Z6322,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3085,(R (R Z7374 u16 16) u80 80),Z3085,Z3085⟩⟩,⟨⟨(R Z930 u90 90),Z4556,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1578,Z5373,Z1578,Z1578⟩,⟨Z2478,Z6821,Z2478,Z2478⟩,⟨Z3437,(R (R Z7460 u64 64) u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,Z7523,(R u65 Z25 65)⟩,⟨Z994,Z4661,Z994,Z994⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R Z5426 u87 87),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z3813,Z7664,Z188⟩,⟨Z1122,Z4843,Z1122,Z1122⟩,⟨Z1866,(R Z5556 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2726 113),Z7087,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,Z4086,(R Z7847 u64 64),Z372⟩,⟨(R Z1249 u87 87),Z4998,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2080,Z5779,Z2080,Z2080⟩,⟨Z2889,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R Z612 u80 80),(R Z4376 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1425 26),(R Z5263 u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2251 43),(R Z6588 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7405,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7579 u94 94),(R u1 Z45 1)⟩,⟨Z1021,Z4736,Z1021,Z1021⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5460 u93 93),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7700 u94 94),(R u65 Z239 65)⟩,⟨Z1151,Z4865,Z1151,Z1151⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5660 u93 93),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u102 Z2776 102),(R (R Z7177 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z403 u80 80),Z4208,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u26 Z1313 26),Z5023,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2100,Z5972,Z2100,Z2100⟩,⟨(R u126 Z2978 126),(R (R Z7340 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4472 u93 93),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1457,Z5304,Z1457,Z1457⟩,⟨(R u45 Z2301 45),(R (R Z6769 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3307,Z7426,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R Z7611 u64 64),(R u65 Z115 65)⟩,⟨Z1040,Z4775,Z1040,Z1040⟩,⟨(R u102 Z1769 102),Z5491,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2645,Z6963,Z2645,Z2645⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3984,(R Z7747 u64 64),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1203,(R Z4923 u87 87),Z1203,Z1203⟩,⟨Z1996,Z5695,Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R Z7239 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4256,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,(R Z5197 u93 93),Z1360,Z1360⟩,⟨(R Z2204 u110 110),(R (R Z6262 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3045 107),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4528 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1492,(R Z5336 u87 87),Z1492,Z1492⟩,⟨(R u109 Z2327 109),Z6794,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,Z7447,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z165,Z3760,Z7644,Z165⟩,⟨Z1101,Z4804,Z1101,Z1101⟩,⟨(R u107 Z1828 107),(R (R Z5533 u87 87) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,Z7018,Z2673,Z2673⟩⟩,⟨⟨Z344,Z4032,(R Z7788 u94 94),Z344⟩,⟨Z1219,Z4959,Z1219,Z1219⟩,⟨Z2049,(R Z5738 u93 93),Z2049,Z2049⟩,⟨Z2867,(R (R Z7297 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z557 107),Z4329,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,(R (R Z5224 u87 87) u93 93),Z1408,Z1408⟩,⟨(R u107 Z2234 107),Z6356,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3093,(R (R Z7380 u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R Z934 u90 90),Z4570,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u63 Z1582 63),Z5378,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6828 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3463,Z7477,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7532 u94 94),(R u65 Z29 65)⟩,⟨Z998,Z4674,Z998,Z998⟩,⟨Z1636,Z5444,Z1636,Z1636⟩,⟨(R u49 Z2525 49),(R Z6892 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3826,Z7678,Z192⟩,⟨Z1128,(R Z4849 u93 93),Z1128,Z1128⟩,⟨Z1876,(R Z5572 u87 87),Z1876,Z1876⟩,⟨(R Z2756 u62 62),Z7110,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4100,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1253,(R Z5005 u93 93),Z1253,Z1253⟩,⟨Z2084,Z5798,Z2084,Z2084⟩,⟨(R u113 Z2928 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4384 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1429 26),Z5273,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2271 107),(R Z6672 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7411,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7592,(R u65 Z65 65)⟩,⟨Z1027,Z4742,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5467,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),Z6935,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3875,(R (R Z7704 u64 64) u94 94),(R (R Z273 u14 14) u38 38)⟩,⟨Z1155,Z4872,Z1155,Z1155⟩,⟨(R u102 Z1973 102),Z5667,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2787,(R (R Z7182 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z429,Z4216,Z429,Z429⟩,⟨(R u26 Z1317 26),Z5037,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6068 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2989 126),(R (R Z7345 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z724,Z4488,Z724,Z724⟩,⟨(R Z1461 u90 90),(R Z5316 u93 93),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2309 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3315 u127 127),Z7432,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R Z7622 u64 64),(R u65 Z125 65)⟩,⟨Z1065,Z4781,Z1065,Z1065⟩,⟨(R u102 Z1774 102),Z5499,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2650,(R Z6973 u94 94),Z2650,Z2650⟩⟩,⟨⟨Z308,(R Z3994 u87 87),(R Z7772 u94 94),Z308⟩,⟨Z1207,Z4934,Z1207,Z1207⟩,⟨(R Z2018 u47 47),(R Z5708 u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,(R Z7248 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u90 90),Z4274,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1381,Z5204,Z1381,Z1381⟩,⟨(R u43 Z2214 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3072,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4536 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1530 26),Z5358,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3395,Z7451,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z175,Z3764,Z7649,Z175⟩,⟨Z1105,Z4809,Z1105,Z1105⟩,⟨Z1841,(R (R Z5538 u87 87) u93 93),Z1841,Z1841⟩,⟨Z2677,Z7042,Z2677,Z2677⟩⟩,⟨⟨(R Z350 u87 87),Z4054,(R (R Z7793 u64 64) u94 94),(R Z350 u87 87)⟩,⟨Z1227,Z4963,Z1227,Z1227⟩,⟨Z2057,(R Z5744 u93 93),Z2057,Z2057⟩,⟨Z2875,(R (R Z7302 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z579,Z4334,Z579,Z579⟩,⟨Z1413,(R Z5231 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2239 107),(R Z6458 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3101,(R (R Z7385 u16 16) u80 80),Z3101,Z3101⟩⟩,⟨⟨Z970,Z4578,Z970,Z970⟩,⟨Z1586,Z5398,Z1586,Z1586⟩,⟨(R u113 Z2507 113),(R Z6839 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z7482 u64 64),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7503 u94 94),(R u1 Z18 1)⟩,⟨Z986,Z4602,Z986,Z986⟩,⟨(R u63 Z1591 63),Z5409,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2512 113),(R Z6849 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z3774,(R Z7654 u94 94),Z180⟩,⟨Z1110,(R Z4819 u87 87),Z1110,Z1110⟩,⟨Z1853,(R Z5546 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R Z4066 u87 87),Z7812,Z356⟩,⟨Z1242,(R Z4972 u87 87),Z1242,Z1242⟩,⟨Z2068,Z5757,Z2068,Z2068⟩,⟨Z2882,(R (R Z7308 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z590 u16 16),Z4348,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1418,Z5252,Z1418,Z1418⟩,⟨(R u43 Z2244 43),(R Z6492 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7568,Z35⟩,⟨Z1004,Z4694,Z1004,Z1004⟩,⟨(R (R Z1650 u16 16) u64 64),Z5450,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R Z7686 u64 64),(R u65 Z225 65)⟩,⟨Z1140,(R Z4855 u93 93),Z1140,Z1140⟩,⟨Z1886,(R Z5581 u87 87),Z1886,Z1886⟩,⟨(R u126 Z2769 126),(R Z7137 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,⟨(R Z1304 u90 90),Z5012,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u102 Z2089 102),Z5811,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u26 Z2950 26),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4402 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,Z5282,Z1444,Z1444⟩,⟨(R u107 Z2276 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7418,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R Z7599 u94 94),(R u65 Z70 65)⟩,⟨Z1032,Z4748,Z1032,Z1032⟩,⟨Z1731,Z5475,Z1731,Z1731⟩,⟨(R u113 Z2604 113),Z6942,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3884,(R Z7726 u64 64),(R u78 Z284 78)⟩,⟨Z1162,Z4889,Z1162,Z1162⟩,⟨(R u102 Z1985 102),Z5675,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u63 Z2804 63),Z7192,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R u26 Z1322 26),Z5044,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2177,(R (R Z6236 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z750 u47 47),Z4500,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1468,Z5322,Z1468,Z1468⟩,⟨(R u109 Z2320 109),Z6780,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,Z7438,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R Z7631 u64 64),Z141⟩,⟨(R (R Z1094 u87 87) u93 93),Z4793,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u43 Z1792 43),(R Z5523 u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2661,(R Z7001 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z320,Z4010,(R Z7777 u94 94),Z320⟩,⟨Z1212,Z4943,Z1212,Z1212⟩,⟨Z2032,(R Z5719 u93 93),Z2032,Z2032⟩,⟨Z2847,(R (R Z7264 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z542 107),Z4298,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z6304,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3077 u64 64),(R (R Z7370 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z921,Z4553,Z921,Z921⟩,⟨Z1575,(R Z5368 u93 93),Z1575,Z1575⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6814,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3433,(R Z7457 u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7520,(R u65 Z22 65)⟩,⟨Z991,Z4652,Z991,Z991⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5422 u87 87),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2516 113),(R Z6853 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3800,(R (R Z7659 u64 64) u94 94),Z185⟩,⟨Z1114,(R Z4823 u87 87),Z1114,Z1114⟩,⟨Z1861,(R Z5553 u87 87),Z1861,Z1861⟩,⟨(R u113 Z2714 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,(R Z4080 u93 93),Z7833,Z365⟩,⟨Z1246,(R Z4976 u87 87),Z1246,Z1246⟩,⟨(R u102 Z2077 102),Z5770,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2886,(R (R Z7315 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z606,Z4358,Z606,Z606⟩,⟨Z1422,(R Z5258 u93 93),Z1422,Z1422⟩,⟨(R u43 Z2248 43),Z6560,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3186 126),Z7398,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7574,(R u1 Z39 1)⟩,⟨Z1016,Z4710,Z1016,Z1016⟩,⟨Z1660,(R Z5457 u93 93),Z1660,Z1660⟩,⟨(R u113 Z2553 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7696 u64 64),(R u65 Z232 65)⟩,⟨(R Z1146 u94 94),Z4862,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1890,(R Z5657 u93 93),Z1890,Z1890⟩,⟨Z2773,Z7160,Z2773,Z2773⟩⟩,⟨⟨Z398,Z4196,Z398,Z398⟩,⟨(R u26 Z1310 26),Z5017,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2093,Z5854,Z2093,Z2093⟩,⟨(R u26 Z2966 26),(R (R Z7337 u16 16) u80 80),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4410 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1448,Z5299,Z1448,Z1448⟩,⟨(R u45 Z2298 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3304 126),Z7423,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R Z7603 u94 94),(R u1 Z91 1)⟩,⟨Z1036,Z4772,Z1036,Z1036⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨Z2626,Z6960,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z289 102),Z3926,(R Z7738 u94 94),(R u102 Z289 102)⟩,⟨Z1172,Z4895,Z1172,Z1172⟩,⟨(R (R u102 Z1993 102) u110 110),Z5690,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2819,(R Z7201 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u26 Z475 26),Z4242,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1326 26),Z5193,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2201,(R (R Z6248 u16 16) u80 80),Z2201,Z2201⟩,⟨(R u107 Z3033 107),(R (R Z7357 u16 16) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4516 u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1488,(R (R Z5329 u87 87) u93 93),Z1488,Z1488⟩,⟨(R u109 Z2324 109),Z6788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R Z7443 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3756,Z7641,Z160⟩,⟨Z1098,Z4801,Z1098,Z1098⟩,⟨(R u107 Z1818 107),(R Z5528 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,(R Z7005 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z333,Z4026,(R Z7784 u94 94),Z333⟩,⟨Z1216,(R Z4955 u93 93),Z1216,Z1216⟩,⟨Z2046,(R Z5732 u93 93),Z2046,Z2046⟩,⟨(R Z2864 u64 64),(R (R Z7294 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4324,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1398,Z5218,Z1398,Z1398⟩,⟨(R u107 Z2230 107),Z6336,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3087,(R (R Z7375 u16 16) u80 80),Z3087,Z3087⟩⟩,⟨⟨(R Z931 u90 90),Z4564,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u63 Z1579 63),Z5375,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R Z2482 u110 110),Z6823,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3439,Z7464,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,Z7527,(R u65 Z26 65)⟩,⟨Z995,Z4662,Z995,Z995⟩,⟨Z1625,(R Z5427 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2520 113),Z6874,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z189,Z3816,Z7673,Z189⟩,⟨Z1124,Z4844,Z1124,Z1124⟩,⟨Z1870,(R Z5566 u87 87),Z1870,Z1870⟩,⟨Z2731,Z7092,Z2731,Z2731⟩⟩,⟨⟨(R Z375 u16 16),Z4088,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1250 u87 87),Z4999,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2081,Z5783,Z2081,Z2081⟩,⟨Z2890,(R (R Z7320 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4378 u87 87) u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1426 26),(R Z5264 u93 93),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2252 43),(R Z6596 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7406,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z7584,(R u65 Z62 65)⟩,⟨Z1022,(R Z4737 u87 87),Z1022,Z1022⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5461 u93 93),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2557 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3864,(R Z7701 u94 94),Z244⟩,⟨Z1152,Z4869,Z1152,Z1152⟩,⟨(R u109 Z1930 109),Z5663,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7178 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4210 u93 93),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1314 26),Z5024,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5976,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2983 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4474,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1458,Z5307,Z1458,Z1458⟩,⟨(R u45 Z2306 45),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3308,Z7428,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7612,(R u65 Z116 65)⟩,⟨Z1041,Z4778,Z1041,Z1041⟩,⟨(R u102 Z1770 102),Z5494,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2646,Z6966,Z2646,Z2646⟩⟩,⟨⟨Z300,Z3986,Z7759,Z300⟩,⟨Z1204,Z4931,Z1204,Z1204⟩,⟨Z2003,Z5698,Z2003,Z2003⟩,⟨(R (R Z2837 u87 87) u127 127),Z7240,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4260 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1362,Z5199,Z1362,Z1362⟩,⟨(R Z2206 u110 110),(R (R Z6264 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3047 u127 127),(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4530 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1520 26),(R Z5337 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6797 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3375,Z7448,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z172,Z3761,Z7646,Z172⟩,⟨Z1102,Z4806,Z1102,Z1102⟩,⟨Z1833,(R (R Z5535 u87 87) u93 93),Z1833,Z1833⟩,⟨Z2674,Z7027,Z2674,Z2674⟩⟩,⟨⟨(R Z347 u87 87),Z4036,(R (R Z7790 u64 64) u94 94),(R Z347 u87 87)⟩,⟨Z1220,Z4960,Z1220,Z1220⟩,⟨Z2054,(R Z5739 u93 93),Z2054,Z2054⟩,⟨Z2869,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),Z4330,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,(R Z5225 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2236 107),Z6428,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3096,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3096,Z3096⟩⟩,⟨⟨Z941,Z4572,Z941,Z941⟩,⟨Z1583,Z5383,Z1583,Z1583⟩,⟨(R Z2486 u80 80),Z6829,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3464,(R Z7478 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7533 u94 94),(R u65 Z30 65)⟩,⟨Z999,Z4676,Z999,Z999⟩,⟨(R Z1646 u16 16),Z5445,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2526 49),Z6893,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3827,Z7679,Z193⟩,⟨Z1131,(R Z4850 u93 93),Z1131,Z1131⟩,⟨Z1877,(R Z5573 u87 87),Z1877,Z1877⟩,⟨(R Z2757 u38 38),Z7120,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z379 u16 16),Z4102,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,(R Z5006 u93 93),Z1254,Z1254⟩,⟨Z2085,Z5799,Z2085,Z2085⟩,⟨(R u113 Z2934 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4388 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,Z5278,Z1430,Z1430⟩,⟨(R u107 Z2272 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7412,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7593,(R u65 Z66 65)⟩,⟨Z1028,Z4744,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5468,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),Z6936,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3880,Z7708,(R u78 Z275 78)⟩,⟨Z1158,Z4873,Z1158,Z1158⟩,⟨(R u102 Z1975 102),Z5668,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2795 63),(R (R Z7184 u16 16) u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4218,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1318 26),Z5038,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6088,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2996 u90 90),(R (R Z7346 u16 16) u80 80),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4492,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1462 u90 90),Z5317,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u45 Z2310 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z7433 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R Z7626 u64 64),(R u65 Z126 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4784,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u102 Z1775 102),Z5500,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2651,Z6974,Z2651,Z2651⟩⟩,⟨⟨Z309,(R Z3996 u87 87),(R Z7773 u94 94),Z309⟩,⟨Z1208,Z4937,Z1208,Z1208⟩,⟨(R Z2020 u47 47),(R Z5711 u93 93),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2841,Z7255,Z2841,Z2841⟩⟩,⟨⟨Z512,Z4276,Z512,Z512⟩,⟨Z1382,(R Z5208 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2222 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R (R (R Z7366 u16 16) u80 80) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4538 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1543 u14 14) u62 62),Z5360,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3397,(R Z7452 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z176,Z3765,Z7650,Z176⟩,⟨Z1106,Z4810,Z1106,Z1106⟩,⟨Z1843,(R (R Z5539 u87 87) u93 93),Z1843,Z1843⟩,⟨Z2678,(R Z7044 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z351 u87 87),Z4056,(R (R Z7795 u64 64) u94 94),(R Z351 u87 87)⟩,⟨Z1238,(R Z4967 u87 87),Z1238,Z1238⟩,⟨Z2058,(R Z5747 u93 93),Z2058,Z2058⟩,⟨Z2876,(R (R Z7303 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z586 u16 16),Z4336,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1414 26),(R Z5232 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2240 107),Z6470,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3102,(R (R Z7386 u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z971,Z4580,Z971,Z971⟩,⟨(R u63 Z1587 63),Z5403,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2508 113),Z6843,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z7483,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7506,(R u65 Z19 65)⟩,⟨(R Z988 u87 87),Z4604,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u63 Z1592 63),(R Z5419 u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2513 113),(R Z6850 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z181,Z3793,(R Z7655 u94 94),Z181⟩,⟨Z1111,(R Z4820 u87 87),Z1111,Z1111⟩,⟨Z1856,(R Z5547 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2688 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,(R Z4068 u87 87),Z7819,Z359⟩,⟨Z1243,(R Z4973 u87 87),Z1243,Z1243⟩,⟨Z2069,Z5758,Z2069,Z2069⟩,⟨Z2883,(R (R Z7310 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z591 u16 16),Z4350,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1419,Z5253,Z1419,Z1419⟩,⟨(R u43 Z2245 43),(R Z6500 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7569 u94 94),(R u1 Z36 1)⟩,⟨Z1005,Z4696,Z1005,Z1005⟩,⟨(R (R Z1651 u16 16) u64 64),Z5451,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7688 u94 94),(R u65 Z226 65)⟩,⟨(R Z1142 u94 94),(R Z4856 u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1887,(R Z5653 u93 93),Z1887,Z1887⟩,⟨(R u102 Z2770 102),(R Z7138 u94 94),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z389,Z4112,Z389,Z389⟩,⟨(R (R Z1305 u90 90) u93 93),Z5014,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u102 Z2090 102),Z5839,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u26 Z2956 26),(R (R Z7333 u16 16) u80 80),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4404 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1445,Z5294,Z1445,Z1445⟩,⟨(R u107 Z2277 107),(R Z6739 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3301 126),Z7419,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7600 u94 94),(R u65 Z71 65)⟩,⟨Z1033,Z4768,Z1033,Z1033⟩,⟨Z1745,Z5476,Z1745,Z1745⟩,⟨(R u113 Z2605 113),(R Z6945 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z3885,(R Z7732 u64 64),Z285⟩,⟨Z1164,Z4890,Z1164,Z1164⟩,⟨(R u102 Z1988 102),Z5676,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u63 Z2807 63),(R Z7193 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z459,Z4236,Z459,Z459⟩,⟨(R u26 Z1323 26),Z5047,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2178,(R (R Z6242 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7354 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z767,Z4502,Z767,Z767⟩,⟨Z1471,Z5323,Z1471,Z1471⟩,⟨(R u109 Z2321 109),Z6781,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,Z7440,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z156,Z3722,Z7633,Z156⟩,⟨Z1095,Z4794,Z1095,Z1095⟩,⟨(R u43 Z1793 43),(R Z5525 u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2663,(R Z7002 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z328,Z4012,(R Z7779 u94 94),Z328⟩,⟨Z1213,Z4947,Z1213,Z1213⟩,⟨Z2041,(R Z5720 u93 93),Z2041,Z2041⟩,⟨Z2852,Z7270,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z545 107),Z4300,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1392,Z5215,Z1392,Z1392⟩,⟨(R u107 Z2227 107),Z6308,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3078 u64 64),(R (R Z7371 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z922,Z4554,Z922,Z922⟩,⟨(R u63 Z1576 63),(R Z5369 u93 93),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6819,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3434,(R Z7458 u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R Z7521 u64 64),(R u65 Z23 65)⟩,⟨Z992,Z4656,Z992,Z992⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5424 u87 87),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2517 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3810,Z7662,Z186⟩,⟨Z1115,(R Z4838 u93 93),Z1115,Z1115⟩,⟨Z1862,(R Z5554 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2720 113),Z7074,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z4082,Z7834,Z366⟩,⟨Z1247,Z4996,Z1247,Z1247⟩,⟨(R u102 Z2078 102),Z5774,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2887,(R (R Z7316 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z607,Z4360,Z607,Z607⟩,⟨Z1423,(R Z5259 u93 93),Z1423,Z1423⟩,⟨(R u43 Z2249 43),(R Z6568 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3189 126),Z7399,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7576,(R u1 Z42 1)⟩,⟨Z1017,Z4712,Z1017,Z1017⟩,⟨Z1669,(R Z5458 u93 93),Z1669,Z1669⟩,⟨(R u113 Z2554 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7697 u94 94),(R u65 Z233 65)⟩,⟨(R Z1147 u94 94),Z4863,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z5658 u93 93),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R (R Z7173 u16 16) u80 80),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4200 u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u26 Z1311 26),Z5018,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2094,Z5857,Z2094,Z2094⟩,⟨(R u126 Z2973 126),(R (R Z7338 u16 16) u80 80),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4412 u87 87),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1449,Z5300,Z1449,Z1449⟩,⟨(R u45 Z2299 45),(R (R Z6766 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3305 126),Z7424,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R (R Z7604 u64 64) u94 94),(R u1 Z100 1)⟩,⟨Z1038,(R Z4773 u93 93),Z1038,Z1038⟩,⟨(R Z1756 u38 38),Z5489,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2628,Z6961,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z290 78),Z3974,(R Z7739 u94 94),(R u78 Z290 78)⟩,⟨Z1201,Z4898,Z1201,Z1201⟩,⟨(R (R u102 Z1994 102) u110 110),Z5693,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R Z2834 u127 127),Z7232,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4244,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1327 26),(R Z5194 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2202 u110 110),(R (R Z6256 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3035 107),(R (R Z7358 u16 16) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4518 u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1489,(R Z5334 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z6789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R Z7444 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3758,(R Z7642 u64 64),Z161⟩,⟨Z1099,(R Z4802 u93 93),Z1099,Z1099⟩,⟨(R u107 Z1819 107),(R Z5529 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2671,(R Z7006 u94 94),Z2671,Z2671⟩⟩,⟨⟨Z335,Z4028,(R (R Z7786 u64 64) u94 94),Z335⟩,⟨Z1217,Z4956,Z1217,Z1217⟩,⟨Z2047,(R Z5734 u93 93),Z2047,Z2047⟩,⟨(R Z2865 u64 64),(R (R Z7295 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4326 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,Z5219,Z1399,Z1399⟩,⟨(R u107 Z2232 107),Z6344,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3089,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3089,Z3089⟩⟩,⟨⟨Z932,Z4566,Z932,Z932⟩,⟨Z1580,Z5376,Z1580,Z1580⟩,⟨(R (R Z2483 u80 80) u110 110),Z6824,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3460,Z7466,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R Z7530 u64 64),(R u65 Z27 65)⟩,⟨Z996,Z4663,Z996,Z996⟩,⟨Z1627,(R Z5428 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2521 113),(R Z6877 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,Z3817,Z7676,Z190⟩,⟨Z1125,Z4845,Z1125,Z1125⟩,⟨Z1873,(R Z5567 u87 87),Z1873,Z1873⟩,⟨Z2734,(R Z7098 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z376,Z4094,Z376,Z376⟩,⟨(R Z1251 u87 87),(R Z5002 u93 93),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2082,Z5796,Z2082,Z2082⟩,⟨Z2892,(R (R Z7322 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4380 u87 87) u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1427 26),(R Z5265 u93 93),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2269 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7407,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7585,(R u65 Z63 65)⟩,⟨Z1025,(R Z4740 u93 93),Z1025,Z1025⟩,⟨(R (R Z1677 u80 80) u94 94),Z5464,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),Z6933,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3866,(R Z7702 u94 94),Z247⟩,⟨Z1153,Z4870,Z1153,Z1153⟩,⟨(R u109 Z1931 109),Z5665,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2778 126),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4212 u93 93),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1315 26),Z5025,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5984,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2984 126),(R (R Z7343 u16 16) u80 80),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4476,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1459,(R Z5313 u87 87),Z1459,Z1459⟩,⟨(R u45 Z2307 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3309,Z7429,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7613,(R u65 Z117 65)⟩,⟨Z1042,Z4779,Z1042,Z1042⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨Z2647,Z6967,Z2647,Z2647⟩⟩,⟨⟨Z304,Z3990,(R Z7762 u64 64),Z304⟩,⟨Z1205,Z4932,Z1205,Z1205⟩,⟨Z2006,Z5699,Z2006,Z2006⟩,⟨(R (R Z2838 u87 87) u127 127),Z7246,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z498 78),Z4268,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1366,Z5202,Z1366,Z1366⟩,⟨(R u43 Z2212 43),(R (R Z6265 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4532 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,(R Z5352 u93 93),Z1521,Z1521⟩,⟨(R u45 Z2330 45),Z6801,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3378,Z7449,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z173,Z3762,Z7647,Z173⟩,⟨Z1103,Z4807,Z1103,Z1103⟩,⟨Z1837,(R (R Z5536 u87 87) u93 93),Z1837,Z1837⟩,⟨Z2675,(R Z7030 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z348,Z4038,(R Z7791 u94 94),Z348⟩,⟨Z1221,Z4961,Z1221,Z1221⟩,⟨Z2055,(R Z5740 u93 93),Z2055,Z2055⟩,⟨Z2870,(R (R Z7299 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z565,Z4331,Z565,Z565⟩,⟨Z1410,(R Z5226 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2237 107),Z6454,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3099,(R (R Z7383 u16 16) u80 80),Z3099,Z3099⟩⟩,⟨⟨Z959,Z4574,Z959,Z959⟩,⟨Z1584,Z5384,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z6830 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7479,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R Z7534 u94 94),(R u65 Z31 65)⟩,⟨Z1001,Z4678,Z1001,Z1001⟩,⟨(R Z1647 u64 64),Z5447,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6901 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R Z7681 u64 64),(R u1 Z200 1)⟩,⟨Z1133,(R Z4852 u93 93),Z1133,Z1133⟩,⟨Z1882,(R Z5574 u87 87),Z1882,Z1882⟩,⟨(R (R Z2759 u38 38) u62 62),Z7125,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨Z380,Z4104,Z380,Z380⟩,⟨(R u26 Z1255 26),(R Z5007 u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u102 Z2086 102),Z5802,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u113 Z2937 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,(R Z4396 u87 87),Z618,Z618⟩,⟨Z1431,Z5279,Z1431,Z1431⟩,⟨(R u107 Z2273 107),(R Z6722 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7413,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7596 u64 64),(R u65 Z67 65)⟩,⟨Z1029,Z4745,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5469,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6937 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3881,Z7710,(R u102 Z277 102)⟩,⟨Z1159,Z4883,Z1159,Z1159⟩,⟨(R u102 Z1979 102),Z5669,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u63 Z2796 63),(R (R Z7186 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4220,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1319 26),Z5039,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2155,(R (R Z6108 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2999,(R (R Z7349 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4494,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1463 u90 90),Z5318,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u45 Z2311 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3318,Z7434,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7627,(R u65 Z127 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4787,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1781,Z5503,Z1781,Z1781⟩,⟨Z2652,Z6978,Z2652,Z2652⟩⟩,⟨⟨Z310,Z4004,(R Z7774 u94 94),Z310⟩,⟨Z1209,(R Z4938 u87 87),Z1209,Z1209⟩,⟨(R Z2021 u47 47),(R Z5712 u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2843,(R Z7256 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z519 43),Z4280,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1383,Z5210,Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3074 u64 64),(R (R (R Z7367 u16 16) u80 80) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z883,(R Z4540 u93 93),Z883,Z883⟩,⟨Z1572,(R Z5363 u93 93),Z1572,Z1572⟩,⟨Z2435,Z6811,Z2435,Z2435⟩,⟨Z3399,(R Z7453 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z177,Z3767,(R Z7651 u64 64),Z177⟩,⟨Z1107,(R Z4814 u87 87),Z1107,Z1107⟩,⟨Z1847,(R Z5542 u87 87),Z1847,Z1847⟩,⟨Z2679,(R (R Z7054 u16 16) u80 80),Z2679,Z2679⟩⟩,⟨⟨(R Z352 u87 87),Z4058,(R (R Z7796 u64 64) u94 94),(R Z352 u87 87)⟩,⟨Z1239,(R (R Z4968 u87 87) u93 93),Z1239,Z1239⟩,⟨Z2059,Z5754,Z2059,Z2059⟩,⟨Z2879,(R (R Z7305 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z587 u16 16),Z4342,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1415 26),(R Z5247 u93 93),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2241 107),Z6472,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3103,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3103,Z3103⟩⟩,⟨⟨(R Z983 u87 87),Z4594,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u63 Z1588 63),Z5404,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2509 113),Z6844,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z7485 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34929 ok34929)
