import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s17787 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900885134966814) (lf 90117) (lf 90117)) (node (lf 828755251310133384) (lf 122608298033214) (lf 828755251310133384) (lf 828755251310133384)) (lf 1007691) (lf 3359103)) (node (node (lf 1138699) (lf 1144016571208810536) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 91270203375654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258149) (lf 138551552704552)) (node (node (lf 1677893651) (lf 1008918478797406284) (lf 1677893651) (lf 1677893651)) (lf 125908377215173) (lf 1693418338057388088) (lf 138552290164771)) (node (node (lf 88521357615247) (lf 9371954909019137376334) (lf 88521357615247) (lf 88521357615247)) (lf 44535523155985) (lf 3457327) (lf 9371900831738748370960))) (node (node (node (lf 1089541) (lf 954865386187816990) (lf 1089541) (lf 1089541)) (node (lf 7449600015) (lf 9002749773083725561864) (lf 7449600015) (lf 7449600015)) (lf 9224371956932425629850) (lf 1008885487811190800)) (node (node (lf 774698310208405636) (lf 112162267037772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107974313) (lf 1098968476817162276) (lf 101717107974313) (lf 101717107974313)) (lf 7047258185) (lf 16912842819)) (node (node (lf 1237015) (lf 8265042165009354391606) (lf 1237015) (lf 1237015)) (lf 8486430125394151096454) (lf 14093884494345342271550) (lf 139654889758846)) (node (node (lf 1008894837821472912) (lf 1004380791624548364) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 102762974726248130400632852) (lf 3522881) (lf 9371702677753190219800))) (node (node (node (lf 1105927) (lf 1135030262003662878) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 1098953083654373384) (lf 102816619585683) (lf 102816619585683)) (lf 778319) (lf 1144021517937393688)) (node (node (lf 87420906365063) (lf 16912957612) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564735) (lf 101162452615224) (lf 1564735) (lf 1564735)) (lf 13503584176538450182222) (lf 1008906378532118582)) (node (node (lf 12282159239) (lf 1008916280176803912) (lf 12282159239) (lf 12282159239)) (lf 13893214411) (lf 3350935) (lf 8264898028930557345808)) (node (node (lf 125906229469349) (lf 1004403881503293454) (lf 125906229469349) (lf 125906229469349)) (lf 2023641) (lf 3318163) (lf 1008908581313708056))) (node (node (node (lf 40133852274697) (lf 927840490559750184) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098977826827436180) (lf 828739304498331660) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 942147) (lf 138549068849182)) (node (node (lf 1225023080250834952) (lf 102266796671030) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 139650796044446) (lf 1135041812513980628) (lf 139650460311678)) (node (node (lf 1269787) (lf 7822338331533634011208) (lf 1269787) (lf 1269787)) (lf 120960038027404) (lf 3359007) (lf 1008905282241953808)) (node (node (lf 1035920284480454790) (lf 1004403882979688484) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6510288969) (lf 3195245) (lf 774711505487986718)))) (node (node (node (node (lf 1138821) (lf 102266662273054) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 14966177900) (lf 129205167038635) (lf 129205167038635)) (lf 1810635) (lf 3506559)) (node (node (lf 9597722763) (lf 8265060171711282511912) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 882806692772347960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443547845) (lf 12483657891)) (node (node (lf 5704425477) (lf 1008919578309034062) (lf 5704425477) (lf 5704425477)) (lf 8412634141899923931268) (lf 8523833451) (lf 1008922877850550356)) (node (node (lf 8191075032088930599054) (lf 1144052858045317204) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 44535388905489) (lf 3277107) (lf 6198817661073102192664))) (node (node (node (lf 4630618117) (lf 8265042151815214858270) (lf 4630618117) (lf 4630618117)) (node (lf 1417361) (lf 765686708812726280) (lf 1417361) (lf 1417361)) (lf 794717) (lf 138548129325072)) (node (node (lf 1171471) (lf 139650057732222) (lf 1171471) (lf 1171471)) (node (lf 101717040758936) (lf 801732000116785190) (lf 101717040758936) (lf 101717040758936)) (lf 1925227) (lf 112163273736268)) (node (node (lf 3691175955) (lf 8265060179407863906358) (lf 3691175955) (lf 3691175955)) (lf 57729796874249) (lf 2089213) (lf 8264825971336519286800)) (node (node (lf 352291) (lf 1004393985764278284) (lf 352291) (lf 352291)) (lf 9003002018649834406036) (lf 3424585) (lf 138550009069592))) (node (node (node (lf 9597689991) (lf 819749701456150568) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740197) (lf 1098953083654602760) (lf 101716973740197) (lf 101716973740197)) (lf 1827023) (lf 94568603738142)) (node (node (lf 113810124955783) (lf 927853684967718988) (lf 113810124955783) (lf 113810124955783)) (node (lf 516127) (lf 134148204118096) (lf 516127) (lf 516127)) (lf 9224480056519836713138) (lf 138550679461942)) (node (node (lf 10330573028832560988180) (lf 1008918479200059468) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 13893197963) (lf 3375377) (lf 102266125287440)) (node (node (lf 8412490009117514285188) (lf 122606285127700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728663) (lf 3490145) (lf 7822338305145354944536))) (node (node (node (lf 92918464454791) (lf 7379517376979811090472) (lf 92918464454791) (lf 92918464454791)) (node (lf 93694038668630720082395158) (lf 76973196771340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990885) (lf 94569275613224)) (node (node (lf 10805715087) (lf 1008906384169500726) (lf 10805715087) (lf 10805715087)) (lf 1597507) (lf 2023543) (lf 1008916274136809539)) (node (node (lf 12550660251) (lf 1135023667752370248) (lf 12550660251) (lf 12550660251)) (lf 100949364644900102929465414) (lf 3490079) (lf 1135007171319611408)) (node (node (lf 22542605918217) (lf 122606553251876) (lf 22542605918217) (lf 22542605918217)) (lf 5973286937) (lf 3482023) (lf 7379454321087469649950)))) (node (node (node (node (lf 1204359) (lf 954862087652933662) (lf 1204359) (lf 1204359)) (node (lf 11611234469) (lf 9002641686692668473352) (lf 11611234469) (lf 11611234469)) (lf 2056415) (lf 756694357259911184)) (node (node (lf 13624270987) (lf 1135020367069954088) (lf 13624270987) (lf 13624270987)) (node (lf 466999) (lf 107762877595716) (lf 466999) (lf 466999)) (lf 7449944167) (lf 112161730093132)) (node (node (lf 117108257235077) (lf 1144030865665278036) (lf 117108257235077) (lf 117108257235077)) (lf 5302198343) (lf 16846315707) (lf 138552693776468)) (node (node (lf 8191210140077751713934) (lf 122606285029384) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1745107) (lf 3424567) (lf 8264852997332330070040))) (node (node (node (lf 11074084997) (lf 1135019266887221278) (lf 11074084997) (lf 11074084997)) (node (lf 1378131176212152338) (lf 828737105206640648) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 15101305045) (lf 927848735823216664)) (node (node (lf 2080514063) (lf 954863188104085558) (lf 2080514063) (lf 2080514063)) (node (lf 105015911211163) (lf 93465468338218) (lf 105015911211163) (lf 105015911211163)) (lf 15772246187) (lf 123158390014048)) (node (node (lf 10268893331) (lf 8265069186607118663734) (lf 10268893331) (lf 10268893331)) (lf 118760746303684) (lf 17047716064) (lf 8264852992934283558928)) (node (node (lf 1400995) (lf 1004410478438940684) (lf 1400995) (lf 1400995)) (lf 729111) (lf 3457359) (lf 1008905282778824728))) (node (node (node (lf 13355835527) (lf 927836092513239080) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 828750301762093068) (lf 134702322573477) (lf 134702322573477)) (lf 12986944728738600517712) (lf 900827138461597726)) (node (node (lf 927828394321764490) (lf 954876382243618894) (lf 927828394321764490) (lf 927828394321764490)) (lf 8523341879) (lf 1675403390463279188) (lf 116560716128340)) (node (node (lf 101715631349909) (lf 1008919578711687246) (lf 101715631349909) (lf 101715631349909)) (lf 59928551661581) (lf 3408153) (lf 954857688666898448)) (node (node (lf 3691323431) (lf 122607895838776) (lf 3691323431) (lf 3691323431)) (lf 2023623) (lf 3195235) (lf 8265069170114444247064))) (node (node (node (lf 92919001325701) (lf 8264961092519480180776) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015777091751) (lf 828750302298963988) (lf 105015777091751) (lf 105015777091751)) (lf 1990891) (lf 102265856000035)) (node (node (lf 720655664502898824) (lf 123157786034272) (lf 720655664502898824) (lf 720655664502898824)) (lf 1663171) (lf 16577880247) (lf 954875282128011340)) (node (node (lf 172045) (lf 1135020369485873228) (lf 172045) (lf 172045)) (lf 113813078204559) (lf 3309861) (lf 1144016569598197776)) (node (node (lf 31338833158153) (lf 122606687469606) (lf 31338833158153) (lf 31338833158153)) (lf 14564368537) (lf 3408249) (lf 8264898036627138740254)))) (node (node (node (node (lf 1335435) (lf 7822239229252087496734) (lf 1335435) (lf 1335435)) (node (lf 7449436199) (lf 6789140484234552836104) (lf 7449436199) (lf 7449436199)) (lf 1728667) (lf 107214464483344)) (node (node (lf 1140957189) (lf 9371954888128416448552) (lf 1140957189) (lf 1140957189)) (node (lf 3825541145) (lf 828752496758816804) (lf 3825541145) (lf 3825541145)) (lf 6912794663) (lf 123156845822019)) (node (node (lf 954846693886673028) (lf 954865387798429750) (lf 954846693886673028) (lf 954846693886673028)) (lf 15503794375) (lf 2089087) (lf 138553499082848)) (node (node (lf 123705863905425) (lf 1004407179635572744) (lf 123705863905425) (lf 123705863905425)) (lf 1744981) (lf 3408193) (lf 6715371531134182948888))) (node (node (node (lf 13221601413) (lf 1135020366398865438) (lf 13221601413) (lf 13221601413)) (node (lf 102816619602099) (lf 882780299124572168) (lf 102816619602099) (lf 102816619602099)) (lf 16980353237) (lf 138548665933848)) (node (node (lf 2080497671) (lf 112162669690956) (lf 2080497671) (lf 2080497671)) (node (lf 1126004372998078618) (lf 101162049732664) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1639370194860933196) (lf 139651064430718)) (node (node (lf 10671546515) (lf 9371900852629469298742) (lf 10671546515) (lf 10671546515)) (lf 118760746303624) (lf 3252619) (lf 6715371526736136437776)) (node (node (lf 1315106069458231330) (lf 122604942639116) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 974871) (lf 3539285) (lf 8264961083723387158552))) (node (node (node (lf 1122313) (lf 1144008874627416104) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 9002749775282748817420) (lf 134702322458773) (lf 134702322458773)) (lf 1585320401457315920) (lf 1008895937332641822)) (node (node (lf 44531361882121) (lf 138552693588052) (lf 44531361882121) (lf 44531361882121)) (lf 140200551866551) (lf 139104664461525) (lf 123157785346115)) (node (node (lf 7969822190145161576596) (lf 1144030866067931220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100344827939107644646129676) (lf 3522841) (lf 819754097892048912)) (node (node (lf 127005875314855) (lf 14966587500) (lf 127005875314855) (lf 127005875314855)) (lf 6510288981) (lf 3211625) (lf 9371900836136794882072))) (node (node (node (lf 110512261177481) (lf 927843789094633512) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802505322675) (lf 828752502127525924) (lf 135802505322675) (lf 135802505322675)) (lf 1876069) (lf 1008898686447255592)) (node (node (lf 10403094675) (lf 1008916279774150728) (lf 10403094675) (lf 10403094675)) (lf 97926681115941660810297348) (lf 7852597305) (lf 1144026468625399884)) (node (node (lf 10551960965571011592206) (lf 9371954907919625748556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 122059683840142) (lf 3424553) (lf 9371864802941729341456)) (node (node (lf 10920940896786378440712) (lf 122607895380024) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1007709) (lf 3539321) (lf 819749700785061918))))) (node (node (node (node (node (lf 155659) (lf 138550009118750) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 122608298082366) (lf 1400875) (lf 1400875)) (lf 1007643) (lf 3383707)) (node (node (lf 1006739467) (lf 7600959370658021179432) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 828760198708920370) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 100067101294627)) (node (node (lf 5704425491) (lf 138552156782668) (lf 5704425491) (lf 5704425491)) (lf 125908377247941) (lf 1693417238545760312) (lf 138552290164803)) (node (node (lf 105014166282383) (lf 1144052857642664014) (lf 105014166282383) (lf 105014166282383)) (lf 53331750412361) (lf 3162419) (lf 1135030261064138768))) (node (node (node (lf 2483101701) (lf 1008908581716361246) (lf 2483101701) (lf 2483101701)) (node (lf 1360121175145234446) (lf 6567788562548890320904) (lf 1360121175145234446) (lf 1360121175145234446)) (lf 1810525) (lf 1008913528579162128)) (node (node (lf 918813498284261508) (lf 113261778665550) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107974297) (lf 90167202086948) (lf 101717107974297) (lf 101717107974297)) (lf 7047258153) (lf 16913031340)) (node (node (lf 2080579607) (lf 1135017069474545718) (lf 2080579607) (lf 2080579607)) (lf 1646665) (lf 17114816703) (lf 6198790635077291409424)) (node (node (lf 123156108083344) (lf 1004384090159480844) (lf 123156108083344) (lf 123156108083344)) (lf 134704470204565) (lf 3547567) (lf 819749700382408728))) (node (node (node (lf 1006706695) (lf 9371954882630858309662) (lf 1006706695) (lf 1006706695)) (node (lf 133603213631667) (lf 74774039298056) (lf 133603213631667) (lf 133603213631667)) (lf 1040479) (lf 756694358199435294)) (node (node (lf 113809185431687) (lf 139650460385406) (lf 113809185431687) (lf 113809185431687)) (node (lf 516151) (lf 7248609360) (lf 516151) (lf 516151)) (lf 7852679219) (lf 1008913531129298998)) (node (node (lf 1253401) (lf 138551888396360) (lf 1253401) (lf 1253401)) (lf 15772262603) (lf 3547567) (lf 1134999474738102288)) (node (node (lf 99517413499013) (lf 1004407180038225934) (lf 99517413499013) (lf 99517413499013)) (lf 1777815) (lf 3375457) (lf 138550948593688))) (node (node (node (lf 40134926016521) (lf 1008905283852566568) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098979476296204436) (lf 828739304632549388) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 106994141370981130044981282) (lf 138551552622622)) (node (node (lf 79724190736521) (lf 918834391621926966) (lf 79724190736521) (lf 79724190736521)) (lf 139650796011678) (lf 1135041812513980596) (lf 139651064479870)) (node (node (lf 253979) (lf 1135019269705793608) (lf 253979) (lf 253979)) (lf 120960037978252) (lf 3408159) (lf 138550545874960)) (node (node (lf 1035927981061849222) (lf 1004407181514620964) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 794713) (lf 3244397) (lf 810740302506950686)))) (node (node (node (node (lf 1204357) (lf 900818892124389406) (lf 1204357) (lf 1204357)) (node (lf 129205167022219) (lf 6789032397843495747592) (lf 129205167022219) (lf 129205167022219)) (lf 2056413) (lf 3539327)) (node (node (lf 11476770955) (lf 1135019267558309928) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 101165807829048) (lf 1515577) (lf 1515577)) (lf 16443547813) (lf 12483657795)) (node (node (lf 99516071190675) (lf 138552291000398) (lf 99516071190675) (lf 99516071190675)) (lf 8412670170696942895236) (lf 16980599027) (lf 138552692867107)) (node (node (lf 8191210140627843104918) (lf 1144052858850623584) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 53331750395921) (lf 3309875) (lf 774706007527112728))) (node (node (node (lf 4630683653) (lf 1135017067863932958) (lf 4630683653) (lf 4630683653)) (node (lf 1384593) (lf 801715505831755784) (lf 1384593) (lf 1384593)) (lf 6241820749) (lf 138551552507920)) (node (node (lf 17043571204107) (lf 102266796605494) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716906541208) (lf 91266445082662) (lf 101716906541208) (lf 101716906541208)) (lf 7449976939) (lf 113262785364046)) (node (node (lf 2080563207) (lf 1135019268497834038) (lf 2080563207) (lf 2080563207)) (lf 99135754527527676485877828) (lf 17114833121) (lf 1134990678644949008)) (node (node (lf 417827) (lf 1004403881369075724) (lf 417827) (lf 417827)) (lf 9002984002601856041108) (lf 3391821) (lf 1144008873553674264))) (node (node (node (lf 11208302727) (lf 102266125484072) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 1098953083654619144) (lf 101716973740181) (lf 101716973740181)) (lf 2089183) (lf 98966986539038)) (node (node (lf 711647915559436422) (lf 1008918478260535372) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1040447) (lf 134148204101736) (lf 1040447) (lf 1040447)) (lf 2007157) (lf 138551552819254)) (node (node (lf 10330573028832560988168) (lf 138552156831820) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1679437) (lf 3457297) (lf 900814493138354192)) (node (node (lf 8412526037914533249156) (lf 1004407180440879124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1827015) (lf 3514795) (lf 8265060162915189489688))) (node (node (node (lf 92919001325703) (lf 7527091329569755938856) (lf 92919001325703) (lf 92919001325703)) (node (lf 93696104730989123407855654) (lf 1098955282677825548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1876163) (lf 107213927809064)) (node (node (lf 9731940489) (lf 138550680387638) (lf 9731940489) (lf 9731940489)) (lf 565315) (lf 1040503) (lf 1008916280780783688)) (node (node (lf 12550627475) (lf 9371954905720602493000) (lf 12550627475) (lf 12550627475)) (lf 100948774286038799349235726) (lf 3522847) (lf 9371765723749927010320)) (node (node (lf 57727112241189) (lf 1004407181648838694) (lf 57727112241189) (lf 57727112241189)) (lf 729113) (lf 3178869) (lf 7527028273677414498334)))) (node (node (node (node (lf 1335431) (lf 1008905283181477918) (lf 1335431) (lf 1335431)) (node (lf 11611234445) (lf 639585919246123016) (lf 11611234445) (lf 11611234445)) (lf 1826971) (lf 94568939913232)) (node (node (lf 13624500363) (lf 8265096200508301541416) (lf 13624500363) (lf 13624500363)) (node (lf 31339772715033) (lf 1098986071956291652) (lf 31339772715033) (lf 31339772715033)) (lf 7047274567) (lf 113262785298510)) (node (node (lf 117110136316053) (lf 138553498959968) (lf 117110136316053) (lf 117110136316053)) (lf 6912811079) (lf 16846250171) (lf 1144030866671910996)) (node (node (lf 88521357598865) (lf 1004392885984198664) (lf 88521357598865) (lf 88521357598865)) (lf 1728707) (lf 3506487) (lf 1134993977716752408))) (node (node (node (lf 13221568645) (lf 9371864810638310735902) (lf 13221568645) (lf 13221568645)) (node (lf 1378164161762451490) (lf 828737105475076104) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 15101305037) (lf 1008889885857439768)) (node (node (lf 43432789811215) (lf 1008906383632629814) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001528610987) (lf 1098971775352045610) (lf 138001528610987) (lf 138001528610987)) (lf 137454725709994) (lf 16912908323)) (node (node (lf 10671562903) (lf 1135020368009478198) (lf 10671562903) (lf 10671562903)) (lf 972888033719779464) (lf 3187075) (lf 1134993977179881488)) (node (node (lf 1466531) (lf 122604942393356) (lf 1466531) (lf 1466531)) (lf 778263) (lf 3375445) (lf 138550545940504))) (node (node (node (lf 11208417415) (lf 954857690277511208) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 87970326118412) (lf 134702322573461) (lf 134702322573461)) (lf 12986944728738600517712) (lf 918841536971112478)) (node (node (lf 927828394321764486) (lf 1008919577772163150) (lf 927828394321764486) (lf 927828394321764486)) (lf 69823216672799) (lf 139104664576213) (lf 116561320296532)) (node (node (lf 101715631349897) (lf 138552291049550) (lf 101715631349897) (lf 101715631349897)) (lf 100344827939109294114947140) (lf 3424537) (lf 1008900884195442704)) (node (node (lf 6912663591) (lf 122608298491966) (lf 6912663591) (lf 6912663591)) (lf 1630359) (lf 3260771) (lf 1135020365996212248))) (node (node (node (lf 110511187370117) (lf 1135007172930224168) (lf 110511187370117) (lf 110511187370117)) (node (lf 135802505339063) (lf 87970862989332) (lf 135802505339063) (lf 135802505339063)) (lf 1925315) (lf 102265856221224)) (node (node (lf 1204243) (lf 16912957620) (lf 1204243) (lf 1204243)) (lf 1613893) (lf 17114783927) (lf 954875284275494988)) (node (node (lf 1279072873453092876) (lf 8265096220299510841420) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 122059683872966) (lf 3326245) (lf 7527172381168909221904)) (node (node (lf 57728185999397) (lf 1004407181917274154) (lf 57728185999397) (lf 57728185999397)) (lf 15101272265) (lf 3424633) (lf 1134999475677626398)))) (node (node (node (node (lf 1597579) (lf 8264961087021922041886) (lf 1597579) (lf 1597579)) (node (lf 7449436175) (lf 738665111048454152) (lf 7449436175) (lf 7449436175)) (lf 2056395) (lf 927848735286345744)) (node (node (lf 5167521805) (lf 1144052855092527144) (lf 5167521805) (lf 5167521805)) (node (lf 466985) (lf 828752498369429540) (lf 466985) (lf 466985)) (lf 16577781927) (lf 123158389948512)) (node (node (lf 954862087250813074) (lf 1008908583326974006) (lf 954862087250813074) (lf 954862087250813074)) (lf 13490512007) (lf 14093884496544902529118) (lf 1144037461594194016)) (node (node (lf 88521290481808) (lf 116007604191240) (lf 88521290481808) (lf 88521290481808)) (lf 64327135043605) (lf 3440961) (lf 837761899868520472))) (node (node (node (lf 11074183301) (lf 8265096195010743402526) (lf 11074183301) (lf 11074183301)) (node (lf 100617462112403) (lf 74773770665992) (lf 100617462112403) (lf 100617462112403)) (lf 16980353229) (lf 138549405089816)) (node (node (lf 5301854223) (lf 113262181318734) (lf 5301854223) (lf 5301854223)) (node (lf 1126004372998013082) (lf 101162318168120) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8523735147) (lf 918841538581725238)) (node (node (lf 12282159251) (lf 1135030263614275638) (lf 12282159251) (lf 12282159251)) (lf 118760746287240) (lf 3285391) (lf 837761899331649552)) (node (node (lf 10773348921001831055364) (lf 122606285078542) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 103367511432038938879508502) (lf 3359063) (lf 1135007171856482328))) (node (node (node (lf 13745036271623) (lf 819754099502661672) (lf 13745036271623) (lf 13745036271623)) (node (lf 828761849185206420) (lf 7231952416195958210572) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101304993) (lf 1008913529518686238)) (node (node (lf 1224988445433233416) (lf 138553498894432) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 140200551866527) (lf 139104664461493) (lf 123158390063200)) (node (node (lf 7969822186296669536392) (lf 138553499009120) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 120960038027460) (lf 3375389) (lf 900818891184865296)) (node (node (lf 127005875298439) (lf 14966587502) (lf 127005875298439) (lf 127005875298439)) (lf 5973385289) (lf 3309929) (lf 1135030261601009688))) (node (node (node (lf 110512261243017) (lf 954865386858905640) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642742935) (lf 90170691747876) (lf 105015642742935) (lf 105015642742935)) (lf 7315726437) (lf 1008898681950724136)) (node (node (lf 12013707411) (lf 138551888347208) (lf 12013707411) (lf 12013707411)) (lf 117111747322053) (lf 1693418338862825560) (lf 954876383787122766)) (node (node (lf 10551960982613777399830) (lf 1144052857508446284) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 999912930287337614) (lf 3162411) (lf 1135020365459341328)) (node (node (lf 11342766245) (lf 122607895412792) (lf 11342766245) (lf 11342766245)) (lf 761883) (lf 3187075) (lf 102266125402142))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144008873956327454) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342130965958639626) (lf 14966161512) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1827037) (lf 3441023)) (node (node (lf 2885787659) (lf 1135017068535021608) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 97867272945714) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315693605) (lf 100067101401142)) (node (node (lf 1677893637) (lf 1144026467618766924) (lf 1677893637) (lf 1677893637)) (lf 117111747289221) (lf 2056315) (lf 138552291123278)) (node (node (lf 105014032031887) (lf 1135030265627541588) (lf 105014032031887) (lf 105014032031887)) (lf 53331750412305) (lf 3195187) (lf 9371954874934276915216))) (node (node (node (lf 1409392645) (lf 138550948642846) (lf 1409392645) (lf 1409392645)) (node (lf 11611218065) (lf 747672310303211528) (lf 11611218065) (lf 11611218065)) (lf 6510321749) (lf 138548129062928)) (node (node (lf 918828891648401546) (lf 123157383315552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107875993) (lf 90167336304676) (lf 101717107875993) (lf 101717107875993)) (lf 7047028777) (lf 100067638165539)) (node (node (lf 3691192343) (lf 9371846809433940754486) (lf 3691192343) (lf 3691192343)) (lf 57729259987013) (lf 17114783935) (lf 774702708455309328)) (node (node (lf 303139) (lf 122606285062156) (lf 303139) (lf 303139)) (lf 9003002018649834406084) (lf 3293509) (lf 102266125352984))) (node (node (node (lf 2617319431) (lf 1144052854421438494) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 74774173515784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778271) (lf 878294296917508126)) (node (node (lf 113810124972175) (lf 1008916279237279816) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228309023) (lf 7382827088) (lf 4228309023) (lf 4228309023)) (lf 16577896691) (lf 138550679355427)) (node (node (lf 31337759285257) (lf 1144024268998164552) (lf 31337759285257) (lf 31337759285257)) (lf 13758980235) (lf 3293449) (lf 98967590404112)) (node (node (lf 125906229502117) (lf 122605076807694) (lf 125906229502117) (lf 125906229502117)) (lf 1728711) (lf 3408225) (lf 1144016570135068696))) (node (node (node (lf 79791760605864921497911300) (lf 138550546071592) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 1098955282677628940) (lf 1499191) (lf 1499191)) (lf 1892581) (lf 1144003926154002462)) (node (node (lf 9731956877) (lf 927841590876684342) (lf 9731956877) (lf 9731956877)) (lf 516153) (lf 1135041812513849524) (lf 918844288233209928)) (node (node (lf 10671579283) (lf 9371864833728054919240) (lf 10671579283) (lf 10671579283)) (lf 1695823) (lf 3440927) (lf 1144013271063314448)) (node (node (lf 1384489) (lf 122606553202724) (lf 1384489) (lf 1384489)) (lf 6510288921) (lf 3342701) (lf 6715371534432717832222)))) (node (node (node (node (lf 1597573) (lf 918833290633904158) (lf 1597573) (lf 1597573)) (node (lf 837764100167843978) (lf 630578719991365640) (lf 837764100167843978) (lf 837764100167843978)) (lf 1810587) (lf 113262784528419)) (node (node (lf 10403045515) (lf 9371864816135868874792) (lf 10403045515) (lf 10403045515)) (node (lf 3825655849) (lf 101165808025656) (lf 3825655849) (lf 3825655849)) (lf 15369543845) (lf 13087752364)) (node (node (lf 117108257235091) (lf 1008922876843917396) (lf 117108257235091) (lf 117108257235091)) (lf 8412670172895966150788) (lf 16980598971) (lf 138552693514324)) (node (node (lf 8191210140627843104910) (lf 1004379691844468744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 53331750363153) (lf 3326259) (lf 810734804546076696))) (node (node (node (lf 9463472261) (lf 7822338308443889827870) (lf 9463472261) (lf 9463472261)) (node (lf 11544101008) (lf 801715507442368520) (lf 11544101008) (lf 11544101008)) (lf 761941) (lf 878288798956634136)) (node (node (lf 1140973579) (lf 918834391085056054) (lf 1140973579) (lf 1140973579)) (node (lf 105015911276715) (lf 1098969576328790054) (lf 105015911276715) (lf 105015911276715)) (lf 7315742763) (lf 123157382692899)) (node (node (lf 3691241495) (lf 9371864823832450269238) (lf 3691241495) (lf 3691241495)) (lf 99135754527527676485877768) (lf 2089185) (lf 9371630615761105649680)) (node (node (lf 1351843) (lf 950363984375562252) (lf 1351843) (lf 1351843)) (lf 729159) (lf 3440973) (lf 927840489486008344))) (node (node (node (lf 10134610055) (lf 900814494748966952) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025331) (lf 639588118269378572) (lf 134702591025331) (lf 134702591025331)) (lf 1826975) (lf 107214464598046)) (node (node (lf 7600770206283894702214) (lf 138552156717132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8523341855) (lf 134148204118124) (lf 8523341855) (lf 8523341855)) (lf 7852679253) (lf 1144021519950659638)) (node (node (lf 10330573028832560971784) (lf 1144026468021420108) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 59928820162629) (lf 3522833) (lf 918828891647868944)) (node (node (lf 8412526040113556504708) (lf 122606553661476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2023647) (lf 3539297) (lf 1135019266484568088))) (node (node (node (lf 110511187370119) (lf 7600878305864728363048) (lf 110511187370119) (lf 110511187370119)) (node (lf 93696104730989123407855638) (lf 1098955282677858316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925351) (lf 819747494782369827)) (node (node (lf 10805715085) (lf 1144014372990861366) (lf 10805715085) (lf 10805715085)) (lf 1614019) (lf 974903) (lf 1144024269602144328)) (node (node (lf 12550627467) (lf 1144052857240010824) (lf 12550627467) (lf 12550627467)) (lf 100949364644900102929465358) (lf 3178789) (lf 1008908580776837136)) (node (node (lf 57728185999399) (lf 122606687420454) (lf 57728185999399) (lf 57728185999399)) (lf 15101272277) (lf 3252619) (lf 7600815249972386922526)))) (node (node (node (node (lf 1597575) (lf 138550545989662) (lf 1597575) (lf 1597575)) (node (lf 11611185293) (lf 666607517010395144) (lf 11611185293) (lf 11611185293)) (lf 1728715) (lf 107213927612432)) (node (node (lf 1155085) (lf 1135023665604886568) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 747687703466000420) (lf 3825655849) (lf 3825655849)) (lf 7047274535) (lf 123156845821987)) (node (node (lf 117110136283269) (lf 1144037462735044704) (lf 117110136283269) (lf 117110136283269)) (lf 98531217785703672605851654) (lf 16980549853) (lf 138553498271779)) (node (node (lf 123705863954585) (lf 1004393985495842824) (lf 123705863954585) (lf 123705863954585)) (lf 1990867) (lf 3350935) (lf 9371657641756916432920))) (node (node (node (lf 10000375941) (lf 7822347315643144585246) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158002606098) (lf 828737105609293832) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16980386013) (lf 1008889885857701912)) (node (node (lf 5301739535) (lf 138550680322102) (lf 5301739535) (lf 5301739535)) (node (lf 855786745484361882) (lf 855785091518414904) (lf 855786745484361882) (lf 855786745484361882)) (lf 200118431989860) (lf 16912908451)) (node (node (lf 10268893319) (lf 8265096208204882935862) (lf 10268893319) (lf 10268893319)) (lf 110514207752328) (lf 3195139) (lf 774711504548462608)) (node (node (lf 1351717) (lf 122604942589964) (lf 1351717) (lf 1351717)) (lf 974919) (lf 3391829) (lf 1144013271600185368))) (node (node (node (lf 13356032135) (lf 1008900885806055464) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 6789140486433576091660) (lf 101716973625493) (lf 101716973625493)) (lf 1585320401457348696) (lf 927848736225869854)) (node (node (lf 927828394254614662) (lf 138552290934862) (lf 927828394254614662) (lf 927828394254614662)) (lf 8523341855) (lf 139104664576181) (lf 123157785346083)) (node (node (lf 6789122479188201341064) (lf 1008922877246570580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100344237589254090412032012) (lf 3473689) (lf 138550009004048)) (node (node (lf 88859811120682653817520134) (lf 14966587472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 2023575) (lf 3309923) (lf 8265096191712208519192))) (node (node (node (lf 92919001391241) (lf 9371765736944066543656) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015642841255) (lf 7010591491709087449108) (lf 105015642841255) (lf 105015642841255)) (lf 1990851) (lf 927848736896958504)) (node (node (lf 3422724115) (lf 139650460450942) (lf 3422724115) (lf 3422724115)) (lf 46734412161093) (lf 16577781943) (lf 1008918479804039244)) (node (node (lf 1302559) (lf 1135023668020805708) (lf 1302559) (lf 1302559)) (lf 999912930287337614) (lf 3162407) (lf 1135017066924408848)) (node (node (lf 57727112224777) (lf 122607492726834) (lf 57727112224777) (lf 57727112224777)) (lf 15101272217) (lf 3449251) (lf 9371702681051725103134)))) (node (node (node (node (lf 1597587) (lf 1135007172259135518) (lf 1597587) (lf 1597587)) (node (lf 7449600039) (lf 738665112659066888) (lf 7449600039) (lf 7449600039)) (lf 1663131) (lf 1008885487810928656)) (node (node (lf 112709673787531) (lf 100067639132214) (lf 112709673787531) (lf 112709673787531)) (node (lf 466969) (lf 828752498637864996) (lf 466969) (lf 466969)) (lf 15503777959) (lf 16912842787)) (node (node (lf 954862087049461892) (lf 138550948839478) (lf 954862087049461892) (lf 954862087049461892)) (lf 15503843527) (lf 14093884496544902398014) (lf 1144037463741677664)) (node (node (lf 123156108132504) (lf 122604673957896) (lf 123156108132504) (lf 123156108132504)) (lf 102762974726248130400632900) (lf 3473729) (lf 8264898033328603856920))) (node (node (node (lf 13221666949) (lf 1135023664933797918) (lf 13221666949) (lf 13221666949)) (node (lf 133602945179827) (lf 74774039101448) (lf 133602945179827) (lf 133602945179827)) (lf 1135030266232471756) (lf 138548666195992)) (node (node (lf 87420906365067) (lf 116560716202068) (lf 87420906365067) (lf 87420906365067)) (node (lf 1126002723126591642) (lf 101162452385848) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8523735143) (lf 927848737836482614)) (node (node (lf 10671546503) (lf 9371954895824997842998) (lf 10671546503) (lf 10671546503)) (lf 5302231115) (lf 3293443) (lf 7600815242275805528080)) (node (node (lf 1315106069256880132) (lf 1004392886386851854) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1827033) (lf 3424599) (lf 9371765728147973521432))) (node (node (node (lf 13745036271621) (lf 102266662354984) (lf 13745036271621) (lf 13745036271621)) (node (lf 1098979476296319140) (lf 828739302619283468) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101272225) (lf 138549068587038)) (node (node (lf 1225023080250851340) (lf 1144037462198173792) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 140200551833759) (lf 139104664330421) (lf 16912957603)) (node (node (lf 7969822190145161576584) (lf 1144037463137697888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 990904631520952460) (lf 3391773) (lf 918833289694380048)) (node (node (lf 819747502366670982) (lf 1004393987374891044) (lf 819747502366670982) (lf 819747502366670982)) (lf 729173) (lf 3342697) (lf 9371954879332323426328))) (node (node (node (lf 6198790635083801870468) (lf 1008908582387449896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 135802505322663) (lf 828753601639153702) (lf 135802505322663) (lf 135802505322663)) (lf 7852597349) (lf 1008913530189774888)) (node (node (lf 7748434236364146507923) (lf 1144024268595511368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125907840344261) (lf 1693418338862825528) (lf 1008919572671742019)) (node (node (lf 10551960982613777399822) (lf 8265096221399022469198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523156041) (lf 3244331) (lf 8265096187314162008080)) (node (node (lf 12416524453) (lf 122607895429176) (lf 12416524453) (lf 12416524453)) (lf 680011) (lf 3219847) (lf 918828892587393054))))) (node (node (node (node (node (lf 1106053) (lf 819754098831573022) (lf 1106053) (lf 1106053)) (node (lf 102815948431499) (lf 14966177896) (lf 102815948431499) (lf 102815948431499)) (lf 1810643) (lf 3473791)) (node (node (lf 80396297311661228071944203) (lf 7822338313941447966760) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9076653869361651826838) (lf 855785095008075832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564549) (lf 12483657763)) (node (node (lf 5704458261) (lf 954876382780489806) (lf 5704458261) (lf 5704458261)) (lf 7822338331541218279556) (lf 8523833459) (lf 1144027568137027662)) (node (node (lf 105014031999119) (lf 9371954912317672259668) (lf 105014031999119) (lf 105014031999119)) (lf 53331750395977) (lf 3227955) (lf 1144052853481914384))) (node (node (node (lf 2483134469) (lf 1144016570537721886) (lf 2483134469) (lf 2483134469)) (node (lf 1417385) (lf 747672312316477448) (lf 1417385) (lf 1417385)) (lf 6510321741) (lf 138549405024272)) (node (node (lf 918828891648401540) (lf 16912908460) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973658265) (lf 1098968476817391652) (lf 101716973658265) (lf 101716973658265)) (lf 13282128667113555558440) (lf 100067638272054)) (node (node (lf 2080563219) (lf 7822338321638029361206) (lf 2080563219) (lf 2080563219)) (lf 57729259970569) (lf 1148555360443547838) (lf 810731505474273296)) (node (node (lf 319523) (lf 1004392886252634124) (lf 319523) (lf 319523)) (lf 8117540287063797563540) (lf 3342663) (lf 1008900884732313624))) (node (node (node (lf 2617368583) (lf 98967590600744) (lf 2617368583) (lf 2617368583)) (node (lf 8929061900174174208146) (lf 1098953083654569992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1843423) (lf 94568603475998)) (node (node (lf 113810124955787) (lf 138551888281672) (lf 113810124955787) (lf 113810124955787)) (node (lf 8523341879) (lf 134148204101712) (lf 8523341879) (lf 8523341879)) (lf 16443662515) (lf 138550680248374)) (node (node (lf 10330428896601853558792) (lf 954875283671515212) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 15772278987) (lf 3391755) (lf 819749699845537808)) (node (node (lf 6641602578041397330052) (lf 122605076840462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 2023635) (lf 3440993) (lf 1135017067461279768))) (node (node (node (lf 84122371432583) (lf 1144013272673927208) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339772796967) (lf 76973062553612) (lf 31339772796967) (lf 31339772796967)) (lf 1925349) (lf 1144021518340046878)) (node (node (lf 9731956873) (lf 954863188640956470) (lf 9731956873) (lf 9731956873)) (lf 21475344440) (lf 1135041811574325428) (lf 927851487487967304)) (node (node (lf 10671579275) (lf 8265096218100487585864) (lf 10671579275) (lf 10671579275)) (lf 61028331806735) (lf 3473695) (lf 8264961079325340647440)) (node (node (lf 31338833174565) (lf 122606553235492) (lf 31338833174565) (lf 31338833174565)) (lf 729161) (lf 3162479) (lf 837761900271173662)))) (node (node (node (node (lf 1138823) (lf 927840489888661534) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 630578721601978376) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1827019) (lf 139651063988259)) (node (node (lf 11476787339) (lf 8265069178910537269288) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 101165808058424) (lf 3825655833) (lf 3825655833)) (lf 134155788124324) (lf 112161729380387)) (node (node (lf 99516071190661) (lf 138552693653588) (lf 99516071190661) (lf 99516071190661)) (lf 1630279) (lf 17114816699) (lf 138552692867139)) (node (node (lf 8191210140627843072142) (lf 1004380791356112904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 696403) (lf 3359031) (lf 7822131139562495524888))) (node (node (node (lf 10000343173) (lf 8265060166213724373022) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 828737103596027912) (lf 1466419) (lf 1466419)) (lf 761933) (lf 918841536568459288)) (node (node (lf 1140973575) (lf 927841590339813430) (lf 1140973575) (lf 1140973575)) (node (lf 138001528610995) (lf 91266847932454) (lf 138001528610995) (lf 138001528610995)) (lf 16846250155) (lf 123157382692931)) (node (node (lf 3691175943) (lf 7822347328837284118582) (lf 3691175943) (lf 3691175943)) (lf 99135754527527676485861384) (lf 2072801) (lf 810734804009205776)) (node (node (lf 1368227) (lf 1004407179904008204) (lf 1368227) (lf 1368227)) (lf 974937) (lf 3359055) (lf 954862087250280472))) (node (node (node (lf 11208351879) (lf 918828893258481704) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 747685508469276684) (lf 99517816152213) (lf 99517816152213)) (lf 1843297) (lf 107214867251230)) (node (node (lf 927820697673220230) (lf 1144026467081896012) (lf 927820697673220230) (lf 927820697673220230)) (lf 4228309023) (lf 7852564565) (lf 113262785413198)) (node (node (lf 88520954912905) (lf 954876383183142990) (lf 88520954912905) (lf 88520954912905)) (lf 59928820162573) (lf 3375385) (lf 927836090902626320)) (node (node (lf 1368103) (lf 122606687879206) (lf 1368103) (lf 1368103)) (lf 1826967) (lf 3162467) (lf 9371864807339775852568))) (node (node (node (lf 84122371432581) (lf 7822239234749645635624) (lf 84122371432581) (lf 84122371432581)) (node (lf 93696104730989123407757334) (lf 1098955282677874700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892547) (lf 819747495654899752)) (node (node (lf 10805715081) (lf 116560716267604) (lf 10805715081) (lf 10805715081)) (lf 1630403) (lf 8523800631) (lf 927853686511222860)) (node (node (lf 221197) (lf 7822347340931912024140) (lf 221197) (lf 221197)) (lf 100949364644899552838074382) (lf 3227941) (lf 138550948528144)) (node (node (lf 57727112241161) (lf 122606687453222) (lf 57727112241161) (lf 57727112241161)) (lf 14564368585) (lf 3375481) (lf 7822176178857304195102)))) (node (node (node (node (lf 1204363) (lf 1144013272002838558) (lf 1204363) (lf 1204363)) (node (lf 95119165653132) (lf 87970057682952) (lf 95119165653132) (lf 95119165653132)) (lf 2056403) (lf 98966986424336)) (node (node (lf 1140957195) (lf 1135030262674751528) (lf 1140957195) (lf 1140957195)) (node (lf 3825655833) (lf 747687705479266340) (lf 3825655833) (lf 3825655833)) (lf 7449927719) (lf 123156846370912)) (node (node (lf 810731505810817156) (lf 139654889635966) (lf 810731505810817156) (lf 810731505810817156)) (lf 13893181639) (lf 139105000128732) (lf 138553498271811)) (node (node (lf 123705863954577) (lf 1004403881100640264) (lf 123705863954577) (lf 123705863954577)) (lf 1728659) (lf 3375425) (lf 774711505085333528))) (node (node (node (lf 11074117765) (lf 8265069173412979130398) (lf 11074117765) (lf 11074117765)) (node (lf 1378164161560985618) (lf 855758701360300040) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 14832804045) (lf 1008913529116033048)) (node (node (lf 2080497675) (lf 1144014372453990454) (lf 2080497675) (lf 2080497675)) (node (lf 1126004372998078634) (lf 882806687403638840) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1639370194860933196) (lf 16912908355)) (node (node (lf 12282175639) (lf 1135023666544410678) (lf 12282175639) (lf 12282175639)) (lf 972888033719779464) (lf 3219847) (lf 810740301567426576)) (node (node (lf 1315073083908046852) (lf 122604942622732) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 581655) (lf 3424597) (lf 7822239225953552613400))) (node (node (node (lf 7305658333200028598407) (lf 138550009200680) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 738667311682322444) (lf 134702591025317) (lf 134702591025317)) (lf 1585320401457348688) (lf 954870333990141982)) (node (node (lf 1187857) (lf 1008922876307046484) (lf 1187857) (lf 1187857)) (lf 105015911309471) (lf 134706483601589) (lf 123157785895008)) (node (node (lf 7969714099905612644488) (lf 138552693702740) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100344827939109294114947084) (lf 3490073) (lf 1144008873016803344)) (node (node (lf 100616656707719) (lf 14966587496) (lf 100616656707719) (lf 100616656707719)) (lf 9076798002143725928598) (lf 3342691) (lf 1135023664531144728))) (node (node (node (lf 110511187435657) (lf 918836589839876136) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015642841239) (lf 747687708834709540) (lf 105015642841239) (lf 105015642841239)) (lf 8929278100447367282850) (lf 1008898681950502947)) (node (node (lf 3422740499) (lf 918844287226576968) (lf 3422740499) (lf 3422740499)) (lf 55531042086981) (lf 1144050111280365750) (lf 138552156905548)) (node (node (lf 17044242358287) (lf 9371900864724097204300) (lf 17044242358287) (lf 17044242358287)) (lf 122059683872910) (lf 3211559) (lf 1135019265947697168)) (node (node (lf 57728185999369) (lf 1004407182856798264) (lf 57728185999369) (lf 57728185999369)) (lf 14564270233) (lf 3506553) (lf 98967590518814)))) (node (node (node (node (lf 7158066364012550996100) (lf 9371765731446508404766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449403407) (lf 738665113061720072) (lf 7449403407) (lf 7449403407)) (lf 2056347) (lf 1008895936393117712)) (node (node (lf 112709673787525) (lf 12483723436) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825541145) (lf 90166933454884) (lf 3825541145) (lf 3825541145)) (lf 135255433986214) (lf 16912842915)) (node (node (lf 954862087250813060) (lf 1144016572148334646) (lf 954862087250813060) (lf 954862087250813060)) (lf 13893165191) (lf 14093884496544365527102) (lf 139654889496702)) (node (node (lf 123156108132496) (lf 122604674154504) (lf 123156108132496) (lf 123156108132496)) (lf 102762089264516544363790356) (lf 3506497) (lf 1134999475274973208))) (node (node (node (lf 13221798021) (lf 9371900839435329765406) (lf 13221798021) (lf 13221798021)) (node (lf 102816485367955) (lf 74774173319176) (lf 102816485367955) (lf 102816485367955)) (lf 794719) (lf 138551552573464)) (node (node (lf 113809185431691) (lf 123157785968736) (lf 113809185431691) (lf 113809185431691)) (node (lf 9224227823600260169882) (lf 101162318364728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8523735119) (lf 1008906378532012067)) (node (node (lf 12282224791) (lf 1144052856032051254) (lf 12282224791) (lf 12282224791)) (lf 5167996939) (lf 3326211) (lf 7822176171160722800656)) (node (node (lf 99517413531813) (lf 1004393985898496014) (lf 99517413531813) (lf 99517413531813)) (lf 1777863) (lf 3539287) (lf 954865385785163800))) (node (node (node (lf 22541666230281) (lf 918833291304992808) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098979476296319124) (lf 828739304229896204) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1013431976714764448) (lf 138549405138974)) (node (node (lf 1225023080250851336) (lf 139654889570430) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 139650796044470) (lf 134705544077493) (lf 16913031354)) (node (node (lf 7969822190145161560200) (lf 139654889685118) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 112713499443340) (lf 3440925) (lf 927840488949137424)) (node (node (lf 1035927981128999074) (lf 1004400584444756004) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5973385241) (lf 3178861) (lf 1144052854018785304))) (node (node (node (lf 7379382255801213173892) (lf 138550948724776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7010591510958326464662) (lf 882796797167697958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 138549740724264)) (node (node (lf 1220629) (lf 954875283268862028) (lf 1220629) (lf 1220629)) (lf 112713432342661) (lf 1693418338862694456) (lf 1008919579315667022)) (node (node (lf 10551960982613777367054) (lf 1135023668155023438) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412365) (lf 3359023) (lf 1135023663994273808)) (node (node (lf 11342749833) (lf 122608297836606) (lf 11342749833) (lf 11342749833)) (lf 1007699) (lf 3416479) (lf 954857689606422558))))))
set_option maxRecDepth 524288 in
private def p17787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213c429838f167e03fc42382a302b2057c1fb805900de2134183838705ea2a2419784f907392cfe1c78849026e10fc59385c50bfe16d41f1839f05ea211c42682a3167b01dc57c4b3b880a2124588cb1110952ce657a85f080cf01bc033801e966f0e3c17a839c966b180c2c74b338bca17ba2ddc6030b760eea2dbc4030b6d2cc62d185a0965f181c2d8c5e90b612cb6030814a9093212442a852f10ad212642b8849164a14a442c4b2b820e0522594c163088a0f8c21484550b86180c2b08ad6964f0f8c2148454964b0a44591c2c71643110c58fc3e30852115458ec5c90b96167c17340f784d609bc07b823695b7113416d8ada8753044c1d44b1b886a215a58cc39508410cb61da832c962f0f841c684528b1310a42c4499b8b2e167c30185cb0ac217244cd817a88cb0e442324b158b12048c2e6817b0ad7168c2b54b138866117a588c2d715b52c3e2b2826d15fb17d42c84af788520f942c48ae3829228fe2e38a3d8bea154a2bbc6030aed28e611782b8946f165c2cf86030b9615842e4817b07f611522a0c5410c011a3e34785609457112c28782db0a4d28a61c883a8874b0bec1d24a2587220e9250bc5cb0b912856571814894270a3c173499d888a02c40bf499b87621152464c5a30b991ff611c82b48d2308e415c468f8c06170a2bbc4430ac218042bb45ed82ce02f40c4457d87be0e3c2be45e78b86179630186008bc708e414145d7888613bc163851c8b6f110c27782d30a39169616b813f15b516261f284548b0f0c5c19c45858bea16da2c1c42d071e0f641d08af715a915f61d081490af716d42ff85508aef05ec1dc851c8aeb04dc0ac45698b9615a22b7c2c102f515662ff855c8aaf17242e585f68a8715842a0c6030b2d14ee09b84f3050514e60998ada8a6f111c58745358872215a299c43705f60e9a24ec29d07d6052a24dc49d09360f5a254c5f70b96155a053c2470ad9028607280a0814b029400480a688e702441b880cb009a0f5a232c431075111862b785ed0bc612d21b1c08f041d0d7e2e085a4830f061c2b642f98636007a175c2eb07360be219dc4ab09690c3601e8afc84cf05b40b5801e84ab0fbc1d442478bf6160a11ac5430ab108762558491043312d423185df0bf6173a106c2ed0619082e02a83d683fb013c0f041c78a8217920c3c5fb0ae9035623185410bad021600b8207048d01060fd81ad00820724232846703f90106003800903c211b41074025810a00941af8a40804b00940fd8255142a02140d6848b09520722012ca25004a0102023c53b0b11010651b821d147d00960128219145100961b18a41091628940d38255142a02140e38a2f035a082c0e481cd03ca094451d8a2b01ea099c0208081011e022c5098a0d008e009419d85770a6e14d42c2800508c208d2020ca15145603d40d3899b133a083c106847309620ac451f82310b0a14dc2bb833b043e0104509801f01fa0f4c0c3837301a9082e51e81ad001200dc01f820f141a28e407d8351041628fa25cc2ed007e123418443658bf615ea12ac03b010a071c0d68365039a122c12a8a4086cb09645208363810a0d7e0e38255945e13e451d41fd83c2003c10740fb86c610241af4085835a08541088a3d141a28a425680850bce12e451c848d04aa072c0fd81fd144a28bc51d8365142a03ec08e83a309f2290207dc1a901e603ec5158267040a15f42f685870461095651e8215141a084451480850d1e12b40d48255049e09645178a2b1482130c102857d0a72161c1488232897308545068a3d06a2120c1088a29010a12b40d484b90bbe14cc2bd82048433086451245e780761a3a0e3c5e7038d1a3e0b88a148bcf00ec50a84a9806e0d960b88a0c838f07f41b28a39035a071c0e482550492095c23c8a151456290407a839b0356130c26885eb0a66160c11b4365835a00fc24681c88433086451f420b8d22086410f8a291426082c047820c841728fc51e84b10952267410587fd06ca289410e8a37055a28ac2f388ad05b2285c4678051097e0dcc46445e78d1e099c0e88a2f109e07f450d8485096e06e4260c5e30bda15ba1b2c4b10ffa082c51f8a3d095211b4348804f03c607845888a3703f6286c51d8485092212dc2ef822b0a66033c2f3836505961302588c04f142f0b5c06580e9142d1ff651f899d14260ddc11088c9146e12fc05d88cf05b61ff2587c43107da117a586c54901a7180c2b040d181a2003c069479985360a4414e8798961713ac2808b0985ce17cc2fa859a960f111c1f9845e960b111c1c883ed07ad2ba62248ae89607022c10980a0935b26b44d783d6895f12bc1074b018a26144423b4aff82ce007a19dc49503a90cd619d83bf06692bf617683a309120c3257dc3f702b52be61fb815c95ef171457ac5ff0b69157e216839f02e616dc2fa855e95e710a40b9845315e315742ff85c495df0cf41aa4aed854e044c0ad43b387720ecc28e4aeb888e2ba618b837886eb0c5c223837495cf143428b4ae586820d6a571c5610c06153a570c51d15bf15a42e58608856f12c4210415f82be0f0c0aa42b5856e107c15a4add888a058c56b4adb82d2062a19bc07b066d2b661f5829709fd2b5e1628ad295ab10fc1ec842508a92b4e096817a95a3109c1c58354959f109c21f838b08a30f94228424581f609120ddc1a50375) (ReplayFast.packedGroup 6 0x6a60d48204834b06940dc41bd834a06f21b5c44106d50e861c783a0873b0e3c1ce4457887e115a28ec4430a3905e6222817882ff11140bf451f8886147a28dc4430a350dbe220836e86d311041b4436d88820db20dbc1a5036d14fe2fe853e8b7f17f42f0454b8bd2152a18ac5f5062915e62fa85788b5717d42f940878bfe021a2cac5ff0b5515fe301857e83ab16540ea45bd8b2a17722a2c5c10a89169e2fd85a688c7174c23145a78b9e118a2a3c5d508c514fe2e88462877716fc1dd43158b7a0eea0eac5a70629021e2a38086800b14fc00241a7834e075229cc12d02f711140bd4453887e114a1d2c3ef086e0e92290c4430a4113262768ad8895f113429c436383620d8a0fec1af03f90e5e0d884ae839b06b40e641cb835a072a185c2ed06150e561ca84c881fb0e5c07e41c9835a07220f1c1af03c5117e223845e83c306bc0f041df835e077a0eec1af03b90e9e1c883a687570e441d5430785da0c1a184c2ed06110c861778320841f06c4107437788920dda1b9c44906e50de6224837886f711241bd45278896149a012c025143509160d98244831f11340c74189889a06220c5c44d03150636226818c96c30fcc589466b85ae19aa020c21100810646226819088a30f9421f814b147e11425afc34106c117b622685ec9627111c5894589887e16225aec0bd0182007a2b0c6030ac2168a5adc13315b5115621f8454852b0a5427684fe96b316842984b57832a14525aac447032a14e25a9c43306b52d4622785308a870a8c0898542969f1114091817a969b15041734b4b81fe28a25a4c4a50a012d1e206841f0a2d16a62fa85a88b9728fc0a345a18b4214a42e54b4585860b9a2e5c0310a5e22fc14d85c9887e2c9c2e485cb0b3e215c4614b438a0217bc300c6030886180428e4b418aae140259fc09b14a52cee14a8b3989da14021d4c3f107512c7e04f801e873f0e3c1cf4b07820e15f20aac44502a9214e22282e70b2e166c30185f50ac217cc0bd884d877214022c8c5650bea1644426484b8b5e15222dac42f0b69168629785a09093066458345a18a5200c42d08b1f109223722aec2cd09d60a6c222812310a61572424c2cd09d60a6c0b184451092215c301859b0ac215742fa817d076217cc05480bb0a02212c469453d800a170429e453b85b214ea595c42902c62c562228b14875313741d4456f888a15ba58fc5a1163e00c22b7c4e9077215bc1414b1f85362b5e16488c895a71d1c04d88ac85a711141698ad2944f0e3c07f83a08b47111456b45a18a5e16822a6c5a30a99287e5228a1f03d6289a2d7c6030b5d21462868690829b0b2c4284147829a0ec40a342d185a2213258dca3d0b352c461d883af04dd0e961c883a495c3026c1c080dc8a670e4429945a18a52168229dc2390a75232621f8b1e84ab0e4421c84dd04a921662798a2a90af0b2c173484f87be2caa1d4c39108720ea22d0c50d0062168446e8805053610fc59381690b92172c2cf884f0572215c11c88a890af10fc59385c90b96167c42a8851858622da427c2c105cd168601885a110a20b2c221884f10012146221850d02d20ae4117885104720b2c01888550b3e172c2e48b271149215614d82e690a30b2c42880308b1f09b42c788538c06211a428c29b09d6110c42788b305ce165c301858f03a209aa427c29b163d1686018829b08860b042d082d7109d168616080310536110c2d0884f963e20022d0c2c100620a6c275844302d22124301858f0b420b9c2cf85cb0b922c9c45987a7024a21360e8826e8b430b0422184eb0062212430186010a42163c14d85a1030612fc173859f0b96172459388b311a6074413783b11616212e2528ae911891686099844d031208b422184eb0062212430186010a420a6c06284bf05ce234c2d088c9164d212614d88478b2e0b9a2c0c5e90b011f8621d85168a770a8c29d479787220ea22a9c4430aa50a061f58280806300c442b4735967213fa018c52f006119ae226813f02d20642334c4390a2d16d604d81728b4b0d0421040319096212401884f30896169428785268063212c42c88570a1a0b2c2d28849108e08e415c81690061169642582c110920b5c018455d8ac218040bd84030a3900c63f08855087e00c44248669033a10a45938163026e266c2e186030ac205f405480bb10a20b9c224828b108e0de411c83d1063e0c740f082848503052425484fe84ff09fc1ea8280865b0cb427d455395c205ea2a1c13707e2056229ac40b081a0ae228ac44d0b4905560bd806f8a860b9a018c8570a5e215421f8b270b86180c2b080310f2e01bc3f0816302460b240bd406f9092113409f8b10806321540378849026e215c28a855302aa211c4248669109614d411c803104b5154e42482a3108d145621f8b270b8a17fc2da842907c6145229ac23904be096c26d81c88a2b03fc425850d108e044c429838f0742132c28b406f9636215421f83e3164e171c2fa85530a6a01bc42a843f164e17142ff855d109204dc59d87e102c6215c39a8423109210ec427809b02e6145407f884b108e08e4151825e80df215421f8b270b8e17d42a983e300de14d63cb829d0cd60524083853510a519ae090812316761f82037c85500de215a2f1c2d90bc501be21f8b27109204dc2e385f50b5217142ff85b507c6108c335843b0872)) (q (ReplayFast.packedGroup 6 0x2ee415d8bc713e6086c4e14bcd81a226ec11089d28277042c09d44b7895612da5e2c2cb089611341648bc705861a4440f49eb978a27aa348c41308221a425e5cbcb03ee07c44f24bcb933e07cc4c94bc983e6275a5e2c1dd0096267a5e1c44b089a0ab41704bc185ca27424ecc229177505160a2840f845226da0a2c40f028a27344ed89b393b212ac4d94bbb93a626de223844d033d26ce554834f13a926c6225844d05c5269e2098411079a112c1e7844d05720a14171440f8822101420789a69353104420289a78a2e2eea207c40f082610441288211057926860ed8284881f06fc20781bf089221e422687e7088e21f459581630f3621fc1d4887b15aa170c06980bb02f9103e225844d1789039e224844d01ce0342186c44b089a0b820d3c045034d06965e082e2828b269c0a283cb079a112c1e7844d077a2f240d28573038e2f0c10989b7135a12144d089a9137212ac171827504e2096c12e89b7081e101425b89b306c20d3418689b09343084c5e589a1043e26e25e5c449089a08a40684bc3979211242268bb9135e27cc501821b1786270a5dcc44b089a2ee41714bc9882610441608bc7057208e416482c308961134165881e978f0b24225844d09030b2c41341a5834a12042428a04978b1f9c1668880978703940684bc1854606725dfc2a302b92ee65dc82e0934f05144d38447089a27345dec0ed033d051610881449777112c223853084d7058c2148172828b05141358447089a03bc0cf4145842a09ac0df84130822051415e887f0822111c1e7844d080a0ef428b8257134709644c6c15b033905164c68411079e10141de824f04a209244d1851702b626ac0a2879e9773104c2088239057909ae10a89a4836f009c0db426984d60ee413443a384ba0e8c12d4bb7804606ea5b3c055009e0dea554c485145a130425b4a3f892212045d78a2d804e06ea071c3f503322c4a016c02d01c628fa23dc31d06e50d6e21b834106060d6a229c3e10706114a07cc0f9011a007a119c3e10465087623d821c8d1f0f841888383097e08cc5b385c2875b0eb41db84530d1e05ea304c6070c1216c450b8369075a114a50ac6c30c6e28543844a23945a07d40f58a22945b2aa40f48a2c976b060404680ca976707440184b5d8e92026c45c41c18382136c12e4b418a9a1732070c09b01c12c5e1f1845495ff109c2294039807228fe04480a28a7f0f941c68061046628fc57644a78a7e129a2decb4108a5155e26585568a6716f425343a58b5628f457f428187de0e9429984cb01fe0a020a4c3eb02912bfe1f584c9162e0522140c4ed050106361a4801e827b0fbc299413982722d7409c818f031a04f457f4bb18112033a5d7c4a70b7a15ca5d6c1690319155e26485570b11059618f80c306f5001624980048273059409c818a946f109451b484d82ca21322edc4a700ca15142ed4539820e0f7c0b18538960f0fcc19c4a15885a04945834539825a285429c41cd8076122c0e64ba587c62e925d5c123142a2d3a5d4c521166614025d3c3f908a9179e29085e708a52e961ee83eb0fa92b8e5718ace974704940a44ba185ea0e7a5cfc4eb09da24e25cec4ff0aae114a5cdc4eb09da24f21cbc3eb0b5628f428083b90291075615c83970569022e04581d48503049414044b180f60a9409b8af8853f04b4258411f853e017c0a3411b88760d6a005c11f0016046a2e7c38b0136173a2eac1070ba915862b085c29733143c4cec4f30a4d164e178842089c3122c27040df80c6037a258c2cf1339024e2588093041d15a62c98afd0ad20b4e30282d2972f05a44284b9589d613fa0eac467041d00160ea80049727143c15c4b91803e059e0b380c703112e3e0b1817a86430c841eb4b8d87ea2c4a5bccb7902f12e2e058817c971301ec1fa8339066a0c342464af195e211525c3c5f7142e11525c2c31706e52e0e01c8306970300e4185c489061517d618885f496ff030c00f4a37946e0e825bec4a516750cb603184a506592dee03a815e872b090c1ca448d877e0f4c0ad420d891a08325bcc3b706d52dde0928297109d2dd616e818a8e6b1cd41d04b7389960e825b8c31709c92dbe27982dd0a4d01fe024807e8acf16c42b34a278996289a5b6c3b909fd2dae01c830a96d30d0c23b4b678b5e17945b3423d89e208f41ca4b6786d2146e200851a96cb100c28e45b781a61794169c5b705a52d8e23b8af7868e0dca2ecc66b0152037a2dfc4ab08f6129c25b85bf0bb112a657684a915ed266e0b48190827704ec4cd4b4b95da12a42644b3989d61472593c4eb097e148258bc4cb16952bde14b8b3895e70c5c1bd4345868a0d72576c125052e052a29fc53f0bb12b6601983068bbb0d0c21041418282177251bcaf50b8a115250dc18902d20b7a4cdc23b01f9139e244830889cb0d041b9446989ce11a4272484d827203f22bdc42f020e213c17a857a8c0714f42a345ff947a16ac1f5884d109d17f628785268bf7052c51e85c7046517d619e83688be708e413f457b8af60e7a2f4c02f00660e9a2f0c4cb01fe0eaa2eec13b003d175621f8af68ba710fc51b45d1887e266a2afc38f0abd173e21f8af285a313bc16845c1887e2c5a22cc43f164d0cee23d833a810b0064042423787e22bb20bec44502f908ce21f8458846306ac1194205835608da0dcc1ab0461) (ReplayFast.packedGroup 6 0x138a4c8cabf153a07d4519427784f209dc1eb496787ba0f9c4b34609867a0dfc25f86090a41263e10385e2931b0dfc57f40bf817e2dfa441c20705751b96069829e893309b413782050932103a169c56505a51a4614b84ed0b562bf4264826d099608bc12f460195e626022f1c1d7003d177e1c3838b0eb515c605880dc8acf049457145458916138a004c1ad04b5001e0038009019515061f9858682ff02c4164806f02fd140e166849f07622c2a1b5c56706d511b606985e508d913f6091829d093d12a627a831d1609127e27582cd05ce05542cb84030c0111b6166846b9672100c5a7446181ba1524209c0d30bca05f42018b38847f0fac14e850082630bbc1c983d681fb08fc09880fc882304d402b41af836606bc1424213826e084c0ae440f808e118a1e7c137177d0f3627e83af0a050f2e09b8075054a05721dec2a716f50e0e206845e86d30efc22f433b888617942dd83ff16710cde22f83bf07860dec20e8188861b10ac5d042b187d62d2a138c3eb0951095e1f58aec84a304fc5ba424f85ae2e5a020c3ed0081073612c81cc831b0de41bb831f0319092e1c1831106d1092627985e2844304dc03d8236843f05a4226850d0876108210dc1690311084e1e0828484230bb41788b52841f0fb42188a2483b7076c50f81ef03ea2a5a0fbc2ed08ea11ac1f883a7144a044c27141db948a2abc0f48aa483930ee40bd41458562108208dc3f705da0bbc19b40e589e60392079c50d084103be077837f070e1b9a077c6ef07061b92076c2ed05e2046a075c2ed05de01dc1fb833281cf0bc4177837281cb04dc1eb40a78df21bb417a871280fb0a740a44065837e0972021c0bf06920dea020c431074d00de1fc8403162900d646f84bf11a9003e225844d0082010c00780a7006e0194073822b05c62ee411c825b006a2c0a032c9a9006e003c0fd804304a2269a01bc04100fa26a401b800f00fa010407280650289039603e8030806f00dc077408b836606c415e400f888e104422584050a62145c225800f089a0a84021841308220934079400f808201f400780ed0459003e020807d001e0196075822c801f003c020807d045a035c072808b0392076c03289dd137a087c4f4406587960ef419c848513aa264401181bb0ae21514032832913da271410f8a0680cb112422687e91106019405d8045137d076e4f78a09043e271a0e4c1c913ba27940f78992839307244ca81eb133d07260f481f513d9003e021807d08261044225844d03920b8c0ef81dd08da003c10782ba8393010c209844b088e09c442885308117010c020807d0826104401b82490392022c15e41a585ce15042904043889611341708bc700860102077c48b0391039e5e089d2814f0104223844d1779010e5dd80ed13a501060538043008226ec4e8807d0892113406880e71322275c0fb81da808326dc0d280a7008601f407480ef138627044c78041137a07c40edc22b00610696053804303b606944db41db814e2f020d2c0e905ca2702053c043088e113405389bb033a01f42258447054e2d62053c0a7082610440ed82b9049606944d281711391076e0538bc713a6069607489b6814f029c12b89a8814f010c224844d014e27344de815381d20342053c04300fa112c22681a51376029c4c78153006207a44df827105c5069603e84490896113407382e301a209c415080e9139e26440f480308343130c10240438896111c021853081e70b8c15c4043808603cc0d084130822111c2268405033a05440d282b9049a145a0d2c3cb079a0f3c1de8bc7135a05c44e541a18896111c22681a482a71134150844b05c5029e223844d02a603bc0d04041882610444db80ef014e093c18682bd0082269a021c04301e5029e22383cf089a0ef44c64043808601f42098411136e03bc053830d057a269c020822b028a00c20dbc23905c505165e5814513c1010e02189af044226e2021c043136d05164cb81f513f1010e07780d7028a06d40138bc513fe27dc4cc8a011796010c19481b700ca15142b8414581de01f44d4822b006205145e589e0828b111c1e7844d077a268a079c9a50896111c0798531082610440a289b113a62f1c0b882b9049627220a2c07d05421682079c9a5089611344e882e513a62ee45e182e1134e01044e689db179226ca053cbc3177101f603e821b1772029c4fe8211042627844fd89ab090a12ac01384610379029e10d8bb90422029c10d8bb9081e0f3c1e6807d17860a140d8844d08960b841038265028a096c4ef89e913ce127c23781db17962794017833b003e177c07982470371127e0f281e100962f2a053c40f079e0f3403e821b17722f0c14281b1089a112c170820704ca05140f281b503e6096c1098bcb009600bc0f0846f003e28144da89f501e6121401381b9014e06f210dc40f00fa0514348821b178e27dc4f181f31401103e03e814508961134171821b093e0b9420789d0893f07944fb89e303ce07cc0f889ea8437104c208821105762f1c4ec407d80fa086c5e28a02843701f45038145089611341718bb904e208444f881eb13d101f62268449045203440a281e508220f2c1e6844b088e101410d81b1042226dc4f982e305c209c415182090a62127c28b84db09aa11dc00a800d00fa273c4e681e9132127ce4db844d08922f3210dc4130822))) (q (q (ReplayFast.packedGroup 6 0xcaa340c4eb0d0214041fc8b868d0313ac5a140fd821603f20bbc5e5142e05da33fcb3110ad19a611485a08beb137423245eb89961192269c4d307291646294895c88c7058c0be4461836606c415a43a189ba19a203cc12300f10b5616a817c86eb04b416785910b450da65cc853086cf0c141ae404789ae08f2021c3e716f900ce019817500861464166804706ce0da415383750522089c45a4369939a0da21bac2e3150d0da624f8123025a1eea1b3c04700860b3401982a106d2150c25885eb07ea11141e580ff171a0dd411c846302c611841ee842d0162104c2ad85b30b6a0e841b388cc88c325a44ba80b101360e242304463844e1d521bac76f1286255c231894b07ce058c1ba43698bea0a7402380330542010c16684eb0bd61f0c11c867f0e5602c4209855b02c605f43d4856b037e182c12d852101fe12fc2da87d306d21f3233fc5f5053a011c11287a88beb011c02185f5093e048c11589b08beb010c28c804700660a84298854307ea169c25883cb16260c1c54489af07f5118e4a1899712950fee3bf877505ea1dda1b3c4cb00c9011e02383bd008e010c1b389c110e50d9e2f5804700860b3427582e7093e140c2cb812d094a17944918521132a12fc4994177974e2ce207ec16b01f9011e02182cd0066011c145829b053a1e7c2a18137112a0f742f583f5088a03fc087810b02c60fd4340867f1626222c0bb856302fa02a405d818d112105de216855915ea16d45d08743167a2212023c043059a13ac28c803305ce127c4e185030b2e16642cf83b10246049c23e85e50826156450b8b390a4202a40bb83f90a12141c22a8047054614c41fa845f15162a3c2228b1308120d9c07f837707f625c2023c491015209943ed879f0f8618e431e84a50472118c3e3804715d606e454283670fa517ae02185538a3214c21dec29b052221ca021c043077a0a442a9852d127d169e038810f02bd154e1de829d05360a2c021803302c614b44af889b0fbe08e425883f50a860b244b68445079626241f380ff0f0e10b4058817d0ac6237c57a8b7300c90ef60218163077a14b44d6893e877b058c0218033077a0fd42a182a3088a03fc2968989085a2c4c4bd82c905ce16642ac8a8b151e0fee1a78172877b058c02182c90a5a1f7c1f58bab020e14dc4c440f18b4e17aa021c04301e224ec16cc12d058a0a440b1815481e3010c4c585fd12b501a60b182c9053a048c0aa4043808601a4019816308b2170c2e280d30ab22b74164817d01522b5c14d887301621da403a83bd01fe09ac04a80f080d30b244e6806f139a0f8c58e845507f62d3c2d187ba80870b6429884590b9a2cc42e180d302c600cc151813709e606bc29d86df059205f4173829b10fe02ec05889530ede26d41e5810f02160efc021806885b30b642a987de85b313cc2a982d90f8516164c9817c8aeb14ec298455385922caa24cc29105cd11b617a8868888b0a8c2ba442b809e032a1bec37d0be900ce24c80330a6100de1f182cd09d6048c23680370b8610ac2a940338066240c2198585088a1eca2c2c4990a6e243c48b829d0af7048c236854f109d157e1e28420893312644758291058a04b4296891307c6174c17344998bfa23ca234c29d17550da6219836909c911161fa845e86070c0c107442b87f6115218ac3e317390b4e1d88b6c806700cc479403d859205f2019c03d006614dc4894033806623ca03cc163059205ea019c033007b109c1f184550b86034c2278add11d617f42984033921e01e401983dd11f61ecc14e81230af500ce03c891311f60bd435986b702c610ac1ee838f088a00cc26684cf0a5a245c27582cd007a23ac148812d05a615a42a98585062a14241cf8103093100f647d82f507ea058c1ee8137007a0a2c14d815d02b2219403a80ff0ec60dd604d855e807b14b4453803d02f3089c432403d922e271c47d403391f60bd41fa846906962a4c4e4852d060e16cc48b8033007a034c1668157024205ea03cc90f06ea002c21587b3020e058c14e812300fa29c42a785510556034c2ac81790b6a05cc0548763012a01e407843759226058c1ba88eb052226b6162812d02a90dd62588865053614b448b82cd135a0fdc22f840901520dd405d890a939f14b448b49cd85220a743dd49cb853621924e1c2cd138527261ee842b0739271e2528502938b0ee44d549c389d6127c1d889aa938304b424f49bf930e0ea448a49bd85360a4443849bb816226e616a84128bfb13cc16cc2d90bf926de09b82a502b526d61528b7a9367136c26a847686570f9c21582f5073a13e41954995932a104a4d8c72b135f0b3405889ad85ce104c2cb49ab961213fa4d4c38115dd269e5808420934b0a44096817e934708e4032446587da11924cfc12302fd0be617782f8933308e4150825e932f0bd44ab41df853a0fac27582cd03bd26560548aea93272c3406e44d989da0a4427f406980d2007a0dbc2bd036e0aea235ca3d0b360b9a0a0c0d30bca11aa061c4d90a2d01a60a081d700d2030c18f80568e6b11bc23a84f70261178e1ee8734841b012406541cb8bca148201fc03f041900ee01d81ca83bf13fc2f780d30bca2d945a741dd89ea0a120e6c1cd0972083a029c1dd03be014c24d44e387da1194273804087870f041e1828288e30f0c1e08285035e178a233c46708e2) (ReplayFast.packedGroup 6 0x27ac2b5860b1672148428280350682157c18dc16d13b90c661fa81951625014e05c83f51626233401f87550712014a14fc3e30a262732071c80301c60674359421b853e22d2071c8030f52048c3aa829d02fd02e646080e3034e200c05c839d11b5038e46f80b909d6236c0cc80e3007e0e744668803066e27c45aa88d501520b04188833d006a275a0bec52d11b502e622c85c301a6086c0c98803165222d409b88c102c6173459885c515ea1a8434e82c902fa21545c788a7015202ec05c8031024e14ec15188d500ea237c11b857703922364283850900520de407f848c843711642e185e50d66200c09988c1034e12bc10d88df0582031401a89ac83b70e2404d857080a71d5422f8433119a029459f403f8af6129c2fa803f0a5e00ca01fcb61007e02941fa84470a5e117c20388c10eaa200c46688a702662d5c04d880b00a622d45d98a4e807f14645b088490a6e01dc2048435045600c45c28b07066a0c6418d803f03c200d40ed45f58a5e167e29688de8af714bc46344a78a5e14b429b84a70b3e0a7446f88030af623622cfc0330f15129e3d488df053a23644608515116a0b1c2358b768643133c26684a6858b0b2416242bf853a0b12105c20b06410ade15b82be898f02244ee436d88762b92122c4c704890d6e54081f314ed0bae04d8584858b058c1ef89d08527049414941a1886e0d6a0c2c7a9116a200c16288d881a312fc1b6408d830a02344ee80d0805700ac17540f581ea0682050c0890141095612a87cf13ee20cc2fa8977120a27f44bc84590b86034c56e892d0546173459883dd119e253411c82c910aa22344db806504b6132c2cf45f584aa1f3c4bd83a9120909564fb883302c60fac234825512ca27dc419812307d60a740a1897b0bea25e40ce85fb0d661de212ac97b13fe03fc083825493ff0fac4fb883302c611a616484688beb041c2fa49f793fa25e448289f7132624b24fec52f12f527ee035810b172127e60b189ea84ab241412a897693ef25ec127894c93eb093c29849f3832e14522fac97701fe17d448249a9824a0e9229cc2cd0391146e128841f16dd142e0d1819f0266266a162c2c5051e14e21b7c40106dd037e5a080de849713ac125445385222c8211ec50b0479092e22984bf0b8616bc2f2851b0495264e14882c311910e7e083839e8397072c2c449719636051a3e3c42d020e05ca23fc42f013626a21ecc43908410e760cc86b2810713ec1ce849108fe25c2014c3d90852160c4c9839f0052020c24387c693e304cc0c9821a86470c8c17a838914a62e0c548407180e2056a4f1c9e308ad27be17984cb073915c64f58b0d0ae127b614d8b4893d70b245c54609859618224f4c0a901b500ee245803a83df05a428782db057506d60da8a9503de07a20dac1b503ea07a24d6c4eb0a41220e16584bf09d62ea2405c2a700f701ec57c45cb8b9611520d9c0ff08c906c60d981b1057d1e0640582f51021039622580e48eff14941eb477d813616d406d80ff135901b60368073003e099c44141a783262d6a0a9c18302a5061e01181a7030e06ea3a8c133032a086a39fc23507591ade103801e876b0a4446443b38efe0ecc294878087670ecc2e68b3105961d4442a82270e7d0ece1da83b3162e1df21dac3b308521df21b7c3b506dd17762ee8476876714bc3bf405580aa07821d7c597076617442f283af16c904d609a806d15f112b62f486b6835312b40d4499d827e267420f8190932f0a3c5d143ad87d22cb2199c3f705f2007c036833286d716bc0698163132d094e05d82c902fa0eb41b54189826a064c0608188848b094c12249e789da0dd22dec3e30b7909ae214826b0ab2171422b49e593b2278e5a080dc81f30f741f1890c809305740ac8049005e03e212cc8e903a2218a01dc25900751e5e1f8879693c314ec0cd49df87d60a7427f45eb81fe17aa4eec37306ee0c7c065432189360c824edc4ef04dd2766213884b8716115a1b6c33d070202d41b6884b15c1063e0ca81331436063a19bc0c5066e065c204840d06f60f4e1e9818893af1484597836e834b12fc16581a493ab173459889d3853a0b1c173418f826606540c749d1820e2eaa270c0ff09c2097a4e6c42908a90cde0cb8336873b0f641ce439589e20e524b3c3e312cd0c361ed830c874b0a5c1d2432d87ce0cb2140c2970501144e4dd85c289130d04286808b0a262b9428b8489134d174e047842a8b3f03fc51b4577859a15da119c38d0465072606985e50a3e148420181c887670b342cb859f0ba6179450b8ba70765272614682e68527017c149814a8a27144c2afc4490682157c272417787c605da4e3c1bf04b527061648854936f233c0df888c874706fc1d145938726164a270c4e104b5072e0e585c2884b01ac4db40098366002203ec12300f90e76212839c93630d041bb435b872211241a0847b06b5169622485a4860b0c141d345fb871a01842fd49ad80b226da4d3c44908f626b2372c6e50b850d6e1ad89a6935b11dc5808b18932f0cf40598b78863b0c741bc499588760d820f4ca3b153e07a4555499388522bc413545a7854e169a4b8c0b70c0521a618e83d68c13109c30447c7897a180a3bbc43909ba2b9a3bac291053a1ee22fbc43b15cd05de2f781770bed1ace11586b28d6f0e9c2738a288d6719a40194387870e)) (q (ReplayFast.packedGroup 6 0x194407286570232041c53941418852092a09ec52f0cc503ce22382f1072610d407941318e32087c06886f48243087c37a411781760b52086c09b0f8d03961f7843905da003400e80e5074d04060c981331679039651284dd022d038e227819c819f0b744ce4083819e064203ec2610d3606fc33e40298e0a00a4383852b010500a604180290c62038c2a781010caa039403e41018e0a020c21a810081c7020c382843501c61954080c6cf01df143407540e381a600a43188123059a2e3a041c70501061c1c01486310dfe0f942c480370b8e195451e86cf0a1a03ac21c86fb020e265c35e824f0d55020e29487048067067401940298e0a00a429786fe80531b3c38284590b8a2bd42e180d30c1a0ba428680e301d619540b185a30d7a04dc35583a9047214ec15186fb0ade1c1c16689b90aee14e45c785070a1204ac093802908b2170c06981630b461af411c85c70b56171457a83e30c1a0ba407f810904be132c04140eb889a05a42c940e388b2173459885c70b56170c06983e3089e1014206843b08721bbc37d80e30d5603ac07f80ef0caa093c35e84ed05221364280839b021a0a9c33a84a50dce0fdc0808130821b0bb4006801b151205c40c980a314b503be0b185a30d7a1a4c11c82a310a2096c16081bf10aa19d2075c4590b8a2bd421c86fb0d56113c21d86ef01c6101418686e707ee04c4080865501de03ac30d410188ea006c2378015049e13dc16d81a716b6033c28540f1886207da077c17501ae003400d80a30dde026c37f838b033e294a071c6ff085204cc09b86550d7a058c077861b059e038a077c6bd06961bfc077856108ae1bfa077c0eb01dd039617680ff020e010437d40e382422e3c06985c301c610bc42586fe81c714bc38240c78956121425a84c1176d02f6092806107d20a3c235814a814b0a74162405d86720cd417f82f8807f135411e40358a5e001602e88df000a22d401a87a9007e200c2ae82cd03be229c01888c10282132c2a7899901fe01f201fc005116a23040b4866b05ae00d43d4829d00ba237c27581a511aa031c01f405d82fa00d402e844f01c5017601a844f000a22d4460851505ae19ac0b481a3017a00fe453823903a900160028803006a1ea40928265007e061456e83ed08620e942b2403f800a00d40714005806a1ea4002803f032e236c460816900ba237c28782db058613b42c485c3166a0a3c0928a3904d9017601a87a900b727542c4403f807e016c29b88da80b700d43d48053851e16242e68b31168900fe01a87a9024a23641c7803f11b60a5c2ea403f800a0cdc01f88d5062211040524005806a1ea402988db07ca10fc3aa81250d421a7427682970a7e231c07288d905020fbc4668427159e0e2c2b385c30b8a16f4228831501fe165402e805b09960eac179809b08fe04041aa83fd067e00142dd40e5806a1ea402988db052e04942ea40a5806a1ea414b83eb09da04941dd85bb046a17bc4278149099217ac46c40538eaa00d43d4829701e218141f584ed024a03940528053021a0eec39f88c6821b03c42d68605006a1ea41f584ed024a0fcc086854f014a16ea086c0350f520a5c1f58125109e052c46c80590b0e0a0411b833481e300d43d48297024a28f41d6884f118e23641f98431074903963aa80350f520a5c1f58125061e03943028a3d075a052c08688c681cb0c3c3aa80f1118e0394086c059160d03963aa80f1118e0fcc18780350f520fac09286a10d3a127413882b10aa211f42498af506620bcc07240f1806a1ea414b83eb024a1a8434e83ad00c20c4c2a8827105622bd4250832501cb167c2eb83f90a0e14241cf80b981e21342052c3ff0bae167a029c4430b3d00d605c8053006a236c56a85cd166202945a288b48173029414888b4814b00d40528803114e0a8c09988c1049214c2052c8c1014a22d4029803511b602e43aa8ad50b8626ec46f853b114d0296029803511b602e43aa86e515a9014e05c8755006a236c1198803021a23341c589d90b86014c1b588d480a700d405c8233033e0434466803511b602e43aa82331006276446c85c3014a237c2db80531169029605c87550466200c01a88db021a23344ec85c301a623641f880a5118e0c5c1c880e504350436119880311b20294463803511b604f4086811101fe10dc17d86a30d3e0c64196826a863302e43aa803511b60e1457288d48467230446c82330632229a196c095068a0cca18cc03511b602e43aa8133014a231c089813d15f6233402c838b13b22d040704233806a236c05c875511b210a409980a5118e0a2c4538113027a232446682c10716026c4cd80a913c5029605c8755006a236c119803511b602944c988b4846f2354179847f1199029618c8031014a200c01a88db01721d542e6854d071a08dc02c85d9118108de0998237114d0c6601a88db01721d542e385a90b560e341f083f100c6129419782f3065a132c45381130755029601a80b902ea067c2e180d300a62b7445a40538a86229a01ac0b900a6065418c88a7006a029446687550136014c0ca822d054e200c0b183f509d60b3420388b5025a15a414885b704da156c11785b514ba03fc1c4825f1712231a203c163137602c42a4855b0ef90c6646f88030eaa269445a88c113c2229a01ac319086614b440188df059a13ac0b187551182) (ReplayFast.packedGroup 6 0x5422489dd011a04f400c89a70916085c0024027800e02244ee8341014500960748183033e14bc02682e3033604dc0a980110952075422d8465041e1e5c0a78151004a022401c834113b900965af8007061212e423c80250047009c5318a5d1416295452f8491004607d41948baf0375009e0138a9914322a6c08e832912c5009e0138a35146628bc518834f0956258c2528aa8804f009c08e80d90eb9009e55d8abd157207d40634025836a023c27c80a1004e06f42b68365028a00945628ac3147605240d48aab0ba62ac20a2c027037a15cc0e384f9028a03643b1414594860d3c25b8a44814313e45078a6714d207c4063408f828a023c0508a6f142229ac24881f1176e0ca45d740a1869e2b345248acb03e20282047c025159229045328ac7145a05242b68aad06ca10ac0d4808f156505163ae81c5004a2b245328145158d07160e28a6f142229ac536849103e20ca42df41c581b229245258a47095607cc55441b5836a13e45108a5915422a9c06c8329069e1dca0daca57153e287455180d9069e1d72012c1e503fa06d40f481f3004904761a78991158228cc55f8a9d01430ca451f40118306013417182e101d2054c0cd819f08b60fd416082110a5e00441458273054607dc048850505ce165c2f28b39122d02665a68b38802304dc050822d002207dc23d809103fa0abc1424011813204dc00a8011000e0f4427a827915ee0dcc1a4820d0196056c009811d08ee06be0e2825c814304dc0ea8007044e02840d783d104f22bdc1b983630836107415e41af802a001c0fb81af08f60d840488b01060e0abc24781fb050908460c180e9033e14bc0c180e902a6066c0ea84cb009a0b040548211043e0ecc04d883d02c616141c48968843f087c11883dd09d626ac14d80050467089c3f94231885e118c002856301a6089c57a859703b60b9c14d8884843f10bc4b681db0b66087c069822708c6201210fc5b30b72034c598846305ce0a6c3fa4211830603a400381530336067c0ea830b08b60b04108404d81d2060c0cf845b03360fd40a9852503ee0132108c52d15ca0954108888b0437089c0024211843625841f382108437258c1ee8211894a0a6c58541d587ee07520fbc449082a11ca0c2c29b05221f92048c373011a0612026c0e9011a054c291818501d2060c1b984150099006e074804f08562ed4048818506e5005600a801b0195076e1ed8b3683ab2e142c383490419061e0b181da830b11241e283710841052e2248277082a0dca00bca5d14c20d3452d40118022005c065404d809a0d24065404d809a014422e814a82fb243c17a88fa829711243bf4149892e061a0a2c4ab155104f61598144826305a45c94121859a0eba06fc43b01bd04661f1868082130fac4cb40e382ea038a079c3df073d03be1a38b848057121c01540c38a22030a073c0e700190396092869081bf03b424440cd89d60cea061c4f109a502ee21c80c281670e2c4f240a781be170204cc511072901ce21b8304807b0fdc039815680532b6c1ea8a2a803b10b404c810902e50036014801d02c6003422c85c301a600ce05d803c801b00740538163001a00cc31f829d01660b1438840b38c7e0fac176804101fe11a2019c175006500360538719005200740538175003600541ce80cd073a18ac1ce82110166003400d80a30dee0e0404d8a4c814f14bc00e81630052007429480a701ca13ac04140e581ca03b412a40e58852058c19e837f04a5029e38e84eb02c6020e08b8adf028101f606a858d0461007609e80a7010603cc0728121003a093c358401d8c6e0a740778709020e003400e811907d61b0c50a84ed024a265c265854f0d622cd4161826f04da0744117807c8243029c38c80f381ca020c296816901e600a431f872109d60a740d2408381ca1134099813d010604841fa8b570e69048604180e5027a04cc053844d00520bc41c9871d09d604c428a873507ee050425f86eb0c0e16c438c837d024104c605380830e3a039409e802905e20e4c0c981310c45020e0728083027b029c36d852f0dbd03ae1f18107146d029e07280a70052052437185290dbd029e22780eb014e14c4077c43901dd029e05380ef0279029e075844f014e14c20a4c4eb08b2170c2f28141897e0b2c29040a785e20e4c10f8141084603ac01480a702921aa41278b250d75052627586090051029e1788393043e0f8c174860f0e261be419e837f131a170c2e285c70b5e16542d58a3d0d72093c36684ed052213645bb8501099a19041fb80a70dda0d4c10e837c828303ac1f1844f089a00a40a081490e261be44c685c7147a10f435c824f0e6a1b340998b770c8105260a080eb0052113c21e8459089a0524354824f0e6a1aec09989d50c5d0526275860882830bc41c9821f027b03ac5a8411b8a162eb2075c50f16de046c09e850f01d6108c1f184550b8e28f42d5852905da1c440a086cb099217844cb4141878228aa09ec50f01d6108c1f184550b8e28f4294885902362ddc365411b8a5218fc041c2db02d2006c00a8133034e020a072c0e5027a196c32780290cc6046c294866715ce13ac0a0411b8cc614a433384eb09960f8c22c85c70b5613fc14d864502361a3c32841418876182432940e5827a00a4331865b01ca0dfc076865281cb18b429486670cb6003400e819d0282)))) (q (q (q (ReplayFast.packedGroup 6 0x100c20085050a0e007407b858b0a7a0af405680970406021a0bbc2c30ed5057e49e81d1113103861c4806301c1054e16584bf02a605020abc0c513e1054e1b7851e82a30b24161881e8297100c2da414980aa0a120a2c10f0386098a07dc0fb06c20bf45b4413d885a0e6404d817d06a901c61a08b6700e20782032c1bf00ca04e6513825a80ab0f5c24d805482630b1c08bcb77051e11aa082c2ad042d03d60c9851a81db0e6c1ac40e98586272200dc10f0035033e57a830c817b13cc16e813f0a4e107c12880cf032100a601480bd019f03a40d140bd94560b6c1ea899a811304cc225828716de033c20b849b03f901d64d98ae68093059c064801e808b011403a80890fb21e3c16481630a5a06743ea86b300920ecc058838b05d502263c787d70a5e06743ea86b3011101d6076804500ea067405e8529107903b60228075033a02f441f82cb1076036614e88c8817b0a7409e4075808a14b4297898909fa20f2022c0ed008a04e43ea807502621f6203ac2cb0fae1ebc12784530f6d0116022852901da011405e80750bfa24da03ac29d05860494276898508b2045c2e1404580ea03b405e80450766068c012851501b224e2022c04501b2261c49c866b049e03140a240d9853a0b2c46480cd926a093c4864045853a0b0c02288c9130d011627681250586035c1f5829d02d2036407a8037008a25f40628847019a0c3c1bc404589da049416183eb053a011207ac43b01be2b9c4be84cb02822ccc5ca40bd8a5a14bc03ac07507d60a7417385970b3617942d589890e161c3c58589ad16722e5405cc47d097612f428380b880eb0b2c4c4402587d60a74161812509da02f417380251356165c2cd8b350b5628f4137823f132e0a4c0e9847d00ea03d2022c4bf1106050430286070b5628f457e85b109fe265c12b89db05a20df423e8105008904c629487d681db03b409841398a5e1f5a098c7bf053a04c409c88c912a904e6297895680eb14cc2c6405783260f2c1df89b5054a01d409b85ed0b4e042c09c8471003e09d4060805682370b6c08d4117966a045a071c347096502ce04d80b2813f106c20e82b880a7064c28a4049813e014c01b80e3104201244ac80ed8a52255a024c993123211642e185e502661b4c36882cb09d6050459c8957129e1414477843b136213942af82a3077e060402440e38592058c21484590ba2170c42a80d3029221ea04fc053006e038c04f844f01da15d448740ed8a5210ec076824f15ce20fc22c84eb0b8617940a0883506820db45b88b81132903b6294881102d2244422c84eb0b86179406f8141120d027e0a5809f132624da04fc43b15ce132c294842902a205a406f809f0766264c49c892f05960f8c5cf84bf070a179a04fc50d02d2022c099843b15ce03b407e8193031217b44f8801f00ce043c04f815f132a09341a1822906c6023a0a8c819107e0b0c0bb83e309b1052e4c988e681c7038c01b414993d608ac1d940e388b2170c0698163059227ac0198463076602a411489b111a1022614f83b280a702240298957053a232416580e282630b2c4ac40538112014c227813102920b5c1b441498b12170c0698079107904c60448053089e04c428a866b049e068c0628529028b24442c485c30bca0b2c59389068263022401b843b0a522b9c26585890b86171c06985ab00f204c441f408980a61efc3eb8089049e1eba044c44f033a1e3c0b1844f174a273435985c30766034c4f5405381121f5c0298936813b027458f4089811200da08bc26d045e0062044c089022e24640a28529127105162c485c70b5610ec57384cb026313ac4ef4117822e016c0714121858609b208bc43b0aae2b9a044c7b70f7e10ec227852915ce2e943ec84cb05220b1c04440e38a52256201bc94711fe00dc41680e3049e25d2071c13112e6264c493407780ee009a01bc03701c6249a01bc13112e605144bb84290242251c4ba80370f92058c16686f30de2116442a85c311fe221c06989b9047200fc1518117015207044b7831d08ee0d1c1bb41458a5225d2071c9a507662ca44b9839d0f920a740a1813112e6038c09ec6b3133e0eca098c52f12e9047613d827d041504261fa81950266055a072c4330b4903662c485cd1662284a065c5a1000902860c980a0818f0f942e540a1818a0ddc1bc841d07a5011602284950bb5023e28682bc811b0bc4177837b001902260bb8b9481030e441ec4071868211ea028c3c9078e0a0a026c04d06b629f2026c04d151a079c53d404d83d607b453c403b88722b9a013c3f70b0d0096161858e804728f407280ff0211006e153807080330b6c098401789be28a200ac49b0511004614e87b2800f04cc0ca818a80070a8c0ad400183060134171826503060134074819b05c604dc0a9819f03aa116c1fa8015000e0b0400884a90a5e006401380810002000c5af820d0856032c4ee84e3002601441a381f702a2044c0a584e909e211dc23c801b004a008c26584e7002d008e00384e30036008c0da81bd0ada091c0dc8a2310c9009625c803b1449006e11381cd040100660c1804d01d2066c0a9819f05c200441c881d508b60fd400382c10a5e0094265802716be139c27181510226119c00c841b03ee006c27484c50a8a053c00bc201139626ac00b83e711ed005e00b811d156e0d4455d4019804e) (ReplayFast.packedGroup 6 0x9fa02fc0350012011400a806100be1e4c012881c80bf0054004804500c2017c3e180251239017e0b4805e80c31cac098876880bf00541658009008a0f7404a805f0d8a1b243dd8107053a05841738b0b0b2e166c2f28a3d167226b40a38509097a0184190405f8012011400a81310c7a18e404382270f3d0056296895f002a019c1ce805f002a019c0528163012210b41ee87630a760b243b484ed05222b7409683750ac608bc3a18af5054e029e0328034814b0e743c34067802a019c5ab88450a762052033c01500be14b43c388450e3e245c033818e802b0054048852d014a1f7a00ac05f002a14b404887df013e24fa00ac0150a5a27cc422406781fa019a02fc52d12be14b402f82d9127e245c11c8163012210b41ee82c913d600d42b180d315ea165c17388550516019444d400381fe0164001409f8586045a04ac42d012a1eec04ec107053a03c204ac3dd09da027202fc52d12be211402f83f516ae2d543a88195127e0b04054829105ce16742a580e501362b8406e80db13060e2402c858712d9017e4af8035122e024421687df020e0a74053813f05ae19ac11c8535013e02a407884cb038a226c08f805f0aa215542ac8af50a9601b406080db05e616d404a835d04a903c62be83b90bc5039658982548173016408440a78fbe009449f409d85220792048c52d13120026297800880ff0e34053407181ce0632036c42d01e5012e230806c80730e64191401785962572004c0090a6d005629687868013005c08880090ede012c00b80fd032a0444004873302c6189c218879709ae137c089807f09d603c41f680830ef60b643b481370006005425485e9160211dc1a38091031900260048039002e012c2188797099601c4020c29b00e621fa004c07f0072005c025811308621e5c26f80f107da0e44020828b05220a6c04c81370472058c2758447010600d4004825b037e052444884f5033102664398073844e00d2020c039002e012c2188797099601c201cc017032a209400b804b022601042188797099601fc0ca80730cbe10c43cb84d709be044c07883ed05160a4414d881d0fe604dc00182210036109401c84ac80e70b2c330865d05e613ac4d582e707ce165c2cc859b105617942ca85ab05f62ce429083cd10620fe42008507013608741ac404b802e04443b188f300fe012c04c829111d6272c35a82cd02c613ac00b80f107da0e444f580b11376020c2b585490ab6242c305877d1672240c282807301ca139204cc07f135e012e00b819510290056218879709ae137c08983ed088e0e4409b82a30472118400185f3002a17a4025826680ff14b44af8017139e044c02084310f2e132c2968195108a04443c3803500e20a2c148829b127e226c11c83a280e30b240bf83b1138900e611c843107da111c1c8826703ae0684038811d03b9005e00b803900fe1f0c14e81b3104901fe00b8039032e1f0c3b783eb053a13ac29681e9006a26ac265846501fe011e0b0822710fd00e600b852d12bd005e0b9801700720a740d986610cba13ac1cc82cb05ce165c2cd85e50b5605ac290851d0172277a01cc01702e605e401c82d7047205a414e82cb0572141404c4039832e005c275817307d60a7401c86c70ed21b2c16581a513560b9c49984cb0b2e166404e84650bca156449580ff0296147201cc01702e610c41f689a90b36274a00bc52d02e6005c0348844802f14b400b893f032e1e1c0128172802f14b40cb87870e4205cc0bc843107da19ac02384df002e0594107811504aa00e4180809b12da01fc0308389141905ce0b9819b03b308a401a41738c7e05e40b9828b05220a6c3dd879f008e137c4d1803482e714b43ef82cb032e1cac0b484eb0c7e18ec31c863d034a0b9c3e985970b32166c0d085e50ab216542d587cd0a3a1484217809b08061004283817301fe010423282f309960d6410e83cc83af08e4150827f03b2075c1338070808f05a421883ed088e0e4411c813f05ae118400a8511008d05e6296801102f21ecc48b881503670fac0b181df059a132c0d98baa82f314b40cb81eb0996119407f87b3122e00d43b1816102f107ae29680110f660fac48b8b950cfe17e20f4c2cb12bd06661e884f116c502760d0841f02d202740cd4015833213d400a4003826e000a0f3c291100d079616189aa83c30a443ac41db80f220920b5c5ab072e17ac1e6412d825a2c3c56e416589be0c0a072c0e5063e099a04ec43107220d04072816502d602741b3826681c7082407141d3889213d443440bf817e06320cccb01056e11da088c1990a6d01ce0888072839b252c0688952838f24ac068893280e32c042ee406b826e08e41518433044e01c45af8285012a13c42708172800304dc11c82a301fa006c0dc81b70ffa099c03581d7079e0a1400083d1082105be219836082c30a6402f897110ad03060b0816f13d20642033c0c1033204cc2f68337001a019a0e2c2a11345019e033801f021e04220dec7e113de0db20ddc4cb168d03be077847b136504e609c825c837308241038477003e13d44d0407584721ff429a827f07860144104849b00e906be26d81ae836b13d40fe41a981d2201a0c0c7eb03b61fa20bec10f0386096a097c0e90fe5025e0748742810f074414682c709de03a42cb8599166a17942ac82d104d2175c094812f045e)) (q (ReplayFast.packedGroup 6 0x12c126824502b502464c988ec807300dc01c80990a52024402f4099800600dc01c895b012305a416b809110a20256001852912290246001808705ae19ac0998859047203f415188dd0e361c741e182830be613d40fe804f0ffa006c35b40878006244a01cc03900be14a4001895a80df0a44474406b800623c202fc00312b900e601b80030072069c11488dc8073000c01c829105860b9c00180390522017c0358529043501ae11388dc807300e449e405f8b2e2cd40b482c300be0064117826903a214a444b405f89da166c2d58597166a15fc3c2889902be262c021826f04d214344b582d3045e132c04785170406102411180a9016a180201cc529127500de02f80390006067435980370f15017e02f80370f49017e037803902d201ac16b866b018a00dc001805f0f4d01ce081860280df00dc3d580498a52001201cc03900de00dc024872480df00dc3d2800303461454035c039006e264c3d1404988b2170c069803713f21e2a01cc0030f4e00de01c804908b21734598803705962154113879a809300e400187c0807308a40358039009200dc03784590b9a2cc42e28af50b8610a41f1803705962154039823905ce0a2c04381c500ca137402240878f1226ec39140738f1a26ec393406f88b2170c39589bb0f2501ae01c80490006067401b87910596058c35987db0e5214344d789bb13d60a2c14d85b30ad61ec43ce860b04720e840df8b39174a01141fc81388093012400187b905b21e4202fc4590b86179427581410f5a21443e94039845200e400181a30a2a012601b8041044e1e62020c2cb119100e61148037000618cc31a816909d6068c39485150eea1ee40d287d10fb6143406f87cb005a01141d087b0806f00dc0208529006e00e422c85c301a6000c0ba819d0d66058c4f5872c807300dc01c8041800605d40ce81630fb611642e186b301a627ac3954037806e010429487c48083010401b80490a521e52024c05f049e012202fc52908b2173459887bd01d2089c3d040498a521ed2020c0370073000c29487dc806f1f0c00187df00521e4a01ac0030a6100be14d803c802b0b2403789ea802312945854009885a0272003c4ed052226aa001c52f03b2000c0208038800700e414d828b002a001c1668037057e10b41ee802f02c613ac001872b0ec61d0c1fa813701fa08e4041801b0ef600242d980a68013189c1668413015201c2001c037006a00e414d828b0022005400383dd085a0b3415f802f047201241fa816309d6002404180b1137615242ad85b300ca2244035888b013616d400180da80931e7c4dd80478b660192008c015000e058c01c802f02ea13ac00889cb010602c44dd83f5121615242ad877d12060d044d884c702dd00e600a8007007226bc3b74039802a001c1668037057e058c27580390e561d8c31286290c4e03f4041877b00430b3424f89c305ce049c09584cd099e165c0e48413097a12ec05480b70c060084038403780120ecc0048015000e00e414d8895008a0fd4487802f059a058c2758083016227ac4dd895712fe15ac01a85490ab6182c3be8b39006e0fe40354039802a26bc003402f802a001c166800900720e74017403d859a058c24f89c30a060b9c093812b099a133c2cb85990bca0724209855916721244055801d0a12180a01cc015000e0b3401c87691376165c42a809880730b64003402f808a0afc16c87ba805b026c163842d07ba13ac4d58b0b05ce13342cb85990bca15642ca85d7135a100c200821d01da16d2003c1d9008e0fd400a85190012001c016883d0e66205432f86630546209407e802f16261114418810f013600d422f80390816103441581b7026a1ada017c047000e00b4017829b00e61fca017c815002a13ac4128239008e0a8c004883d07ba0b2c0d289ab161620e42658035038a097c3f9814f094a1504415402d87ea0654589819516ae04dc1fa8015005a0a2c14d815d02b21dbc01781cd10fe1b7436f89fb11e500b609b876f11e6252c0e682a3088a026c0b3810f01462942003c0150596011c2758009000e20f432e8661103a0f74148803505ce26ac2cb84cd099e2cd42f28b39135a142425e80d50b1a03dc0e88232800f0fd40ca8b13002a146422381330e6a063c01e802d05be0e0c003403d82660a2c14883bd02b21b1c47587690036042c02481c6805b05a401a80150a32063c1fa81951626017c22381330e6a13ac00481a5010e032422f8409081611ec04581e3005a1d8c3b480fd0092043c2d3803d02121d0c1fd8ad903a229fa016c169032a0fd422f840b011610245aa83dd162604cc00a82cb09d60b9c4d585970b32132c2f28595167210045c2809101fa012408781c30212098401681048123240c09e838911f5021e499877b0e061c0404382271121017e05480150a320fd422381330e6a06541658009076624dc01b870d121e0a4404d80d105ce255c4bf859d01fa152c02480db021e02e2023c1d900be0024022842d002a13ac01a80470e661e4c40a8825020e0a742f18161099607143f94047806a005402387630ede01860b4866b05ae02a40304047802a002402280910f86041c0234091802a0b2c004804502d219ac16b80a900c200443d9800b020e29d4033c2270555018616582390ffa0ae410185051672181c30585811662088c17381cf0516) (ReplayFast.packedGroup 6 0x2bd42ca855907c619c4339887910f600740de8877013600ae0598ad10b9e0bdc05680af00e5006e165802b00260104148829b08b2170c2f28b390a0a13ac0a0801b049e012c3a38157115d012e1278227004f08a439c401b82d2009c002808b0096014c315801a80971da40ab893280570b2c22c85c30bca2ce428385090802100c4d680d702d20104148829b0026171c2d585c50b2a0f8c2758141097a01bc12783a9009613ec265804d11621a0c34288af099e037c2a388ad15a60d7c56885cf05ea00aa026c3a9049e089c57385f710de21b4204886b170a026c2368ad08097010414884eb08b2170c2f2801300de093c1d481411672141c20089ad02d217142ca842909f2013445886830d0a22bc2c1821d01be05c402588ac809b010427c829109d611642e185e5002601bc12783a902822ce42838505080226b414d85c515ea165421482270cda19bc437886d043a160c0de817110d6012e1c5835680871d243468056805b21e4050873a804f1d0c0ab88908027010414d801310ba007e113889e8027010414d801300a6007c39b82270e89007e00980410cd602a40b4829b08b2170c2f284eb000605040598553003e089c45180df1141007e43080df10bd004e0098b2511c1004e22c85c50b2a170c2f2842909d605a402082910d4a1a9c1658141135a2ce447288eb097612f4200850702ae078406f88e30716026c568835709060862006c039006e000c013802d00860a8c02582cb009a064c2a1800d00a2064c09985ed00c2007c0098056801b0034062808c80a3000c028829b10f90146001810112ce21f40088940809b00e40018037004e00b4021876d00970a8c099844d047219ac02982d70be60f0c02887530c46187c24d801b03f9010e0218003004e012c11488be8097000c3b64043805a03f40b481330006010c0c985ed02ae0624006804b003f169c00f82250d2d012e06582290087010c0138003044e1d4a021c027000600b43b3874103a20a44310861d0596012c42a83a90b2e166c1d98b350bca16ac1ee82d104d226b459d82950252130c10284bb097a128c207402d80d6009c001802d00a61d82016c04d004e000c1158760804f000c013802d00aa093c021829b117e089c43e4061821608ec4264055805a0154013401b854604cc07e823905ae0f0c13f82b50036263a02ac00300c2256a021c02d004e0a8c275800300de0ea41278955059622fc36b86d50db20f740d289ab1616254417384cb099a165c5a381450bca04ec4d6821d156a2a3c0c18070804f000c013829b114a089c431402780aa00b4001806f11e205a433580a9000613ac16581a505ce16742a5890910c6037c480809b01c2036c47c8059004d00b60018043005a0a4402ec227116500b602e806f075213ac001807f0d2a1a6445988bf11ae06940b488d3005a037c465407f844e010a037c0030aa5010e02e8003059626f402583a900de21f4021891a80df000c02582cb137a0b9c2cb85e5167214142cd85ab09d605a40318871019a06941ee893100222e5449084cb170a102428b406389d6069400180430cf619dc447889301be00b4444404385ce166c2d580430b2e179459c85070a1214144d68b3509d6069425e82d103a20ec409482d304d22c2c265847d0356081428b858d081203543748b850df9012e16589bd05ce165c2f28b390a0e14244d6859b0b562cd4275889712761c5438b82d103a212f4025405d809a0156001804f844e2292026c003059601bc17385970bca2ce42838509135a166c2d58b3509d61abc35688e910c612f412c82d100972c4407b82d31616163423e80d4807300e4025804d006e013c02a852901ea1dba02ac04f0a521dbc11584590b9a2cc448e80e910fd013e294805504360b7402782a3026613cc14381cf01120fdc43f84590b8e15e414d8943094a018c0fc40558a52264c48e404f8a5223ca026c04b007200dc04288c300ba23d401a803f01ae11642e68b310b8e16ac21483e30266113402a80a90dc61b8405982550876089c440829b10aa01fc160894507ee013402781fd16e2126c5d88415132901361fb82a3050e0f4427484f509fe03ec265821504c60ce40a7804c80ab017447a8035054611642e68b310b8e16ac1f1813301220b041728191081a106420f8517099613fc1e684e9050e089c099844d1102015425283f71289024642a8227110102163b88229118501764c9891e809700e401b805d0bfa012c16b80530cd611642e2842907c604cc3ab8765049e08e41518085050606d413f404b8cd60b5c22c85c508520f8c099844d0096093c11c82a3078601442f9849b03fa0014042c2a304722bd44e3806502262622025c8a9006a0b5c0b4866b0a1a0aec15c8243010a09040d880a9085202cc12a86b9009623f403f822710cd017601c8037012214a40d384590b9a2cc402e80050ed2089c04b405d8132069c001811b015205a428782db036200140f7820701fa10a44c980b30d9624ac025892300fe089c439404b87ee012c02e4099932623aa048c039006e05a409980350a1a024407e808b0132064c0ab8189045217b4006801f0b4e168204cc0990ed605dc1da4099806a024404c8993116d026611380fd0a1a05a422c85cd166210a409989930d9a21d442a82c113360ae405480b300fe095449285f707ee))) (q (q (ReplayFast.packedGroup 6 0x23241c3874c803f0014113801a803b006c00084590b86034c00a816313d62b74113822b0e8d006e00a800108b2170c06981630b9a2cc44e089eb0062007400084590b9a2cc400a82c9138200c400d8011006e0a8c2e180d308c602a40b189eb006603f411c817d04521844038873c803b08a439d401b800211642e68b31002a270401885c301a6058c4f58add004d005600680150036089c3fd401b802a006c0088239003a00dc006800107c610a422c85c515ea004411383a904720a9c00187ff027208ac0fd81ff033e084a00ec011006e0a9c00084590b8a2bd421483e3001a001403289c7022620f200dc01b0002116400682cb002a1734598822709321fe200dc00d002a006c0088037001a007429d822710090076006801d02a214a400682c31039007600084590b9a2cc410d8499001a14a440f4015800211642e68b31001a00543f3829b10ae006e4128529104d005600a82cb0022006c11c8037054604dc00a84eb0a3203f400084590b9a2cc42e28af50b861794214800d1672141400e85a1035e007c1d4803f02fa0a6c32286430fde05040dc87ed036e013420e8b4701de132c0c0401f9192000200ec8550fe5006e00a800108b21734598800d0596061417340158022003c00084590b9a2cc40068037002a04dc151853b0cce19943fa8855100a0b0403a8844802b000422c85cd1662003400a800108b21734598800d0a5204bc40e4015903e03a43fa4011802a004400f401580020044006880908b2173459889c110b90046000801d005e14a400d822b000200dc0088137003a00bc294801b054a0034001819f00f611642e1803901a60b2423180a902c605ec1db850d0b9a2cc42e385a90b8a2bd401989bb05ce18643a2875f0c2e1d6c4d880e30eba00542ef832b076500e6000801d005e14a400d84590b86034c0b189eb04561d9200dc4590592173459880390cd211642e188c91376006a01cc9c110cd00be00885fd0069007600e8529001a205c275800d0c9a192c00e850d0022000422c85cd1662170c2f28037059621540a08b390fc6203c3fb840101c60054026880d0452004401b82a5026e000422c85c50b2a0034001819f0e5e01ec04d878115a1007600688148023000422c85c3003a034c56e889d044e004200ec001001a079c40a88070a522c8c40b4011800211642e68b310b86034c0088add1382216a008c00108b21734598800d03521f8a000c00104560042009c43b06820db45af8ae701de2daa000c0110006000411388be80030034001819f002200dc00e82a7002600040b184eb005e08e42a184b112ce00e428682270ea6231404188d3030e0134465403980061e0c4c289bb000a10b4023402f805e0a44001805d002100be00180130002004411389af0ea50076001804f0021005609b850d07220fc406180bb03a611da008c00102c6004c275800d006e000c00880150752168400e828b053626f433e8679112621f409b8239085a03f4041888f005e05f405f402f89d6020c4478239035e143444983dd007e19e433e85190e8226ec2d98139038606e40db841d0635007600a85a1006e00441d480130002000c00e86d50db221f44aa802f005708a43b6402187ba00ac4a080cf0be1007600a85a1006e00440008013001a00741518239035e00fc09b850d01fa14644e184cb04ba05145a381ad036e039c0dc401d8026000401b801101fa00541d4800d02c613ac28c800305c6118416c86bf0d8224d40418021126100460008013006e00e4001801d010e23c4431803b087203e4166816309d6020c008890900ee23e201dc50d003a145c26589c28073000c00e808711e21d8435786ad007a270c48684cb0075007614d88628003000c0068823003a000c0068841102600fc01b8039054a04dc32d865900261464286823901fa070440089c70002043c23881b902da06da01cc003001a004c3f88037102621041d4883b07ba00e4114880080730a6c16584eb034a004441b882903aa2ba2016c4bb0a0e01f200ec003001a0074001800d002600dc00a802d0752208c001880100060b2c40d883b07ba00e4114873080730a4403181bb000d00b6001800d10250056001855300270054009802d0a52000c00282250f0500560168037002a14a4001895b0a76244a00ac02d002a058c00189bd0a52225c4f3893a805b000c4c58037137e0f7446e80130f0a00540b1802d044a2262016c29b059221544298597005a034c0198980802b00340018015108500b6252807712d500ae4a089ed10f9004e00180130b22256a00ac5291081004e00680370006004c0158015054608e429d8843059226fc46e816307ba10b44f5856301a62bd42cb806510aa226200ac00d0006004c00a801d134a14a449e401d844e200200ac003137a00740b1801480570254009401d8a52210a009c00d000600dc489898b108214ec4d2893a801b00dc01c80130019006e14d87368027007400d804105220a6c00984590b8617942758141005a00ac4558689008500ae020801b003a11642e185e509d6050414d82270059007616584590b86179459c85070a1214142008403135a035c00d80410536004c2e285950ab20f8c2758141097a01bc1d4804b0d161a1c45d88bd003a013445c8b5d0055013621d836d16e22d7c5c0851680970ea411384590b8a) (ReplayFast.packedGroup 5 0x122005c007000622fc001816913ea000c5cd800f000e000414e814311ba22cc165812502620014022850d0102024c047822f04da2cd42cb89d280130024006800b000e1fda005c007113e216422c85c3166a001c000829d00322274117800a801b0034003889e801b0024003800d0fed00461658804801b11642e185e50b5e001c00081430006003433585150152068c06288a902a6228a006c00713262272005c4ed024a0482004c00700062292003c01308b2170c069800100f20034294800700260044000829d09022322003c00b001a004c0048b47000e000414e801510a1004e00982c9002600040918163053a0552009c2290022000c00687310a520044001800b001a00041f5829d0286004c42182e709d6165c2cc89ab104617942ac84cb0eee2ce42fb804508060434417400b801614a4006400b80160044000829d002e2322009c2c90596210a005c00d00d6000c00081430022067414e801309962b9c21c80450016041c0338a708027004c00083eb053a26ac00bc2c90596205a009c00309d62452008c00d0022004c0048b47000e04fc1148001053a050c00181a30316005616088c8802700340038011049e14a4001801700be000c00084eb001a0fac14e8143034a0b9c4d589510b2e132c2f28b390a0a0e8428b87e1008a10244a48227020e2e140104011801a001c29480010286000c008801311ea000414e80408027000c0008143000e01ac008c5150452068a006c00d08b2170c06980110026076c0004013806a17f40034011800e00d40008143000602f2006c0030a62001c000829d0286000c4ad8859033a2104359899f0f0500260008143099613740758044800f0034294800d000e000414e800913260044020891e802314344c9800108b2171457a85c708520a740a183a1008a041c2ff806d018e0bcc193805900220b2c19a8924801300340038001053a050c0018b9b002624f448d82cb0a1a0e8402281070012132c2fb8ae71252102417385970b32179457a8141061a24c45c28920802700040018013004a00aa009c50d0002050c1d0809f0089001e00685290002003414e800713260104476400780020fac0a18003122a23c447482cb0262011421c8ae70996001a006c0350002050c001800d08b2170c0698013123a01e4014881c8027264c006401181b20002006c0031276021c0008003044e0b0c0a182a9112e008c2cd80e88003005400d801d003e08ac000816308b2170c069822713d61d24000816308b2170c06982c902f6089c4f58037001a000c0cf84b10e9600441d483b30c2a184c019874f054e0edc2e385a90b8a2bd411c81c10026)) (q (ReplayFast.packedGroup 2 0x2c0ce8009000e0fac14e80050ff6201432486470022168411c84eb172a04640e58b3905422a0c23e84bd0059004e006800b000e000400787f900b62012007c00b0006001c400400b8012002c006800f000e000414e85c8801f003400189f5000e000414e814d11910016003800480170024005800d800e) (ReplayFast.packedGroup 0 0x100d2003400784590b8e16ac2e185e50026099400180010286)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17787 : (runProg 6 (evenMask 217) (s17787,get4 s17787 0) p17787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h32 h60 h64 h78 h87 h88 h96 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u32 (R u30 (R u14 Z1522 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1531 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1533 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1535 14) 30) 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have good : Claims4 f s17787 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5217 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1039 u116 116),(R Z6612 u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u45 Z2309 45),Z3880⟩,⟨⟨Z194,(R Z5372 u29 29),Z194,Z194⟩,⟨Z1408,(R (R Z7315 u16 16) u116 116),Z1408,Z1408⟩,(R u49 Z2526 49),(R Z4308 u62 62)⟩,⟨⟨(R u14 Z460 14),(R Z5627 u26 26),(R u14 Z460 14),(R u14 Z460 14)⟩,Z1771,(R (R u60 Z3077 60) u64 64),(R Z4665 u62 62)⟩,⟨⟨Z752,Z5846,Z752,Z752⟩,Z2053,Z3540,Z4893⟩⟩,⟨⟨⟨Z35,(R Z5262 u29 29),Z35,Z35⟩,⟨(R u23 Z1168 23),Z6791,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 Z2328 109),Z4031⟩,⟨⟨(R Z294 u78 78),(R (R Z5435 u22 22) u26 26),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1441,(R Z7477 u104 104),Z1441,Z1441⟩,(R u60 Z2642 60),(R (R Z4363 u22 22) u62 62)⟩,⟨⟨Z512,Z5675,Z512,Z512⟩,Z1833,(R Z3236 u64 64),(R Z4732 u62 62)⟩,⟨⟨(R Z828 u96 96),Z6032,(R Z828 u96 96),(R Z828 u96 96)⟩,Z2178,Z3619,Z4951⟩⟩,⟨⟨⟨Z88,(R Z5305 u62 62),Z88,Z88⟩,⟨Z1292,(R Z6872 u104 104),Z1292,Z1292⟩,(R u45 (R u43 Z2393 43) 45),Z4120⟩,⟨⟨Z331,(R (R (R Z5462 u22 22) u29 29) u62 62),Z331,Z331⟩,⟨Z1572,(R (R Z7763 u118 118) u119 119),Z1572,Z1572⟩,(R Z2808 u56 56),Z4495⟩,⟨⟨(R u107 Z558 107),(R Z5720 u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u109 Z1918 109),Z3328,Z4794⟩,⟨⟨Z924,Z6132,Z924,Z924⟩,(R u107 Z2229 107),Z3756,(R Z5007 u29 29)⟩⟩,⟨⟨⟨Z159,(R Z5345 u26 26),Z159,Z159⟩,⟨(R Z1358 u94 94),(R Z6997 u118 118),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2502 49),(R Z4247 u62 62)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5587 u26 26) u29 29),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R (R Z1622 u87 87) u96 96),(R Z2993 u124 124),(R Z4550 u29 29)⟩,⟨⟨Z618,Z5790,Z618,Z618⟩,(R (R Z1993 u104 104) u118 118),Z3460,(R Z4833 u26 26)⟩,⟨⟨(R Z985 u87 87),Z6312,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2247 43),Z3811,(R Z5193 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5236 u26 26) u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R (R Z6692 u118 118) u119 119),Z1077,Z1077⟩,(R u109 Z2315 109),Z3885⟩,⟨⟨(R u65 Z221 65),Z5392,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z7355 u16 16),Z1412,Z1412⟩,(R u113 Z2556 113),(R (R Z4326 u22 22) u29 29)⟩,⟨⟨(R u14 Z477 14),(R Z5633 u26 26),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1780,(R u45 Z3119 45),Z4676⟩,⟨⟨Z772,(R Z5862 u62 62),Z772,Z772⟩,Z2062,Z3559,Z4921⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z6812 u104 104),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,(R u45 (R u14 Z2333 14) 45),(R Z4043 u62 62)⟩,⟨⟨Z300,(R (R Z5442 u22 22) u26 26),Z300,Z300⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z7517 u116 116),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,Z2681,(R Z4440 u26 26)⟩,⟨⟨(R u43 Z528 43),Z5682,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1856,(R u128 (R u120 Z3292 120) 128),Z4746⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6048,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2204,Z3654,(R (R Z4964 u22 22) u62 62)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5315 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1335,(R Z6879 u118 118),Z1335,Z1335⟩,(R u109 (R u107 Z2419 107) 109),(R Z4195 u22 22)⟩,⟨⟨Z344,(R Z5481 u22 22),Z344,Z344⟩,⟨(R u32 (R u23 Z1580 23) 32),(R (R Z7840 u104 104) u119 119),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,Z2942,(R Z4507 u62 62)⟩,⟨⟨(R Z588 u16 16),(R Z5727 u29 29),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u109 Z1931 109),Z3392,(R (R Z4802 u22 22) u29 29)⟩,⟨⟨Z932,(R Z6172 u16 16),Z932,Z932⟩,(R u107 Z2234 107),Z3762,Z5030⟩⟩,⟨⟨⟨Z173,Z5354,Z173,Z173⟩,⟨Z1381,(R (R Z7028 u116 116) u119 119),Z1381,Z1381⟩,(R u113 Z2508 113),(R Z4254 u22 22)⟩,⟨⟨(R u88 Z387 88),(R Z5593 u26 26),(R u88 Z387 88),(R u88 Z387 88)⟩,Z1678,Z2999,Z4603⟩,⟨⟨(R u109 Z660 109),(R Z5805 u62 62),(R u109 Z660 109),(R u109 Z660 109)⟩,Z2017,Z3465,(R Z4847 u62 62)⟩,⟨⟨Z992,(R Z6340 u119 119),Z992,Z992⟩,(R u43 Z2251 43),Z3830,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5241 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1122 88),Z6729,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 Z2320 109),Z3986⟩,⟨⟨(R u65 Z233 65),(R Z5401 u62 62),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 (R u32 Z1420 32) 60),(R (R Z7377 u16 16) u104 104),(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,(R u49 Z2576 49),(R Z4338 u22 22)⟩,⟨⟨Z500,(R Z5642 u26 26),Z500,Z500⟩,(R u43 Z1789 43),(R u109 Z3150 109),(R Z4688 u62 62)⟩,⟨⟨Z776,(R Z5968 u16 16),Z776,Z776⟩,(R u109 (R u107 Z2129 107) 109),Z3575,Z4932⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5290 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z6843 u116 116),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u109 Z2356 109),Z4096⟩,⟨⟨(R u23 Z308 23),(R Z5448 u22 22),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1506,(R (R Z7618 u104 104) u116 116),Z1506,Z1506⟩,(R u113 Z2726 113),(R Z4452 u26 26)⟩,⟨⟨(R u107 Z542 107),Z5688,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1884 u104 104) u116 116),(R u128 (R (R Z3313 u96 96) u124 124) 128),Z4779⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6076,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2214 43),Z3684,(R Z4986 u26 26)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5320 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R Z6922 u16 16),Z1342,Z1342⟩,(R Z2456 u64 64),Z4220⟩,⟨⟨(R Z350 u87 87),(R Z5488 u22 22),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u23 Z1590 23),(R (R Z2971 u26 26) u62 62),(R Z4530 u29 29)⟩,⟨⟨Z603,(R Z5733 u29 29),Z603,Z603⟩,Z1962,Z3433,(R Z4807 u22 22)⟩,⟨⟨(R u23 Z941 23),(R Z6256 u16 16),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u107 Z2238 107),Z3767,Z5037⟩⟩,⟨⟨⟨Z181,Z5358,Z181,Z181⟩,⟨Z1391,(R Z7178 u16 16),Z1391,Z1391⟩,(R u113 Z2515 113),(R Z4269 u29 29)⟩,⟨⟨(R Z401 u104 104),(R (R Z5603 u26 26) u29 29),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u113 (R u65 Z1723 65) 113),(R u107 Z3041 107),Z4626⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z5821 u62 62),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,Z2035,Z3495,(R Z4858 u29 29)⟩,⟨⟨Z1003,(R Z6392 u119 119),Z1003,Z1003⟩,(R u107 Z2272 107),Z3859,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5252,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1161 23),Z6783,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2324 109),(R Z4000 u26 26)⟩,⟨⟨(R u14 Z258 14),Z5411,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u32 Z1430 32),(R Z7447 u104 104),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u49 Z2591 49),(R Z4351 u22 22)⟩,⟨⟨(R Z507 u78 78),(R Z5657 u29 29),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u107 Z1818 107),Z3211,(R Z4704 u62 62)⟩,⟨⟨Z821,Z6000,Z821,Z821⟩,Z2155,Z3615,Z4940⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5296 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1281,(R Z6863 u104 104),Z1281,Z1281⟩,(R u109 Z2361 109),(R Z4113 u62 62)⟩,⟨⟨(R u23 Z317 23),(R (R Z5456 u22 22) u29 29),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1515 u94 94),(R (R Z7754 u104 104) u116 116),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R Z2759 u22 22) u62 62),(R Z4468 u26 26)⟩,⟨⟨(R u107 Z551 107),Z5697,(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z1888 u104 104) u116 116),Z3322,Z4787⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z6092 u119 119),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u43 Z2224 43),Z3715,Z4997⟩⟩,⟨⟨⟨Z141,(R Z5326 u22 22),Z141,Z141⟩,⟨Z1353,Z6944,Z1353,Z1353⟩,(R (R Z2460 u16 16) u64 64),Z4234⟩,⟨⟨Z366,(R (R Z5497 u22 22) u62 62),Z366,Z366⟩,Z1611,Z2989,(R Z4535 u29 29)⟩,⟨⟨Z614,(R Z5742 u29 29),Z614,Z614⟩,Z1968,Z3439,(R Z4826 u26 26)⟩,⟨⟨Z971,(R (R Z6280 u16 16) u118 118),Z971,Z971⟩,(R u43 Z2243 43),Z3794,Z5046⟩⟩,⟨⟨⟨Z186,(R Z5366 u29 29),Z186,Z186⟩,⟨Z1399,(R Z7297 u16 16),Z1399,Z1399⟩,Z2522,Z4294⟩,⟨⟨(R u65 Z437 65),(R Z5620 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1755,(R u60 Z3067 60),Z4648⟩,⟨⟨(R Z746 u16 16),Z5831,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z2047 u104 104) u119 119),Z3510,Z4882⟩,⟨⟨(R Z1014 u24 24),(R Z6552 u116 116),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u45 Z2300 45),Z3864,(R Z5210 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5220 u22 22) u62 62),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,(R Z6620 u119 119),Z1042,Z1042⟩,(R u45 Z2311 45),Z3881⟩,⟨⟨(R u1 Z195 1),Z5383,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R Z7343 u16 16),Z1409,Z1409⟩,(R u49 Z2528 49),(R Z4321 u22 22)⟩,⟨⟨(R u14 Z466 14),(R (R Z5630 u26 26) u62 62),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1774,(R (R u60 Z3078 60) u64 64),(R Z4667 u62 62)⟩,⟨⟨Z758,(R Z5852 u62 62),Z758,Z758⟩,Z2054,Z3553,(R Z4896 u62 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5263 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u23 Z1169 23) u24 24),Z6795,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,Z2329,Z4032⟩,⟨⟨(R Z295 u78 78),(R (R Z5436 u22 22) u26 26),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1442,(R (R Z7479 u116 116) u118 118),Z1442,Z1442⟩,(R u60 Z2643 60),(R (R Z4364 u22 22) u62 62)⟩,⟨⟨(R u43 Z519 43),(R Z5678 u62 62),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1837,(R u128 Z3241 128),Z4735⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z6036,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,Z2201,Z3620,(R Z4954 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5306,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1293,(R (R Z6874 u116 116) u118 118),Z1293,Z1293⟩,(R u45 (R u43 Z2394 43) 45),Z4190⟩,⟨⟨Z333,(R (R Z5463 u22 22) u29 29),Z333,Z333⟩,⟨(R u32 (R u23 Z1577 23) 32),(R (R (R Z7833 u104 104) u116 116) u118 118),(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,(R u49 Z2902 49),Z4496⟩,⟨⟨Z565,(R (R Z5723 u29 29) u62 62),Z565,Z565⟩,(R u109 Z1924 109),Z3339,(R Z4797 u62 62)⟩,⟨⟨Z926,Z6140,Z926,Z926⟩,(R u107 Z2230 107),Z3758,(R (R Z5010 u29 29) u62 62)⟩⟩,⟨⟨⟨Z160,(R Z5347 u26 26),Z160,Z160⟩,⟨(R Z1359 u94 94),(R Z6998 u119 119),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2505 49),(R Z4248 u62 62)⟩,⟨⟨Z380,(R Z5590 u26 26),Z380,Z380⟩,(R (R Z1623 u87 87) u96 96),(R Z2994 u124 124),(R Z4552 u29 29)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z5794 u62 62),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R (R Z1995 u104 104) u118 118),Z3462,(R (R Z4836 u26 26) u62 62)⟩,⟨⟨(R Z988 u87 87),Z6320,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u60 (R u43 Z2248 43) 60),Z3813,(R Z5195 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5238 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z6721,Z1088,Z1088⟩,(R u109 Z2316 109),Z3886⟩,⟨⟨(R u65 Z226 65),(R Z5395 u62 62),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R (R Z7356 u16 16) u104 104),Z1413,Z1413⟩,(R u113 Z2557 113),(R (R Z4327 u22 22) u29 29)⟩,⟨⟨Z488,(R (R Z5636 u26 26) u62 62),Z488,Z488⟩,Z1781,(R u109 Z3137 109),(R Z4685 u62 62)⟩,⟨⟨Z773,(R Z5868 u62 62),Z773,Z773⟩,Z2064,Z3560,(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5283 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z6833 u104 104),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,(R u45 Z2334 45),(R Z4044 u62 62)⟩,⟨⟨Z302,(R (R Z5443 u22 22) u29 29),Z302,Z302⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z7552 u104 104) u116 116),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u49 Z2682 49),(R Z4444 u26 26)⟩,⟨⟨(R u43 Z530 43),(R Z5685 u62 62),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1858,(R u128 Z3293 128),(R Z4749 u62 62)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6064,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2205,Z3672,(R Z4965 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5316 u22 22) u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,(R Z6881 u119 119),Z1336,Z1336⟩,(R u109 (R u107 Z2420 107) 109),(R Z4202 u26 26)⟩,⟨⟨(R Z347 u87 87),(R Z5483 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u32 (R u23 Z1581 23) 32),(R (R Z7844 u116 116) u118 118),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,Z2946,(R Z4508 u62 62)⟩,⟨⟨(R Z590 u16 16),(R (R Z5730 u29 29) u62 62),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1943,Z3395,(R Z4804 u22 22)⟩,⟨⟨Z933,Z6204,Z933,Z933⟩,(R u107 Z2235 107),Z3763,Z5031⟩⟩,⟨⟨⟨Z175,Z5355,Z175,Z175⟩,⟨Z1382,(R Z7029 u116 116),Z1382,Z1382⟩,(R u113 Z2509 113),(R Z4256 u22 22)⟩,⟨⟨(R u88 Z391 88),(R (R Z5596 u26 26) u62 62),(R u88 Z391 88),(R u88 Z391 88)⟩,(R u49 (R u1 Z1688 1) 49),(R u60 (R u43 Z3005 43) 60),Z4604⟩,⟨⟨(R u109 Z663 109),Z5810,(R u109 Z663 109),(R u109 Z663 109)⟩,Z2018,Z3467,Z4848⟩,⟨⟨Z993,Z6372,Z993,Z993⟩,(R u60 (R u43 Z2252 43) 60),Z3842,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5242 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1124 88),(R Z6742 u104 104),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u109 Z2321 109),(R Z3990 u22 22)⟩,⟨⟨(R u65 Z239 65),Z5403,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1421,(R Z7381 u16 16),Z1421,Z1421⟩,(R u49 Z2578 49),(R Z4344 u22 22)⟩,⟨⟨Z501,(R (R Z5645 u26 26) u62 62),Z501,Z501⟩,(R u43 Z1792 43),(R u109 Z3151 109),Z4692⟩,⟨⟨Z808,Z5972,Z808,Z808⟩,(R u109 (R u107 Z2139 107) 109),Z3578,(R Z4935 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5291,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6844 u118 118),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u109 Z2357 109),Z4101⟩,⟨⟨Z309,(R Z5449 u22 22),Z309,Z309⟩,⟨Z1507,(R Z7621 u104 104),Z1507,Z1507⟩,(R (R Z2731 u118 118) u119 119),(R (R Z4461 u26 26) u62 62)⟩,⟨⟨(R u107 Z545 107),(R Z5691 u62 62),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1885 u104 104),Z3318,(R Z4782 u62 62)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6080 u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2221 43),Z3707,(R (R Z4989 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5321 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R (R Z6926 u16 16) u104 104),Z1343,Z1343⟩,(R Z2457 u16 16),Z4224⟩,⟨⟨(R Z351 u87 87),(R Z5489 u22 22),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1591,Z2978,(R Z4532 u29 29)⟩,⟨⟨Z608,(R (R Z5736 u29 29) u62 62),Z608,Z608⟩,Z1964,Z3434,(R Z4808 u22 22)⟩,⟨⟨(R u23 Z954 23),(R Z6264 u16 16),(R u23 Z954 23),(R u23 Z954 23)⟩,(R u107 Z2239 107),Z3771,(R Z5040 u62 62)⟩⟩,⟨⟨⟨Z182,(R Z5361 u62 62),Z182,Z182⟩,⟨Z1393,(R (R Z7182 u16 16) u104 104),Z1393,Z1393⟩,(R u113 Z2516 113),(R Z4271 u29 29)⟩,⟨⟨Z406,(R (R (R Z5606 u26 26) u29 29) u62 62),Z406,Z406⟩,Z1731,(R u107 Z3044 107),Z4628⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5823,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R (R Z2043 u104 104) u119 119),Z3496,Z4868⟩,⟨⟨Z1004,Z6420,Z1004,Z1004⟩,(R u107 Z2273 107),Z3860,(R Z5206 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5253,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1164 23),(R Z6787 u104 104),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2325 109),Z4024⟩,⟨⟨(R u14 Z262 14),(R Z5417 u62 62),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u60 (R u32 Z1431 32) 60),(R Z7448 u116 116),(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,(R u113 Z2616 113),(R Z4352 u22 22)⟩,⟨⟨(R Z508 u78 78),(R Z5658 u29 29),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u107 Z1819 107),(R Z3232 u64 64),Z4706⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z6006 u104 104),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z2175,Z3616,(R Z4941 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5298,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1283,(R (R Z6869 u104 104) u116 116),Z1283,Z1283⟩,(R u109 Z2363 109),(R Z4114 u62 62)⟩,⟨⟨(R u23 Z320 23),(R (R Z5457 u22 22) u29 29),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1516 u94 94),(R (R Z7755 u104 104) u118 118),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u23 Z2802 23),Z4484⟩,⟨⟨(R u107 Z554 107),(R Z5700 u62 62),(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1889 u104 104) u116 116),Z3324,(R Z4788 u29 29)⟩,⟨⟨(R Z906 u22 22),(R Z6108 u16 16),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u43 Z2225 43),Z3716,(R Z5000 u62 62)⟩⟩,⟨⟨⟨Z146,(R Z5340 u26 26),Z146,Z146⟩,⟨(R Z1354 u94 94),Z6994,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u128 Z2477 128),Z4236⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5501 u22 22) u62 62),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1614,Z2990,(R Z4536 u29 29)⟩,⟨⟨Z615,(R (R Z5745 u29 29) u62 62),Z615,Z615⟩,(R (R Z1990 u104 104) u118 118),Z3451,(R Z4829 u26 26)⟩,⟨⟨Z982,(R (R Z6284 u16 16) u119 119),Z982,Z982⟩,(R u43 Z2244 43),Z3799,(R Z5049 u62 62)⟩⟩,⟨⟨⟨Z187,(R Z5367 u29 29),Z187,Z187⟩,⟨Z1403,(R (R Z7302 u16 16) u116 116),Z1403,Z1403⟩,(R u49 Z2523 49),Z4295⟩,⟨⟨(R u65 Z440 65),(R (R Z5623 u26 26) u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1768,(R (R u60 Z3073 60) u64 64),Z4652⟩,⟨⟨(R Z747 u16 16),(R Z5837 u62 62),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z2048 u119 119),Z3517,(R Z4887 u62 62)⟩,⟨⟨(R u88 Z1016 88),(R Z6556 u118 118),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u45 Z2301 45),Z3866,(R (R Z5211 u22 22) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5221 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z6676 u116 116) u118 118),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u109 Z2313 109),Z3883⟩,⟨⟨(R u1 Z200 1),(R Z5388 u62 62),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,(R (R Z7347 u16 16) u104 104),Z1410,Z1410⟩,(R u49 Z2529 49),(R Z4323 u22 22)⟩,⟨⟨(R u14 Z470 14),(R Z5631 u26 26),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1775,Z3105,(R Z4668 u62 62)⟩,⟨⟨Z764,(R Z5855 u62 62),Z764,Z764⟩,Z2058,Z3555,Z4897⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5266 u29 29) u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1239 88),(R Z6800 u104 104),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u45 Z2330 45),(R Z4041 u62 62)⟩,⟨⟨(R Z297 u78 78),(R (R Z5438 u22 22) u26 26),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1447,(R (R Z7480 u116 116) u119 119),Z1447,Z1447⟩,(R u60 Z2648 60),(R Z4421 u26 26)⟩,⟨⟨(R u43 Z522 43),Z5679,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1840,(R u128 Z3244 128),(R Z4736 u22 22)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6040 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2202,Z3639,(R (R Z4955 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5312 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R (R Z6875 u116 116) u119 119),Z1304,Z1304⟩,(R u45 (R u43 Z2395 43) 45),Z4192⟩,⟨⟨Z335,(R Z5476 u22 22),Z335,Z335⟩,⟨(R u32 Z1578 32),(R (R (R Z7834 u104 104) u116 116) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2921 113),(R Z4505 u62 62)⟩,⟨⟨Z579,(R Z5724 u29 29),Z579,Z579⟩,(R u109 Z1925 109),Z3357,(R (R Z4800 u22 22) u26 26)⟩,⟨⟨Z927,(R Z6152 u116 116),Z927,Z927⟩,(R u107 Z2232 107),Z3759,(R Z5011 u29 29)⟩⟩,⟨⟨⟨Z164,(R (R Z5350 u26 26) u62 62),Z164,Z164⟩,⟨Z1360,(R Z7025 u104 104),Z1360,Z1360⟩,(R u113 Z2506 113),Z4250⟩,⟨⟨(R u88 Z382 88),(R Z5591 u26 26),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u32 (R u30 Z1626 30) 32),(R Z2995 u124 124),Z4592⟩,⟨⟨(R u109 Z657 109),Z5795,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1996,Z3463,(R Z4837 u26 26)⟩,⟨⟨Z989,(R Z6332 u116 116),Z989,Z989⟩,(R u43 Z2249 43),Z3817,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5239 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1089 u87 87),(R Z6725 u104 104),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u109 Z2317 109),Z3946⟩,⟨⟨(R u65 Z231 65),Z5396,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1418 32),(R (R Z7357 u16 16) u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u113 Z2558 113),(R (R Z4328 u22 22) u29 29)⟩,⟨⟨Z489,(R Z5638 u26 26),Z489,Z489⟩,Z1782,(R u109 Z3141 109),(R Z4686 u62 62)⟩,⟨⟨Z774,Z5956,Z774,Z774⟩,Z2067,Z3561,(R Z4924 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5286,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R Z6834 u116 116),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,(R u45 (R u14 Z2336 14) 45),Z4056⟩,⟨⟨(R u23 Z303 23),(R Z5446 u22 22),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1503,(R Z7555 u104 104),Z1503,Z1503⟩,(R u49 Z2688 49),(R Z4449 u26 26)⟩,⟨⟨(R u43 Z531 43),Z5686,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1862,(R u128 (R u120 Z3298 120) 128),Z4750⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6070,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2212 43),Z3674,(R Z4984 u26 26)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5318 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1337,(R Z6895 u104 104),Z1337,Z1337⟩,(R u109 (R u107 Z2421 107) 109),(R Z4204 u26 26)⟩,⟨⟨Z348,(R (R Z5486 u22 22) u62 62),Z348,Z348⟩,⟨(R u32 Z1582 32),(R (R Z7849 u118 118) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u60 Z2949 60),Z4512⟩,⟨⟨(R Z591 u16 16),(R Z5731 u29 29),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1955,Z3399,(R Z4805 u22 22)⟩,⟨⟨Z934,(R Z6236 u16 16),Z934,Z934⟩,(R u107 Z2236 107),Z3764,(R Z5034 u62 62)⟩⟩,⟨⟨⟨Z176,Z5356,Z176,Z176⟩,⟨Z1383,(R Z7032 u118 118),Z1383,Z1383⟩,(R u113 Z2511 113),Z4265⟩,⟨⟨(R u88 Z393 88),(R Z5597 u26 26),(R u88 Z393 88),(R u88 Z393 88)⟩,(R u113 (R u65 Z1714 65) 113),(R u60 (R u43 Z3009 43) 60),Z4620⟩,⟨⟨(R u109 Z664 109),(R Z5816 u62 62),(R u109 Z664 109),(R u109 Z664 109)⟩,Z2020,Z3488,(R Z4854 u29 29)⟩,⟨⟨Z998,(R Z6384 u116 116),Z998,Z998⟩,(R u107 Z2269 107),Z3854,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5245 u26 26) u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1133 88),(R Z6758 u104 104),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z2322 109),(R Z3992 u22 22)⟩,⟨⟨Z247,(R Z5406 u62 62),Z247,Z247⟩,⟨(R u60 Z1422 60),(R Z7405 u104 104),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u49 Z2579 49),(R Z4349 u22 22)⟩,⟨⟨Z505,(R Z5646 u26 26),Z505,Z505⟩,Z1807,(R u128 Z3196 128),(R Z4701 u62 62)⟩,⟨⟨Z810,Z5976,Z810,Z810⟩,(R u109 (R u107 Z2140 107) 109),Z3613,Z4936⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5292,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1278 u26 26),(R Z6845 u119 119),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u109 Z2358 109),Z4103⟩,⟨⟨(R u23 Z310 23),(R (R Z5452 u22 22) u62 62),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1513 u94 94),(R Z7744 u118 118),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R Z4462 u26 26) u62 62)⟩,⟨⟨(R u107 Z547 107),Z5693,(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1886 u104 104) u116 116),Z3319,(R Z4784 u22 22)⟩,⟨⟨Z883,(R Z6084 u116 116),Z883,Z883⟩,(R u43 Z2222 43),Z3708,(R Z4990 u26 26)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5322 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z6936,Z1347,Z1347⟩,(R (R Z2458 u16 16) u64 64),Z4228⟩,⟨⟨(R Z352 u87 87),(R (R Z5492 u22 22) u62 62),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u23 Z1592 23),Z2979,(R Z4533 u29 29)⟩,⟨⟨Z612,(R Z5738 u29 29),Z612,Z612⟩,Z1965,Z3436,(R (R Z4811 u22 22) u62 62)⟩,⟨⟨Z960,(R (R Z6272 u16 16) u104 104),Z960,Z960⟩,(R u107 Z2240 107),Z3773,Z5042⟩⟩,⟨⟨⟨Z184,Z5362,Z184,Z184⟩,⟨Z1397,Z7249,Z1397,Z1397⟩,(R u113 Z2518 113),Z4288⟩,⟨⟨(R u1 Z414 1),(R (R Z5607 u26 26) u29 29),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1742,(R u107 Z3045 107),Z4632⟩,⟨⟨Z724,(R Z5826 u62 62),Z724,Z724⟩,(R Z2044 u104 104),Z3498,(R Z4874 u62 62)⟩,⟨⟨Z1005,(R Z6516 u116 116),Z1005,Z1005⟩,(R u107 Z2275 107),Z3861,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5256 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1166 23),(R Z6788 u116 116),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 Z2326 109),Z4029⟩,⟨⟨Z277,(R (R Z5431 u22 22) u26 26),Z277,Z277⟩,⟨(R u60 (R u32 Z1432 32) 60),(R Z7449 u118 118),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,(R u113 Z2617 113),(R (R Z4361 u22 22) u62 62)⟩,⟨⟨(R Z510 u78 78),(R (R Z5661 u29 29) u62 62),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u107 Z1827 107),(R Z3234 u64 64),Z4708⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z6008 u104 104),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,Z2176,Z3617,Z4947⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5301 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1284,(R (R Z6870 u104 104) u118 118),Z1284,Z1284⟩,(R Z2381 u78 78),(R Z4115 u62 62)⟩,⟨⟨Z328,(R (R Z5458 u22 22) u29 29),Z328,Z328⟩,⟨(R Z1517 u94 94),(R (R Z7756 u104 104) u119 119),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u23 Z2805 23),Z4488⟩,⟨⟨(R u107 Z556 107),Z5701,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u45 Z1892 45),Z3325,Z4792⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6112,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u107 Z2227 107),Z3719,Z5001⟩⟩,⟨⟨⟨Z152,(R (R Z5341 u26 26) u29 29),Z152,Z152⟩,⟨(R Z1355 u94 94),(R Z6995 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u128 Z2480 128),(R Z4245 u62 62)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5502 u22 22),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1617,Z2991,(R (R Z4546 u29 29) u62 62)⟩,⟨⟨Z616,(R Z5746 u29 29),Z616,Z616⟩,(R Z1991 u104 104),Z3452,(R Z4830 u26 26)⟩,⟨⟨(R Z983 u87 87),Z6296,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u60 (R u43 Z2245 43) 60),Z3800,Z5050⟩⟩,⟨⟨⟨Z188,(R Z5368 u29 29),Z188,Z188⟩,⟨Z1404,(R Z7310 u16 16),Z1404,Z1404⟩,(R u49 Z2524 49),Z4296⟩,⟨⟨Z455,(R Z5624 u26 26),Z455,Z455⟩,Z1769,(R (R u60 Z3074 60) u64 64),Z4655⟩,⟨⟨(R Z748 u16 16),Z5838,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2050,Z3521,Z4889⟩,⟨⟨(R u88 Z1026 88),(R Z6560 u119 119),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u45 Z2306 45),Z3868,(R Z5214 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5235 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R Z6680 u116 116) u119 119),Z1076,Z1076⟩,(R u109 Z2314 109),Z3884⟩,⟨⟨Z218,Z5391,Z218,Z218⟩,⟨Z1411,(R Z7354 u16 16),Z1411,Z1411⟩,(R u49 Z2530 49),(R (R Z4325 u22 22) u29 29)⟩,⟨⟨(R u14 Z472 14),(R Z5632 u26 26),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1779,(R u45 Z3117 45),Z4672⟩,⟨⟨Z767,Z5856,Z767,Z767⟩,Z2060,Z3557,(R Z4903 u62 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5267 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z6803 u119 119),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u45 Z2331 45),(R Z4042 u62 62)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5441 u22 22) u26 26) u62 62),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1453,(R Z7484 u118 118),Z1453,Z1453⟩,(R Z2651 u56 56),(R Z4423 u26 26)⟩,⟨⟨(R u43 Z525 43),Z5681,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1853,(R Z3263 u119 119),(R Z4738 u26 26)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6044,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2203,Z3651,(R Z4961 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5314 u22 22) u26 26),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1305,(R Z6876 u116 116),Z1305,Z1305⟩,(R u109 (R u107 Z2409 107) 109),(R Z4193 u22 22)⟩,⟨⟨Z341,(R (R Z5479 u22 22) u62 62),Z341,Z341⟩,⟨(R u32 Z1579 32),(R (R Z7838 u104 104) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2928 113),(R Z4506 u62 62)⟩,⟨⟨(R Z586 u16 16),(R Z5726 u29 29),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u109 Z1930 109),Z3363,(R Z4801 u22 22)⟩,⟨⟨Z930,(R Z6156 u118 118),Z930,Z930⟩,(R u107 Z2233 107),Z3760,(R Z5027 u62 62)⟩⟩,⟨⟨⟨Z172,(R Z5351 u26 26),Z172,Z172⟩,⟨Z1362,(R (R Z7027 u116 116) u118 118),Z1362,Z1362⟩,(R u113 Z2507 113),Z4252⟩,⟨⟨(R u88 Z385 88),(R Z5592 u26 26),(R u88 Z385 88),(R u88 Z385 88)⟩,(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R Z2998 u124 124),Z4596⟩,⟨⟨(R u109 Z659 109),Z5802,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2006,Z3464,Z4844⟩,⟨⟨Z991,(R Z6336 u118 118),Z991,Z991⟩,(R u60 (R u43 Z2250 43) 60),Z3818,(R Z5197 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5240 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u87 87),(R Z6726 u116 116),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2319 109),Z3970⟩,⟨⟨(R u65 Z232 65),Z5398,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1419 32),(R (R Z7358 u16 16) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2574 u116 116) u118 118),(R Z4337 u22 22)⟩,⟨⟨Z499,(R (R Z5641 u26 26) u62 62),Z499,Z499⟩,Z1784,(R u109 Z3147 109),(R Z4687 u62 62)⟩,⟨⟨Z775,Z5960,Z775,Z775⟩,(R u45 (R u43 Z2103 43) 45),Z3572,Z4931⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5287,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R Z6842 u104 104),Z1254,Z1254⟩,(R u45 (R u14 Z2338 14) 45),Z4092⟩,⟨⟨(R u23 Z306 23),(R Z5447 u22 22),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1505,(R (R Z7558 u116 116) u119 119),Z1505,Z1505⟩,(R u113 Z2725 113),(R Z4451 u26 26)⟩,⟨⟨(R u43 Z532 43),Z5687,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1863,(R u128 (R u120 Z3304 120) 128),(R Z4771 u26 26)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6072,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2213 43),Z3680,(R Z4985 u26 26)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5319 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z6918 u16 16),Z1341,Z1341⟩,Z2435,(R Z4212 u29 29)⟩,⟨⟨(R Z349 u87 87),(R Z5487 u22 22),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1589 23),(R u60 Z2960 60),(R Z4528 u29 29)⟩,⟨⟨Z602,(R Z5732 u29 29),Z602,Z602⟩,Z1959,Z3432,(R Z4806 u22 22)⟩,⟨⟨Z936,(R Z6240 u16 16),Z936,Z936⟩,(R u107 Z2237 107),Z3765,Z5035⟩⟩,⟨⟨⟨Z178,Z5357,Z178,Z178⟩,⟨Z1385,(R Z7034 u119 119),Z1385,Z1385⟩,(R u113 Z2513 113),Z4267⟩,⟨⟨(R u88 Z396 88),(R (R Z5602 u26 26) u29 29),(R u88 Z396 88),(R u88 Z396 88)⟩,(R u113 (R u65 Z1720 65) 113),(R u43 Z3018 43),Z4624⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z5817,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,Z2022,Z3491,(R (R Z4857 u29 29) u62 62)⟩,⟨⟨Z999,(R Z6388 u118 118),Z999,Z999⟩,(R u107 Z2270 107),Z3858,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5246 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z6773 u16 16) u104 104),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u109 Z2323 109),(R Z3998 u26 26)⟩,⟨⟨(R u14 Z249 14),(R Z5410 u62 62),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u60 Z1423 60),(R Z7408 u119 119),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u49 Z2588 49),(R Z4350 u22 22)⟩,⟨⟨(R Z506 u78 78),(R (R Z5652 u26 26) u62 62),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u107 Z1815 107),(R (R Z3209 u94 94) u118 118),(R Z4703 u62 62)⟩,⟨⟨Z812,Z5992,Z812,Z812⟩,(R u109 (R u107 Z2141 107) 109),Z3614,(R Z4937 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5293,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z6857 u104 104),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u109 Z2360 109),Z4104⟩,⟨⟨(R u23 Z314 23),(R Z5453 u22 22),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1514 u94 94),(R Z7748 u104 104),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2757 u22 22) u56 56),(R (R Z4463 u26 26) u62 62)⟩,⟨⟨(R u107 Z548 107),(R Z5696 u62 62),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1887 u116 116),Z3320,(R Z4786 u26 26)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z6088 u118 118),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,(R u43 Z2223 43),Z3710,Z4996⟩⟩,⟨⟨⟨Z139,(R (R Z5325 u22 22) u62 62),Z139,Z139⟩,⟨Z1348,(R Z6941 u116 116),Z1348,Z1348⟩,(R (R Z2459 u16 16) u64 64),Z4232⟩,⟨⟨Z353,(R Z5494 u22 22),Z353,Z353⟩,Z1610,Z2982,(R Z4534 u29 29)⟩,⟨⟨Z613,(R (R Z5741 u29 29) u62 62),Z613,Z613⟩,Z1967,Z3437,(R Z4812 u22 22)⟩,⟨⟨Z970,(R (R Z6276 u16 16) u116 116),Z970,Z970⟩,(R u107 Z2241 107),Z3774,(R Z5045 u62 62)⟩⟩,⟨⟨⟨Z185,(R Z5365 u29 29),Z185,Z185⟩,⟨Z1398,(R Z7293 u16 16),Z1398,Z1398⟩,(R u113 Z2521 113),Z4293⟩,⟨⟨(R u1 Z420 1),(R Z5617 u26 26),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1748,(R Z3047 u124 124),(R Z4644 u62 62)⟩,⟨⟨Z735,Z5827,Z735,Z735⟩,(R (R Z2046 u104 104) u119 119),Z3500,(R Z4881 u62 62)⟩,⟨⟨Z1009,Z6540,Z1009,Z1009⟩,(R u107 Z2277 107),Z3863,(R (R Z5209 u22 22) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5257,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1167 23),(R Z6790 u119 119),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 Z2327 109),Z4030⟩,⟨⟨Z286,(R (R (R Z5432 u22 22) u26 26) u29 29),Z286,Z286⟩,⟨(R u60 Z1433 60),(R (R Z7474 u104 104) u116 116),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R Z2626 u116 116) u119 119),(R (R Z4362 u22 22) u62 62)⟩,⟨⟨(R Z511 u78 78),(R Z5662 u29 29),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u107 Z1828 107),(R Z3235 u64 64),(R Z4730 u62 62)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6012 u116 116),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z2177,Z3618,(R Z4950 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5302,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1286,(R (R Z6871 u104 104) u119 119),Z1286,Z1286⟩,(R u45 (R u43 Z2383 43) 45),(R Z4116 u62 62)⟩,⟨⟨Z330,(R (R Z5459 u22 22) u29 29),Z330,Z330⟩,⟨Z1518,(R (R Z7759 u116 116) u118 118),Z1518,Z1518⟩,(R u23 Z2807 23),Z4493⟩,⟨⟨(R u107 Z557 107),(R Z5707 u62 62),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u45 Z1899 45),Z3327,Z4793⟩,⟨⟨Z920,Z6116,Z920,Z920⟩,(R u107 Z2228 107),Z3724,(R Z5006 u29 29)⟩⟩,⟨⟨⟨Z158,(R Z5344 u26 26),Z158,Z158⟩,⟨(R Z1356 u94 94),(R Z6996 u116 116),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R Z2483 u104 104),(R Z4246 u62 62)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5508 u22 22) u62 62),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R (R Z1620 u87 87) u96 96),Z2992,(R (R Z4548 u29 29) u62 62)⟩,⟨⟨Z617,(R (R Z5752 u29 29) u62 62),Z617,Z617⟩,(R (R Z1992 u104 104) u118 118),Z3454,(R Z4831 u26 26)⟩,⟨⟨(R Z984 u87 87),Z6308,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2246 43),Z3810,(R Z5056 u62 62)⟩⟩,⟨⟨⟨Z189,(R (R Z5371 u29 29) u62 62),Z189,Z189⟩,⟨Z1407,(R Z7313 u16 16),Z1407,Z1407⟩,(R u49 Z2525 49),(R Z4306 u62 62)⟩,⟨⟨Z459,(R Z5626 u26 26),Z459,Z459⟩,Z1770,(R (R u60 Z3075 60) u64 64),Z4656⟩,⟨⟨(R Z749 u16 16),(R Z5841 u62 62),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2051,Z3536,(R Z4892 u62 62)⟩,⟨⟨(R u88 Z1027 88),(R Z6608 u104 104),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u45 Z2307 45),Z3875,(R Z5216 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17787 ok17787)
