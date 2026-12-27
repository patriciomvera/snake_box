import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s30882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 8264979109117012951084) (lf 11611185285) (lf 11611185285)) (node (lf 130306960629957) (lf 140746615554056) (lf 130306960629957) (lf 130306960629957)) (lf 16040911055)) (node (node (lf 1253513) (lf 927848736225869854) (lf 1253513) (lf 1253513)) (node (lf 1466515) (lf 1004384089891045384) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 936852086116188174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249034477)) (node (node (lf 14027071629) (lf 837753097467166744) (lf 14027071629) (lf 14027071629)) (node (lf 69823216705567) (lf 122608298491966) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 107764757299268) (lf 2056347) (lf 2056347)) (lf 3244303)) (node (node (lf 972861642219094152) (lf 1008900880973791260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 129757338239032) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1098981674580869162) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 1335443) (lf 878296495538143256) (lf 1335443) (lf 1335443)) (node (lf 10994736873683535806474) (lf 7527136375461634375738) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 846758103201513484) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1657384043480219696)) (node (node (lf 11476885643) (lf 900822190994817082) (lf 11476885643) (lf 11476885643)) (node (lf 134153036513444) (lf 1004392886252634124) (lf 134153036513444) (lf 134153036513444)) (node (lf 1728711) (lf 1062952876085444628) (lf 1728711) (lf 1728711)) (lf 1153058959936684220)) (node (node (lf 7748434236364146507923) (lf 9371657641756916432920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2089151) (lf 950363985986175012) (lf 2089151) (lf 2089151)) (node (lf 778319) (lf 1044949473497514064) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 927851479636181020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485861384) (lf 134154580099188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 130854501072944) (lf 7449927719) (lf 7449927719)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 1143997876691820568) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 9371900854828492554298) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 765688906225369100) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 13758472331) (lf 927848738507571264) (lf 13758472331) (lf 13758472331)) (node (lf 11585104751532957909034) (lf 122608164126734) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288921) (lf 10737811494) (lf 6510288921) (lf 6510288921)) (lf 9445881518900173848766)) (node (node (lf 954846693886673028) (lf 7379562404179991855128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1153027620231151776) (lf 129757338239014) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345441489) (lf 1153014974101405732) (lf 141302345441489) (lf 141302345441489)) (lf 3309863)) (node (node (lf 8191075032088930599054) (lf 7379472335485979164702) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5167996939) (lf 140751447679056) (lf 5167996939) (lf 5167996939)) (node (lf 7181262891) (lf 140753058463800) (lf 7181262891) (lf 7181262891)) (lf 3539291))) (node (node (node (lf 40133852209157) (lf 113262784528412) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040583339) (lf 9371954901322555981888) (lf 16040583339) (lf 16040583339)) (node (lf 679955) (lf 1098981672567603212) (lf 679955) (lf 679955)) (lf 2056315)) (node (node (lf 13892706439) (lf 1008918479804039244) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 1071972719723921428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007691) (lf 104464342564912) (lf 1007691) (lf 1007691)) (lf 3326211)) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 125908377215173) (lf 129757338239024) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 12616859686) (lf 1876163) (lf 1876163)) (lf 3211577)) (node (node (lf 319523) (lf 7822284265248361283614) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 7674485120582419595272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 1099009163579523182) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3441009)))) (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 1324114368157466630) (lf 7600923344060025405484) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854109071898132676) (lf 936852085713534984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976913)) (node (node (lf 1138699) (lf 1008913529518686238) (lf 1138699) (lf 1138699)) (node (lf 12550824083) (lf 950357387037261832) (lf 12550824083) (lf 12550824083)) (node (lf 680007) (lf 140750105985038) (lf 680007) (lf 680007)) (lf 16846266557)) (node (node (lf 114358739894408) (lf 927825091356753944) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115691405471) (lf 129756533358700) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 130854501482606) (lf 6510321741) (lf 6510321741)) (lf 3178773)) (node (node (lf 2080612379) (lf 918836583665713180) (lf 2080612379) (lf 2080612379)) (node (lf 44535120453701) (lf 17181696056) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1153051258388316202) (lf 15906709733) (lf 15906709733)) (lf 3408201))) (node (node (node (lf 872488965) (lf 878304192119652376) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 9371810782835944980538) (lf 15772000427) (lf 15772000427)) (node (lf 8191291231262545068174) (lf 87970325856268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443662515)) (node (node (lf 24740957888523) (lf 954865386523361338) (lf 24740957888523) (lf 24740957888523)) (node (lf 134153036398740) (lf 122604942196748) (lf 134153036398740) (lf 134153036398740)) (node (lf 1826967) (lf 1153035863748902932) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 15944596496389) (lf 7527046284777389129752) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738356228145) (lf 1062965521542905892) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 1062977066146562152) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 1279072873654419468) (lf 927853678659469340) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128107668906181) (lf 1062972120357503038) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 140750239547440) (lf 16577847527) (lf 16577847527)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 89620801110044) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 7822320312737077985344) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858317001) (lf 103363488645132) (lf 114912858317001) (lf 114912858317001)) (lf 17114783987)) (node (node (lf 112711552835717) (lf 1008911880586788928) (lf 112711552835717) (lf 112711552835717)) (node (lf 105016045559987) (lf 140751649488910) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272277) (lf 93469226172458) (lf 15101272277) (lf 15101272277)) (lf 141304358772929)) (node (node (lf 1677910023) (lf 8265006119719660945432) (lf 1677910023) (lf 1677910023)) (node (lf 1614019) (lf 122606955397162) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 140748494602276) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309867)) (node (node (lf 8191210140077751713934) (lf 8264916051025648255006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 1099005867393450088) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 1062957276816310340) (lf 15906726059) (lf 15906726059)) (lf 3440993))) (node (node (node (lf 1188989885655097350) (lf 123158389325852) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15973466282) (lf 9371864833728054919240) (lf 15973466282) (lf 15973466282)) (node (lf 1728659) (lf 8707908114877520871436) (lf 1728659) (lf 1728659)) (lf 8255332411)) (node (node (lf 113810124955787) (lf 1144026468625399884) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227823600260169882) (lf 122606553661476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 129753110380592) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 31337759285257) (lf 900806791724777500) (lf 31337759285257) (lf 31337759285257)) (node (lf 7822338331541218279556) (lf 116011094655026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 17181409318) (lf 1892515) (lf 1892515)) (lf 3506491)) (node (node (lf 1400995) (lf 9371846796239801221150) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114897932) (lf 87970057486344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 8560226106682844512324) (lf 15906676941) (lf 15906676941)) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 89620398440472) (lf 1204357) (lf 1204357)) (node (lf 1343624) (lf 9371846803936382615596) (lf 1343624) (lf 1343624)) (node (lf 8707854107422429315212) (lf 140750105935880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449747505)) (node (node (lf 2885804043) (lf 864785690951942188) (lf 2885804043) (lf 2885804043)) (node (lf 16443220147) (lf 950373879711924232) (lf 16443220147) (lf 16443220147)) (node (lf 581655) (lf 765699907515662356) (lf 581655) (lf 581655)) (lf 17248919773)) (node (node (lf 3422724115) (lf 6346391613663047041048) (lf 3422724115) (lf 3422724115)) (node (lf 12953575583) (lf 116009482895396) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 936853186835775550) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 3959676955) (lf 1144016568389681180) (lf 3959676955) (lf 3959676955)) (node (lf 57729796874309) (lf 116012436914256) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 12616925232) (lf 16443613413) (lf 16443613413)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 9371846811632964010042) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 738667307924226060) (lf 1712209) (lf 1712209)) (lf 7852564565)) (node (node (lf 42334217805837) (lf 1144016568389681187) (lf 42334217805837) (lf 42334217805837)) (node (lf 16510238870) (lf 1044957718492545036) (lf 16510238870) (lf 16510238870)) (node (lf 9076798002143725928598) (lf 765702107344224292) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884494345342271550)) (node (node (lf 10182981044251920580612) (lf 9371720692151699734552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047669808) (lf 116009885581350) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1071986464424575084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195173)) (node (node (lf 10551960982613777399830) (lf 954876376337989660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7969930299079227113608) (lf 1062965523690389572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860263) (lf 140753058463792) (lf 860263) (lf 860263)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 102265520603164) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 7822338327135587500096) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 103363488710668) (lf 14027448521) (lf 14027448521)) (lf 2023655)) (node (node (lf 43432789794823) (lf 1144021520621748288) (lf 43432789794823) (lf 43432789794823)) (node (lf 138001394393259) (lf 116008409153556) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272217) (lf 855777398426681386) (lf 15101272217) (lf 15101272217)) (lf 3187075)) (node (node (lf 10671562903) (lf 8265042148516679974936) (lf 10671562903) (lf 10671562903)) (node (lf 46734412161093) (lf 1062965521945559082) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 936852087592583204) (lf 843877) (lf 843877)) (lf 3244337)) (node (node (lf 15100813471) (lf 7527109338470707314718) (lf 15100813471) (lf 15100813471)) (node (lf 13893197963) (lf 140753327775852) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1071971073140834384) (lf 16846250155) (lf 16846250155)) (lf 3539297))) (node (node (node (lf 13490004103) (lf 774708756708950046) (lf 13490004103) (lf 13490004103)) (node (lf 4362477613) (lf 7822347340931912024140) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632900) (lf 1153055654421626892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427)) (node (node (lf 9597722761) (lf 1008922877850550356) (lf 9597722761) (lf 9597722761)) (node (lf 12685107373) (lf 14161281072) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 103366039699506) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 10330573028832560988168) (lf 1008893184392282140) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630279) (lf 1062965522482430002) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 140748897255466) (lf 1990851) (lf 1990851)) (lf 3408193)) (node (node (lf 10773348923200854310916) (lf 7822347315643144585246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871749) (lf 846766899026231304) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1153051260133146692) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 878288798956634136) (lf 1597575) (lf 1597575)) (node (lf 1900680) (lf 8265096202707324796972) (lf 1900680) (lf 1900680)) (node (lf 61028331806735) (lf 8707800026287440527368) (lf 61028331806735) (lf 61028331806735)) (lf 7047094321)) (node (node (lf 11476770955) (lf 1144021519279570988) (lf 11476770955) (lf 11476770955)) (node (lf 16443220133) (lf 1071972718918615048) (lf 16443220133) (lf 16443220133)) (node (lf 1827033) (lf 1062937482922655764) (lf 1827033) (lf 1827033)) (lf 16443613373)) (node (node (lf 10403094675) (lf 7526983234382605828120) (lf 10403094675) (lf 10403094675)) (node (lf 17114325179) (lf 950357388916310052) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 936856485370658884) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 12550627475) (lf 954868679756480540) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877828) (lf 129756533588076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 107764756545584) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 4630683653) (lf 927848735823216664) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 7822347331036307374138) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 8707601870102859120652) (lf 53331750412361) (lf 53331750412361)) (lf 16443547861)) (node (node (lf 9887797121271134789642) (lf 900827140743299136) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 171528109367320) (lf 1004392886386851854) (lf 171528109367320) (lf 171528109367320)) (node (lf 729173) (lf 882795697656070180) (lf 729173) (lf 729173)) (lf 141304358887615)) (node (node (lf 14295408787) (lf 7600896311467144855576) (lf 14295408787) (lf 14295408787)) (node (lf 141300197728417) (lf 14161510438) (lf 141300197728417) (lf 141300197728417)) (node (lf 1585320401457315920) (lf 765702099828031524) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162407)) (node (node (lf 88521357615255) (lf 1144030862041055260) (lf 88521357615255) (lf 88521357615255)) (node (lf 8560262142083443753096) (lf 1062965524495695952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 17181409336) (lf 128108541542600) (lf 128108541542600)) (lf 3539287))) (node (node (node (lf 9597689991) (lf 109962102112284) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 8265069192104676802624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 936852085981970444) (lf 15101206733) (lf 15101206733)) (lf 1693418338862825528)) (node (node (lf 1171595) (lf 1008916280780783688) (lf 1171595) (lf 1171595)) (node (lf 138001528610987) (lf 950373880517230612) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 1098971778305130538) (lf 1007709) (lf 1007709)) (lf 3252619)) (node (node (lf 1237139) (lf 9371864807339775852568) (lf 1237139) (lf 1237139)) (node (lf 97926681079912863791333380) (lf 14161510448) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 140750106165284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 123708011454617) (lf 9371783745845017919518) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928820162629) (lf 140753864646772) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 140753059151976) (lf 7315742797) (lf 7315742797)) (lf 3342691))) (node (node (node (lf 10268778629) (lf 864780749256523806) (lf 10268778629) (lf 10268778629)) (node (lf 1378164162030886946) (lf 9371900864724097204300) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 9003002018649834406084) (lf 103363622780942) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816699)) (node (node (lf 14026924169) (lf 1144037459110920259) (lf 14026924169) (lf 14026924169)) (node (lf 1564735) (lf 12617777235) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 127554087092280) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 119307817394325) (lf 900814488306286620) (lf 119307817394325) (lf 119307817394325)) (node (lf 6912860231) (lf 14161510456) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 936852087995236394) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 11611185285) (lf 9371954882630858309662) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 7674611221371986198536) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1153055658985029712) (lf 7449927759) (lf 7449927759)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 9371783753541599313964) (lf 15369347237) (lf 15369347237)) (node (lf 121509793800333) (lf 7674647250169005228040) (lf 121509793800333) (lf 121509793800333)) (lf 17114718415)) (node (node (lf 13490135177) (lf 954852741804097566) (lf 13490135177) (lf 13490135177)) (node (lf 1990835) (lf 122606285029384) (lf 1990835) (lf 1990835)) (node (lf 729159) (lf 1044938477173276686) (lf 729159) (lf 729159)) (lf 17249034429)) (node (node (lf 14027071625) (lf 864774695634042904) (lf 14027071625) (lf 14027071625)) (node (lf 1432213955031851066) (lf 114359947485264) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 9224371956932425629850) (lf 114361827065936) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293455)) (node (node (lf 972865490711134344) (lf 1144008871808172060) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13893165191) (lf 130856044576824) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 140750106214442) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 1597587) (lf 837753097467224088) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 7600923351756606799930) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967695) (lf 1153002877862707212) (lf 131405666967695) (lf 131405666967695)) (lf 7852679219)) (node (node (lf 13624500363) (lf 900822184887869498) (lf 13624500363) (lf 13624500363)) (node (lf 134153036513428) (lf 122604942049292) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023635) (lf 1071960075340202004) (lf 2023635) (lf 2023635)) (lf 1153058959399813308)) (node (node (lf 1220629) (lf 6862963498122637312024) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1004407181514620964) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 1062963872007028816) (lf 1040479) (lf 1040479)) (lf 3359007)) (node (node (lf 1279072873654468628) (lf 954873077803057180) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128106595147973) (lf 17181597884) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 134153036005424) (lf 16040927463) (lf 16040927463)) (lf 3490127))) (node (node (node (lf 13221568645) (lf 1144003925751349272) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 9371954898024021098554) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223437) (lf 846770197829599244) (lf 6510223437) (lf 6510223437)) (lf 974963)) (node (node (lf 11610988677) (lf 954868685058244672) (lf 11610988677) (lf 11610988677)) (node (lf 11585104751532957909018) (lf 1004417075643023374) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729161) (lf 10737877030) (lf 729161) (lf 729161)) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 7527136356769936703512) (lf 1237015) (lf 1237015)) (node (lf 140750441922720) (lf 130856044576806) (lf 140750441922720) (lf 140750441922720)) (node (lf 123709622460577) (lf 103365099257892) (lf 123709622460577) (lf 123709622460577)) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 7527046288075924013086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7181295691) (lf 1062977069569114216) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 140750240579646) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 1188963496369373188) (lf 116559171977244) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040419471) (lf 7600977402648716738632) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 140750105968652) (lf 1745107) (lf 1745107)) (lf 8523833459)) (node (node (lf 1302671) (lf 1144026463994478627) (lf 1302671) (lf 1302671)) (node (lf 9224227824150620029082) (lf 140751649538068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 614427) (lf 107762877497392) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 13745439023113) (lf 774706000279355420) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853765) (lf 130856849883184) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 114361826410534) (lf 1876131) (lf 1876131)) (lf 3277113)) (node (node (lf 352291) (lf 8265006123018195828766) (lf 352291) (lf 352291)) (node (lf 100344237589254090412032012) (lf 7674512142180183867400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 140753461805166) (lf 15906726093) (lf 15906726093)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 7822284272944942678060) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8117504253868195217548) (lf 1044938476770623496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449976881)) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 16308986035) (lf 116007603994632) (lf 16308986035) (lf 16308986035)) (node (lf 679959) (lf 8560226076996030562318) (lf 679959) (lf 679959)) (lf 17248985325)) (node (node (lf 114359947870348) (lf 954846689523630104) (lf 114359947870348) (lf 114359947870348)) (node (lf 1581247) (lf 130856044986478) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 134153036365940) (lf 6510321693) (lf 6510321693)) (lf 3195157)) (node (node (lf 1946378251) (lf 927843783054671900) (lf 1946378251) (lf 1946378251)) (node (lf 40136939708425) (lf 122608298721342) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1153052357899960362) (lf 16443580645) (lf 16443580645)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 864774695634100248) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 7600959380553625829434) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 103364831576076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056519836713138)) (node (node (lf 42333143932939) (lf 954870335869190202) (lf 42333143932939) (lf 42333143932939)) (node (lf 12752142486) (lf 116011094343692) (lf 12752142486) (lf 12752142486)) (node (lf 2023623) (lf 1153049057888632852) (lf 2023623) (lf 2023623)) (lf 14093884496544902529118)) (node (node (lf 46731190542357) (lf 7600833261072361553944) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047669808) (lf 1071972720797663268) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2089183) (lf 1071984265401319528) (lf 2089183) (lf 2089183)) (lf 3490079)) (node (node (lf 1302559) (lf 954875276826345500) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 1071972722542493758) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1044949469739221040) (lf 16040911047) (lf 16040911047)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 107212987154460) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1062926485121531916) (lf 123709085573325) (lf 123709085573325)) (lf 2023667)) (node (node (lf 918828891447050372) (lf 1008911876090257472) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105016045559979) (lf 140752454795278) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368585) (lf 801734202898137130) (lf 14564368585) (lf 14564368585)) (lf 17248821441)) (node (node (lf 2080563219) (lf 9371810764144247308312) (lf 2080563219) (lf 2080563219)) (node (lf 1630403) (lf 116011094589482) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 103365099323428) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326251)) (node (node (lf 10805829785) (lf 9371720695450234617886) (lf 10805829785) (lf 10805829785)) (node (lf 15772262603) (lf 1071986467847127148) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 140750643232836) (lf 16846282987) (lf 16846282987)) (lf 3473761))) (node (node (node (lf 1188989885655097348) (lf 139648916504604) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 15973302414) (lf 7822347338732888768584) (lf 15973302414) (lf 15973302414)) (node (lf 1744981) (lf 1153049057351761932) (lf 1744981) (lf 1744981)) (lf 8255266875)) (node (node (lf 13892706443) (lf 954876383787122766) (lf 13892706443) (lf 13892706443)) (node (lf 12953559227) (lf 14966587430) (lf 12953559227) (lf 12953559227)) (node (lf 1810643) (lf 130852622024752) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 10330428896601853558792) (lf 918821190502694940) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412634141899923931268) (lf 950367285460631602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 140753326932006) (lf 1990891) (lf 1990891)) (lf 3326271)) (node (node (lf 1466531) (lf 7822338308443889827870) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 103364831543304) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1153035866970128452) (lf 15906676909) (lf 15906676909)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 83567380234264) (lf 1335429) (lf 1335429)) (node (lf 1900708) (lf 7822338316140471222316) (lf 1900708) (lf 1900708)) (node (lf 8707854109071898083468) (lf 7674701293364533772296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315726417)) (node (node (lf 5033287691) (lf 878307491996762156) (lf 5033287691) (lf 5033287691)) (node (lf 12013838485) (lf 1004417075240370184) (lf 12013838485) (lf 12013838485)) (node (lf 974871) (lf 87970862727188) (lf 974871) (lf 974871)) (lf 17248919741)) (node (node (lf 3422740499) (lf 6862900447727854010392) (lf 3422740499) (lf 3422740499)) (node (lf 140200686117023) (lf 950352990869733412) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 1044939577892864062) (lf 15101305045) (lf 15101305045)) (lf 3424537)) (node (node (lf 10671579283) (lf 900825483422728220) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 122609506680912) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 114354578456624) (lf 15906676933) (lf 15906676933)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 900809545872900120) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7822338323837052616762) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 738667308461096972) (lf 44535523156041) (lf 44535523156041)) (lf 1675403390463279188)) (node (node (lf 9887652997285959254020) (lf 1144016568389754938) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16510337174) (lf 1071979316256817164) (lf 16510337174) (lf 16510337174)) (node (lf 1777753) (lf 90170691289124) (lf 1777753) (lf 1777753)) (lf 115457101795695841518534718)) (node (node (lf 10182981046450943836164) (lf 7084387477402337886232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926222979120) (lf 14965669926) (lf 175926222979120) (lf 175926222979120)) (node (lf 12986944728738600517712) (lf 140753461575790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227941)) (node (node (lf 10551960982613777399822) (lf 1008919572671741980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560226109437932765320) (lf 1099000917779185732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860233) (lf 140753326932016) (lf 860233) (lf 860233)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 107214866432028) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 8265060184905422045248) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1062926485121597452) (lf 15101206735) (lf 15101206735)) (lf 7986913337)) (node (node (lf 1215988393071165446) (lf 918844288233209928) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 105015911276715) (lf 950352989795991572) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 882798996190953514) (lf 14564270233) (lf 14564270233)) (lf 3195139)) (node (node (lf 10268893319) (lf 9371846792941266337816) (lf 10268893319) (lf 10268893319)) (node (lf 55531042054213) (lf 1071972721200316458) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 1044938478649671716) (lf 876645) (lf 876645)) (lf 3309873)) (node (node (lf 123708011454623) (lf 7600896314765679738910) (lf 123708011454623) (lf 123708011454623)) (node (lf 8634004080183119200394) (lf 140753461166163) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 140751448539216) (lf 15772246187) (lf 15772246187)) (lf 3162467))) (node (node (node (lf 10268778631) (lf 837756396002107422) (lf 10268778631) (lf 10268778631)) (node (lf 167130062790700) (lf 8265069198701746569292) (lf 167130062790700) (lf 167130062790700)) (node (lf 102762089264516544363790356) (lf 738678309348737038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056379)) (node (node (lf 10805698701) (lf 1144030866671910996) (lf 10805698701) (lf 10805698701)) (node (lf 1581245) (lf 14966587440) (lf 1581245) (lf 1581245)) (node (lf 2056415) (lf 12617777208) (lf 2056415) (lf 2056415)) (lf 3326217)) (node (node (lf 10330573028832560971784) (lf 1144001175226662940) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 5302198343) (lf 1071972721737187378) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 103365501976618) (lf 1597603) (lf 1597603)) (lf 3440961)) (node (node (lf 1315106069256880132) (lf 9371873817837565493278) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713566560397) (lf 7674584199774221926408) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8781695128555888640080) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 774702701744513048) (lf 1204363) (lf 1204363)) (node (lf 15570600072) (lf 9371900847131911159852) (lf 15570600072) (lf 15570600072)) (node (lf 100949364644900102929465414) (lf 8781587002582412951560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657385143260479568)) (node (node (lf 13624254603) (lf 864793393975787578) (lf 13624254603) (lf 13624254603)) (node (lf 16443220117) (lf 1099000913752653832) (lf 16443220117) (lf 16443220117)) (node (lf 1777863) (lf 1071944682177413140) (lf 1777863) (lf 1777863)) (lf 15906611389)) (node (node (lf 12013707411) (lf 7600770210677578252312) (lf 12013707411) (lf 12013707411)) (node (lf 12819325087) (lf 116009483042852) (lf 12819325087) (lf 12819325087)) (node (lf 1810645) (lf 1044942876427747396) (lf 1810645) (lf 1810645)) (lf 3391773)) (node (node (lf 12550627467) (lf 1008911876090232860) (lf 12550627467) (lf 12550627467)) (node (lf 99135164195684672269221896) (lf 129757338894444) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 114361826410544) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 954870333587488792) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 8265069188806141919290) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 1153011673955860492) (lf 5436465225) (lf 5436465225)) (lf 2007269)) (node (node (lf 81000834017453136196747268) (lf 918839888039215168) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1531963) (lf 950352989393338382) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 936838893184614436) (lf 5973385241) (lf 5973385241)) (lf 9445881521099734106334)) (node (node (lf 10268876933) (lf 7822257240352062128152) (lf 10268876933) (lf 10268876933)) (node (lf 106115624304800) (lf 14966816806) (lf 106115624304800) (lf 106115624304800)) (node (lf 141302345474257) (lf 765702100364902436) (lf 141302345474257) (lf 141302345474257)) (lf 3211559)) (node (node (lf 88521357615247) (lf 1144037459110920220) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663051) (lf 1062972121565462608) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1044949469739221048) (lf 1925227) (lf 1925227)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 109964249595932) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674252) (lf 9371873836529263165504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 1044938477039058956) (lf 15101206729) (lf 15101206729)) (lf 1693418338862694456)) (node (node (lf 13892706443) (lf 1144024269602144328) (lf 13892706443) (lf 13892706443)) (node (lf 102816351084699) (lf 1044951121959649300) (lf 102816351084699) (lf 102816351084699)) (node (lf 761883) (lf 97867272699952) (lf 761883) (lf 761883)) (lf 3285391)) (node (node (lf 10671546503) (lf 9371873814539030609944) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115943859833552900) (lf 14966816816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 7674728330355460833316) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 15101075617) (lf 7379562407478526738462) (lf 15101075617) (lf 15101075617)) (node (lf 44535388872717) (lf 140753864745076) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 1071986466303623276) (lf 7315693645) (lf 7315693645)) (lf 3342701))) (node (node (node (lf 1122437) (lf 878307491057238046) (lf 1122437) (lf 1122437)) (node (lf 1378164161560985618) (lf 9371954907919625748556) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8117540287063797563540) (lf 846770197963816974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315707)) (node (node (lf 14027071631) (lf 1144037463741677664) (lf 14027071631) (lf 14027071631)) (node (lf 35738356244511) (lf 14161510560) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 129753110380600) (lf 1728667) (lf 1728667)) (lf 3293453)) (node (node (lf 720660063086346376) (lf 918828887084204060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893181639) (lf 14966816824) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 1044938479052324906) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 15369347237) (lf 7084387488397454164012) (lf 15369347237) (lf 15369347237)) (node (lf 130306960662733) (lf 103363220209672) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 1153052362060709992) (lf 8523735119) (lf 8523735119)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 161630826807302) (lf 7379562415175108132908) (lf 161630826807302) (lf 161630826807302)) (node (lf 130305886822541) (lf 936823494652919816) (lf 130305886822541) (lf 130305886822541)) (lf 1144045712696983758)) (node (node (lf 1646729) (lf 954870333990141982) (lf 1646729) (lf 1646729)) (node (lf 12550824083) (lf 116007603847176) (lf 12550824083) (lf 12550824083)) (node (lf 974937) (lf 1062952875682791438) (lf 974937) (lf 974937)) (lf 16846332141)) (node (node (lf 87970460827784) (lf 900803493189877784) (lf 87970460827784) (lf 87970460827784)) (node (lf 12953575611) (lf 127554087092307) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 127555966599272) (lf 1810525) (lf 1810525)) (lf 3326223)) (node (node (lf 972865490711117960) (lf 864793387331960860) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15503777927) (lf 134154579509304) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1153035865225297962) (lf 7852564517) (lf 7852564517)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 837759151089598488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 7822284280641524072506) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 738678309214519308) (lf 113813078204559) (lf 113813078204559)) (lf 8255332403)) (node (node (lf 7453250302387237781643) (lf 900827140340645946) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152365310100) (lf 1004396184787566604) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 140750106034196) (lf 1728663) (lf 1728663)) (lf 1126034063100707004)) (node (node (lf 15944596496403) (lf 7084324427007554584600) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325151) (lf 950373881590972452) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1071971071261786192) (lf 778271) (lf 778271)) (lf 3408159)) (node (node (lf 1279072873654468620) (lf 1008916274136809500) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128107132035269) (lf 17181696188) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 17181409328) (lf 16577798375) (lf 16577798375)) (lf 3539279))) (node (node (node (lf 10000375941) (lf 1143997876692082712) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 7527172407557188288576) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 8707628891700623392780) (lf 6510223433) (lf 6510223433)) (lf 1040503)) (node (node (lf 13758472325) (lf 954870336271843392) (lf 13758472325) (lf 13758472325)) (node (lf 11585104751532957843482) (lf 1044957718626762766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973286937) (lf 12617777190) (lf 5973286937) (lf 5973286937)) (lf 17249067233)) (node (node (lf 1677910035) (lf 7600923333064909127704) (lf 1677910035) (lf 1677910035)) (node (lf 1597507) (lf 17181597734) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 1062939679261065252) (lf 141302345441441) (lf 141302345441441)) (lf 3195179)) (node (node (lf 8191210140627843104910) (lf 7600833264370896437278) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302214667) (lf 1071984262045827155) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 936856487249707076) (lf 16846266603) (lf 16846266603)) (lf 3375457))) (node (node (node (lf 1188989884648439812) (lf 116561319460892) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16040583311) (lf 7822338331533634011208) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 1153029266142167052) (lf 1728707) (lf 1728707)) (lf 8523833451)) (node (node (lf 13892837519) (lf 1144026466477916236) (lf 13892837519) (lf 13892837519)) (node (lf 9224227824150619963546) (lf 140752454844436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007643) (lf 114359947362352) (lf 1007643) (lf 1007643)) (lf 3514795)) (node (node (lf 31337759301653) (lf 837756396002066460) (lf 31337759301653) (lf 31337759301653)) (node (lf 125908377247941) (lf 17181696048) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 127555966140454) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 100344827885064449117683724) (lf 765699906710355976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726061) (lf 140753864458356) (lf 15906726061) (lf 15906726061)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 107212584542232) (lf 1106053) (lf 1106053)) (node (lf 1324114368157466630) (lf 8265006130714777223212) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707800064226900869260) (lf 1062952875280138248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449944145)) (node (node (lf 2885787659) (lf 864785690750451747) (lf 2885787659) (lf 2885787659)) (node (lf 12685041829) (lf 116011094310920) (lf 12685041829) (lf 12685041829)) (node (lf 778263) (lf 1153049057485979662) (lf 778263) (lf 778263)) (lf 17248985309)) (node (node (lf 114359947870344) (lf 1008889885857382424) (lf 114359947870344) (lf 114359947870344)) (node (lf 12953575583) (lf 130856850292846) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 17181409440) (lf 6241820749) (lf 6241820749)) (lf 3293461)) (node (node (lf 3959660571) (lf 954865381221548060) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453641) (lf 116011631607876) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 103366038798384) (lf 15638241477) (lf 15638241477)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 864780748853870616) (lf 2483101701) (lf 2483101701)) (node (lf 12550758539) (lf 7822320309438543102010) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 1062937482385784844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157)) (node (node (lf 24740957888517) (lf 1008908582051905594) (lf 24740957888517) (lf 24740957888517)) (node (lf 16510337202) (lf 122608164110348) (lf 16510337202) (lf 16510337202)) (node (lf 1630359) (lf 1153052356423565332) (lf 1630359) (lf 1630359)) (lf 14093884496544902398014)) (node (node (lf 46731190509573) (lf 7822194189957278826520) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028280) (lf 140751649669156) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 1099005863165591656) (lf 1826975) (lf 1826975)) (lf 3522847)) (node (node (lf 34636696838159) (lf 1008918473160097820) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107132035209) (lf 140752455188542) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108016365787996358) (lf 1071971067906097200) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 94568939094044) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 9371846814931498893376) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 1071933684510490636) (lf 14027448525) (lf 14027448525)) (lf 17114783975)) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 103916399648939) (lf 122606285127700) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368537) (lf 93469226237994) (lf 14564368537) (lf 14564368537)) (lf 141304291655872)) (node (node (lf 2080563207) (lf 7527172385566955733016) (lf 2080563207) (lf 2080563207)) (node (lf 1663171) (lf 122608164356138) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 1062939679261130788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178801)) (node (node (lf 123705863954585) (lf 7084387480700872769566) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758980235) (lf 1099008065611399276) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1044949475376562256) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 10268778631) (lf 139651063988252) (lf 10268778631) (lf 10268778631)) (node (lf 130854635782286) (lf 8265069196502723313736) (lf 130854635782286) (lf 130854635782286)) (node (lf 51132995510293) (lf 1153051256375050252) (lf 51132995510293) (lf 51132995510293)) (lf 2089211)) (node (node (lf 113810124955783) (lf 1008919579315667022) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107373) (lf 116009886548010) (lf 12685107373) (lf 12685107373)) (node (lf 1810635) (lf 134151156957232) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 10330573011789929414664) (lf 927828389891653660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 950373882530496562) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 103365501911082) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 1315075282931302404) (lf 8265060166213724373022) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130306155323595) (lf 936836692550746120) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 9003056050843736145988) (lf 130307497500845) (lf 130307497500845)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 107212584484888) (lf 1597573) (lf 1597573)) (node (lf 15570600072) (lf 9371864818334892130348) (lf 15570600072) (lf 15570600072)) (node (lf 1695823) (lf 7674728314962298044424) (lf 1695823) (lf 1695823)) (lf 7315726385)) (node (node (lf 9597722763) (lf 1008913530458210348) (lf 9597722763) (lf 9597722763)) (node (lf 16443138213) (lf 1062965519663857672) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038938879508502) (lf 103364831641620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17248788669)) (node (node (lf 82814444134824463330082835) (lf 7084261376612771282968) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564859) (lf 1004396186398179364) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 1062953976402378814) (lf 15101305037) (lf 15101305037)) (lf 3473689)) (node (node (lf 10671579275) (lf 918839882200645660) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 127557510332520) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 127550328602672) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8265060181606887161914) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 846766899294666764) (lf 53331750412365) (lf 53331750412365)) (lf 16443662549)) (node (node (lf 9887797112474035109892) (lf 1144021520219095098) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135252682358934) (lf 140752454778892) (lf 135252682358934) (lf 135252682358934)) (node (lf 6510288981) (lf 90170691354660) (lf 6510288981) (lf 6510288981)) (lf 141304358985975)) (node (node (lf 10268876947) (lf 7379535382582227583000) (lf 10268876947) (lf 10268876947)) (node (lf 141300197744829) (lf 116010422517798) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457348696) (lf 140753864228980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861)) (node (node (lf 10551960982613777367054) (lf 1144027563506122780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262138234951729288) (lf 140751649931332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 1062952878098710578) (lf 15638257865) (lf 15638257865)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 105564055535644) (lf 4764803079) (lf 4764803079)) (node (lf 846771849111306380) (lf 9371864829330008408128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556937) (lf 140746884055052) (lf 123709085556937) (lf 123709085556937)) (lf 7852597305)) (node (node (lf 1216014781350232070) (lf 927851487487967304) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 105015911276699) (lf 950357387842568212) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627771322520) (lf 1044928582776586282) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3219847)) (node (node (lf 1253527) (lf 7600977376260437671960) (lf 1253527) (lf 1253527)) (node (lf 46734143692805) (lf 1098994318964588586) (lf 46734143692805) (lf 46734143692805)) (node (lf 876647) (lf 1062952877159186468) (lf 876647) (lf 876647)) (lf 3162419)) (node (node (lf 12953329817) (lf 7822257243650597011486) (lf 12953329817) (lf 12953329817)) (node (lf 1679437) (lf 140753461993582) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1062977068025610344) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235))) (node (node (node (lf 110511187370119) (lf 837759151492251678) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 9371873843126332932172) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 103364831592462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816755)) (node (node (lf 14026924173) (lf 1144037459110920227) (lf 14026924173) (lf 14026924173)) (node (lf 12953559213) (lf 116010423418930) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 104464342564920) (lf 1826971) (lf 1826971)) (lf 3178765)) (node (node (lf 84122774184073) (lf 837764092583575580) (lf 84122774184073) (lf 84122774184073)) (node (lf 6912811079) (lf 1098994319501459506) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 1062942977796014122) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729)) (node (node (lf 10773348923200854310916) (lf 8265096195010743402526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130305886871693) (lf 936823494652772360) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735147) (lf 1153049061915164752) (lf 8523735147) (lf 8523735147)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9371954890327439704108) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9002947931467330224136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657385143260282928)) (node (node (lf 10403045515) (lf 878307492936286266) (lf 10403045515) (lf 10403045515)) (node (lf 16443023509) (lf 1004380791624548364) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 846770198366470164) (lf 2023641) (lf 2023641)) (lf 1153058959936815324)) (node (node (lf 10403111059) (lf 7822131139562495524888) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 116011094540324) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 1062957274937262148) (lf 1810637) (lf 1810637)) (lf 3440925)) (node (node (lf 837756402512576650) (lf 1144019866924613660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527523827993837576) (lf 130856045215854) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 127555966140464) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 1008895936929988632) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 9371873833230728282170) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223439) (lf 103363488563212) (lf 6510223439) (lf 6510223439)) (lf 2007253)) (node (node (lf 9887797121271134789636) (lf 918841539252813888) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34638576115755) (lf 122605076348942) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288969) (lf 1062939682751217700) (lf 6510288969) (lf 6510288969)) (lf 9445881521099733975230)) (node (node (lf 14295441557) (lf 8264979098121896673304) (lf 14295441557) (lf 14295441557)) (node (lf 140750441922748) (lf 122609505796134) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709890896033) (lf 846770199440212004) (lf 123709890896033) (lf 123709890896033)) (lf 3227943)) (node (node (lf 105014166282395) (lf 6862963501421172195358) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302231115) (lf 1071972723750453328) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 1062963868517138488) (lf 7315742763) (lf 7315742763)) (lf 3391835))) (node (node (node (lf 891795199122014343) (lf 112161125400604) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1062952877763625100) (lf 8265096213702441074752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1008921229322191048) (lf 1062952875548573708) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1693418338057388088)) (node (node (lf 10671480967) (lf 954875282128011340) (lf 10671480967) (lf 10671480967)) (node (lf 138001260109995) (lf 1044957719029415956) (lf 138001260109995) (lf 138001260109995)) (node (lf 680011) (lf 10737877040) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 1302679) (lf 8265096191712208519192) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 122608297689136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 8560226089090658467876) (lf 1925349) (lf 1925349)) (lf 3309875)) (node (node (lf 1008911880453079192) (lf 7527136360068471586846) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 59928820162573) (lf 846753704886501384) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 1099008064067895404) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 10268778629) (lf 900827138461597726) (lf 10268778629) (lf 10268778629)) (node (lf 11289920815357025861650) (lf 9371954912317672259668) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406036) (lf 103363622862862) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846250171)) (node (node (lf 10805682313) (lf 711652306021744664) (lf 10805682313) (lf 10805682313)) (node (lf 69823350956091) (lf 104464342736958) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 17181179960) (lf 2056395) (lf 2056395)) (lf 3326221)) (node (node (lf 7969714099905612644488) (lf 927836086473162780) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503794375) (lf 116012436029496) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1062952877561839658) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 1351813) (lf 7379535393577343860780) (lf 1351813) (lf 1351813)) (node (lf 121510062301325) (lf 936823494652854280) (lf 121510062301325) (lf 121510062301325)) (lf 17114718443) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 161635054706722) (lf 7527136367765052981292) (lf 161635054706722) (lf 161635054706722)) (node (lf 130306960629901) (lf 882808890184990728) (lf 130306960629901) (lf 130306960629901)) (lf 7449976937)) (node (node (lf 13490135177) (lf 1008895937332641822) (lf 13490135177) (lf 13490135177)) (node (lf 16308986035) (lf 950352988990685192) (lf 16308986035) (lf 16308986035)) (node (lf 729111) (lf 1098981672701820942) (lf 729111) (lf 729111)) (lf 16846332093)) (node (node (lf 936836692953890952) (lf 918817891967795224) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12953575611) (lf 127558315409512) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 129754989854828) (lf 6510321749) (lf 6510321749)) (lf 3391763)) (node (node (lf 1269787) (lf 900822184887795740) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 17181597752) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1153049059365027882) (lf 6778560549) (lf 6778560549)) (lf 3375433))) (node (node (node (lf 1089541) (lf 837753098071392280) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 8265006138411358617658) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 765699906978791436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577896691)) (node (node (lf 1155085) (lf 927848738104918074) (lf 1155085) (lf 1155085)) (node (lf 1098981675118133396) (lf 122604942131212) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 2023647) (lf 8560226080294565445652) (lf 2023647) (lf 2023647)) (lf 1153055660864929980)) (node (node (lf 46731190509587) (lf 7379472332187444281368) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 1044951123033391140) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 140751448309840) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 1144024264971190300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455598217) (lf 1062965523287736382) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 936853181466918960) (lf 15638257863) (lf 15638257863)) (lf 3342673))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 7600959383852160712768) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502292552) (lf 1153014972490792972) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 974951)) (node (node (lf 13758734477) (lf 1008911876090232867) (lf 13758734477) (lf 13758734477)) (node (lf 11585104749883086422042) (lf 1062972117136277518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729113) (lf 17181179942) (lf 729113) (lf 729113)) (lf 17249067201)) (node (node (lf 2080579607) (lf 7822284261949826400280) (lf 2080579607) (lf 2080579607)) (node (lf 565315) (lf 17181696038) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 1071946878650023972) (lf 141302345375905) (lf 141302345375905)) (lf 3244331)) (node (node (lf 8191210140627843072142) (lf 7822194193255813709854) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99740291179273090748661770) (lf 1071984268823871592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1044942878306795588) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 9740205143286557491204) (lf 123156241842204) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12752076942) (lf 8265060189303468556360) (lf 12752076942) (lf 12752076942)) (node (lf 1990867) (lf 8560226075896518934540) (lf 1990867) (lf 1990867)) (lf 8523833403)) (node (node (lf 1695887) (lf 1144026463994478659) (lf 1695887) (lf 1695887)) (node (lf 9224218816401005428890) (lf 116009483894820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 127554087092272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 31337759301641) (lf 864777994168942620) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670172896167502018) (lf 116010422566962) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 129754989428774) (lf 1892547) (lf 1892547)) (lf 3391803)) (node (node (lf 1351843) (lf 7822320294045380313118) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 87970057420808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 8560226103384309628990) (lf 130307900154029) (lf 130307900154029)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 83565232750616) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 9371810775139363586092) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898132620) (lf 1071960074534895624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449944113)) (node (node (lf 5033271307) (lf 864785697394393132) (lf 5033271307) (lf 5033271307)) (node (lf 12685041813) (lf 122608164077576) (lf 12685041813) (lf 12685041813)) (node (lf 974919) (lf 1153051256509267982) (lf 974919) (lf 974919)) (lf 17248985277)) (node (node (lf 114359947853960) (lf 1143997876691763224) (lf 114359947853960) (lf 114359947853960)) (node (lf 17114341567) (lf 17181179987) (lf 17114341567) (lf 17114341567)) (node (lf 6241820701) (lf 882809991307231294) (lf 6241820701) (lf 6241820701)) (lf 3375385)) (node (node (lf 2080595987) (lf 1008908577555300380) (lf 2080595987) (lf 2080595987)) (node (lf 57729259986953) (lf 122608701374532) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 936846584397054000) (lf 15638241445) (lf 15638241445)) (lf 3539273))) (node (node (node (lf 4630585349) (lf 864774695835664408) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 8265042167208377647162) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 6272631652368769122316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679253)) (node (node (lf 42333143932933) (lf 1008913531397734458) (lf 42333143932933) (lf 42333143932933)) (node (lf 135252682358934) (lf 1004407179904008204) (lf 135252682358934) (lf 135252682358934)) (node (lf 2023575) (lf 90170691207204) (lf 2023575) (lf 2023575)) (lf 14093884496544365527102)) (node (node (lf 10182728842672787832836) (lf 8264916047727113371672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926223028272) (lf 140752454975524) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 140753058922600) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 10551960965571011592206) (lf 1144026463994478620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443769540) (lf 1044951125180874820) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 140751447654448) (lf 1908841) (lf 1908841)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 107213926793244) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884139) (lf 7600977398250670227520) (lf 130304812884139) (lf 130304812884139)) (node (lf 123709085573321) (lf 140746883989516) (lf 123709085573321) (lf 123709085573321)) (lf 2089207)) (node (node (lf 43432789794827) (lf 1144019869408149568) (lf 43432789794827) (lf 43432789794827)) (node (lf 103916399583387) (lf 950349691261059092) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272265) (lf 103365502828586) (lf 15101272265) (lf 15101272265)) (lf 3162371)) (node (node (lf 10268893331) (lf 7600959361861928157208) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 1004417077522071594) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 882808892064038948) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211569)) (node (node (lf 12953329823) (lf 7379535385880762466334) (lf 12953329823) (lf 12953329823)) (node (lf 15772278987) (lf 1099008066416705644) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1062963873886077008) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 1122439) (lf 774706000279396382) (lf 1122439) (lf 1122439)) (node (lf 15973466254) (lf 8265096218100487585864) (lf 15973466254) (lf 15973466254)) (node (lf 64327135043605) (lf 1153052355886694412) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 13892837519) (lf 1144027568137027662) (lf 13892837519) (lf 13892837519)) (node (lf 1548475) (lf 122606956314666) (lf 1548475) (lf 1548475)) (node (lf 2056413) (lf 17181179952) (lf 2056413) (lf 2056413)) (lf 3260681)) (node (node (lf 10330573028832560988180) (lf 954849988058529820) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670172895966150788) (lf 1044951123972915250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1062942977795948586) (lf 1925283) (lf 1925283)) (lf 3375425)) (node (node (lf 1315106069726666786) (lf 9371864810638310735902) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 114912724082829) (lf 1062937482117349384) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1153049061109858372) (lf 15906480301) (lf 15906480301)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 15570600072) (lf 7822347323339725979692) (lf 15570600072) (lf 15570600072)) (node (lf 44535523139599) (lf 8560226073697495678984) (lf 44535523139599) (lf 44535523139599)) (lf 7315529777)) (node (node (lf 10403029131) (lf 1144008871808360492) (lf 10403029131) (lf 10403029131)) (node (lf 12684927125) (lf 1062972116733624328) (lf 12684927125) (lf 12684927125)) (node (lf 1777875) (lf 936836693356052500) (lf 1777875) (lf 1777875)) (lf 16443613405)) (node (node (lf 10134659219) (lf 7379409281792660979736) (lf 10134659219) (lf 10134659219)) (node (lf 12819325087) (lf 122606552743972) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 1098982773421408318) (lf 1843421) (lf 1843421)) (lf 3522841)) (node (node (lf 12550660251) (lf 927847081589604380) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874249) (lf 127558315638888) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 129749620293680) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 918841536568459288) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 9371864826031473524794) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465229) (lf 7674584201973245181964) (lf 5436465229) (lf 5436465229)) (lf 2007283)) (node (node (lf 9887797121270128132100) (lf 900825489529700416) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543129) (lf 122606285078542) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 103365100175396) (lf 5973385289) (lf 5973385289)) (lf 141304358953199)) (node (node (lf 117108257235091) (lf 7527109335172172431384) (lf 117108257235091) (lf 117108257235091)) (node (lf 141300197744801) (lf 14160429094) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348688) (lf 936838887815561252) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326245)) (node (node (lf 86441664369572064459407374) (lf 1008922871206674460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769480) (lf 1044951125986181200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 129754989428792) (lf 15638241481) (lf 15638241481)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 107215269134364) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 7822347334334842257472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432137) (lf 882808890453426188) (lf 14027432137) (lf 14027432137)) (lf 1693418338862825560)) (node (node (lf 10671480971) (lf 954873085252239432) (lf 10671480971) (lf 10671480971)) (node (lf 105015911211163) (lf 116011094409236) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 1062942981286101034) (lf 761931) (lf 761931)) (lf 3227907)) (node (node (lf 10671546515) (lf 7822338305145354944536) (lf 10671546515) (lf 10671546515)) (node (lf 55531042086981) (lf 14965735472) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 1098981674178215972) (lf 942183) (lf 942183)) (lf 3195187)) (node (node (lf 15100813465) (lf 8264979101420431556638) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 140753462091886) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1071984267280367720) (lf 1941613) (lf 1941613)) (lf 3309923))) (node (node (node (lf 13490004103) (lf 878304192522305566) (lf 13490004103) (lf 13490004103)) (node (lf 1378133375235407890) (lf 8265096220299510841420) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 134704470204565) (lf 7674584203072756809742) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 10805698697) (lf 1144037461594194016) (lf 10805698697) (lf 10805698697)) (node (lf 1548461) (lf 14966587448) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 114359947362360) (lf 1728715) (lf 1728715)) (lf 3195149)) (node (node (lf 88520954912905) (lf 864785690750451740) (lf 88520954912905) (lf 88520954912905)) (node (lf 4899528711) (lf 140751649783858) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 882808892466692138) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 1417381) (lf 9371900839435329765406) (lf 1417381) (lf 1417381)) (node (lf 130306155323589) (lf 846770197561163784) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 1153052360450097232) (lf 7449960527) (lf 7449960527)) (lf 3506553)))) (node (node (node (node (lf 1597579) (lf 774702703288090648) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 7379562422871689527354) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929465358) (lf 846754804666581004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657385142991847472)) (node (node (lf 11476787339) (lf 900822184887795747) (lf 11476787339) (lf 11476787339)) (node (lf 103366039732372) (lf 122606285062156) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777815) (lf 103364025516052) (lf 1777815) (lf 1777815)) (lf 1153058959936815292)) (node (node (lf 12013756563) (lf 8264852997332330070040) (lf 12013756563) (lf 12013756563)) (node (lf 1564831) (lf 122608164306980) (lf 1564831) (lf 1564831)) (node (lf 794719) (lf 140750643003460) (lf 794719) (lf 794719)) (lf 3473693)) (node (node (lf 1279038238836817932) (lf 918844280247222300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877768) (lf 130856850522222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 129754989428784) (lf 7047274535) (lf 7047274535)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 1008913529116033048) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 8265096210403906191418) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 765688905688498188) (lf 53331750395977) (lf 53331750395977)) (lf 16443547861)) (node (node (lf 11610988683) (lf 927847087293972544) (lf 11610988683) (lf 11610988683)) (node (lf 11584834533905444192282) (lf 950357387439915022) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794713) (lf 93469226123302) (lf 794713) (lf 794713)) (lf 9445881521099197104318)) (node (node (lf 14295408773) (lf 9371783742546483036184) (lf 14295408773) (lf 14295408773)) (node (lf 1153027620231151776) (lf 127558314950694) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345474209) (lf 8707628904894762926116) (lf 141302345474209) (lf 141302345474209)) (lf 3260711)) (node (node (lf 105014166282383) (lf 7084324430306089467934) (lf 105014166282383) (lf 105014166282383)) (node (lf 7181279307) (lf 1098994321514725456) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 1062977062656868408) (lf 7449960491) (lf 7449960491)) (lf 3490139))) (node (node (node (lf 1122313) (lf 112163272884252) (lf 1122313) (lf 1122313)) (node (lf 12819193999) (lf 9371900858127027437632) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 1071960074803331084) (lf 696403) (lf 696403)) (lf 1693417238545760312)) (node (node (lf 1171591) (lf 954875284275494988) (lf 1171591) (lf 1171591)) (node (lf 7010609527555859234970) (lf 1062965520469164052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007699) (lf 12617777200) (lf 1007699) (lf 1007699)) (lf 3318163)) (node (node (lf 1237127) (lf 9371900836136794882072) (lf 1237127) (lf 1237127)) (node (lf 112713432342661) (lf 129756532932656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1153035864822644772) (lf 1990885) (lf 1990885)) (lf 3178809)) (node (node (lf 303139) (lf 7600923336363444011038) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 7674476113383164837896) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 140753327587436) (lf 7315497005) (lf 7315497005)) (lf 3375473))) (node (node (node (lf 13490004101) (lf 918841536971112478) (lf 13490004101) (lf 13490004101)) (node (lf 1532083) (lf 950340894362599432) (lf 1532083) (lf 1532083)) (node (lf 9002984002601856041108) (lf 103363622928398) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249034485)) (node (node (lf 14026907785) (lf 774702701744455704) (lf 14026907785) (lf 14026907785)) (node (lf 69823350956063) (lf 116011228725310) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 104466222415934) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 972865490711134356) (lf 954857684640038940) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13490512007) (lf 129756532932664) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1071960076816597034) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 1876133) (lf 7822257251347178405932) (lf 1876133) (lf 1876133)) (node (lf 130306155323533) (lf 1071931485487235080) (lf 130306155323533) (lf 130306155323533)) (lf 17114718439) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p30882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da165c7170e5d0af62c485f0840f0b2c609818518060af45fc81e905762ff40998bf303be2fd42e68be104c6306c2d082070e721fe439786f717be3a6c60c824305991bde0998bf304820b322e6cbfd02662fcc5fa818518060b2c60982bd17f20aec0ef80cd00ae09bc10285cf0e721fe439782cd03d204cc5f982411cbe02645ef42cb97ea17341658bf902662fcc16682090e5e2f843fc8265182d17361658bf902662fcc11a8bfc859704cc5f981e904c22ff460d85a10e1a1ce43fc872f059a09041218bdf181230641658e9a859b04cc5f981df03da07bc013803b006e00cc2c08585182a2f8c5ef8c19183a10142e6418597ea0b3474a872f0ff21d0c39c813317e6077c0c28207040a2fe42aa86f6859b2ff41668c089d37172404c825104613a6639887fb0e9e09ca74ace9518113a5e05085029d2b04cc5f981df05220a3c60e8be30b0a00dc0f947458b7e3a4a104c05703be1d1410485510aaa07bc7478e928e8b077c39c873b0ff21fec397874503de154c749c09104413a46289847c9d1f39a439747838f861e0a746ce830e5d3a2e0658e8787ea101c2814e6b86fa0eda2f0c5bd0bc139961bf8024859b07ac0998bf30466090411a824317be2fe460c80990599305e60d85a10b7e305a731c08b0165397e0998bf3046608d41188bf89cb316046fe4757899612c236ac04d0b990fce0cd8199004904ce1f98bf517f2078c0998e6b1806081c39d86d50eae30241f98bf903c60a5c5f1811104f6188c14c8c1c982f078c39c874304121bde00382208da31fec37b41338aae0fcc5fa8bf903c63024146829718062f8c0998111000e1b4236cc51d0d4104ce1f98bf517f2078c09985550aae08843a287470daa1b6439d87591cbe0812368c27b1cc60812367c6cf00150fce5fe8c050da20ca46048c13052e0a641468be3183a300c088862303ca2fd413d87570daa1cec1f982068da3305c3688739030a2fd2701c1e10b42081a60bc74d026609cc5fe47db83320b8a369c7390ff21a263a6827288071b4c005413397fa079c11981330aba163c2ca8599182e306460e824504722f7c5fc809904620aec72c8c0303ca188c5fa859f1cc904ce0998c0887e71684743418583c2081c10285a100ae306c1318be0826708cc5fe829717c604cc013803100722f7c60a83f3183208e40c28bf887e71014344418583ce2a445498099019610140c2413384660a5c5f18bfd02663064122823917be2fe4023809901960a346018299183a0f5404c81e715222a4c3ed86df182a061620183f3030a173c701413384660a5c5f1813317be0a641468c1d18061a241ea8405182a1a6e3ed86de8d13011c5488a9301961a6c3448dfe86df0d24202836e8dbf0d1c2c1846f06b504ce14b8be31d0218b41198bfd046e2fe40f385c905c22a44549812302660a3460186df182a3a2c3448e6c9d170d241b78e730a363a26265847c9cdb10041f885028dbf044431183470b0611bc3ed835b01621b7a099cbfd046e2fe411981e7001e013c7368231182a300c15d83470b0611bc0f28623022209f43aa86d10e121df409980b106b51c5e3fc87548dcf1b9c38b4e8784c2306a3f4c4fd081d1b7e31981330d4f1b7c3f4469f8d3e13bc3534e8586920dba3edc1110c4607943be86d10eaa09ea371c6e30fb53a0e3fc87388e7b1b6439e47d98ab21b8c3ec4e818d32307272cc2391cb22fe273fc5c50b8e140a73ec7390ff21d3273dc575004a194473cc15f056539b60238bdf001e2ff40f3824518123064166c2cd1cd939de39d875b8ff61d1236dc6db0eb539d673486f49ce70d24027859b06d539c635c86cc9cdf0d24027859b06d939b62e482308e1b078410346df8dbe1c32735c28d181139a63fc87429ccf17242f84e65840e09e4731c73b1cc31fec3ab4e5f801209ea209c49f0565103620984ed08191bee3e186fa9cbb1be43c0c7eb0f0108360f0820c8e671fac39941f58b0200dc0fa4e5b8ba6028c1184e59859a302272bc5130992152a72ac1e300ae0822729c8010e4539462d18e0e9c9f168c2dc4e4d8b1a16e2725c5930d39082e029820a9c9308641088e478b1e16e2722c7f10fe61dca3c6c7e50f19390e29384cf08b6152a720c5b3122d388e00c800d0b2e0db26dfc52708960f242144d978a52388a1d4c04502f2132c0a043a387520e8c2584d959b2a186430b8dbe9b2b36543098d969c7f172c302467b8cfa19ec2ba4e3d9c2207241dcc1950049082e2cf820a87670ee424d83b28b9b0d2423b859706dd172e2e685cb0a0538ee26981809c73134c0c14e378f8e38d63fe87aa9c6706540524e318a1e11cc0d08e2f8f5a1fcc38e4e2d8a1606842998e2b8e361ff43e347a3877a0f8a10bc1e7042d1b9637287a29c5304f40c0448d892612343564e278a520dec1e4844908513896112826c9c470dec2164e2186f6149c22784289c3f19e435f4e1d8a4e115428a85489c3719cc3524e198e4620043874e178a4a064433381b31c2b1ab4709c72b0f9e20220c2c2e104620b44281417b830a127c0bd42e1859e028411842df85c2140416f4e1182ae064c0e44e0f8b1616e2706c5e30bd215d2705c5e50bd615d2704c1970385381e30686091ba9381628f84b50a0e14d2701cc1b1832182c5fe4e01898214c26ffc0970136140a6fec1df03e1) (ReplayFast.packedGroup 6 0x3d8a7b2c4630c723d9260bc64d182d3e8e3228fa2826f05fc0c1813700d93ade2968eb68e470d3c1d842ad8e46200415644558a4e145422a854a9f93055471d47998f9e1e623c4c7890f293f1e4df81231f8b06240d147ab8f560e62753c51f1d4d3f0e06b80dd004914d628f85349e873b540b5413d827a3d0a7e0c525028e06c27dfc50f02563b627dec4391f113eee222861e9f732fcc1954fb78ce219bc2ba4fb5889a10227d9c4f10a021a923c5c7f30f151dee77e816a8e431dec3904fb18a1e04ac0b58ed31db13d7629684f11eb93cf629186671e793ebe32e87ed0fff200429187ff0d593c662938f188eb31fac3ac4fad8a16199c0c683011caf395c7d5c487090a38527d4c64f0a5617cc19086c29dc7186c20d85d71dc53afe336852b0c9e3afa7d3c4bf0cce0c0472b4fa582a2072c23c4eed8a5a0dec2288eec88f314b419184789f47283c7d0c66d040d3c5e2668f16840f14b419182069f3f029c1f34f9d8f361e1a7cdc3831f330314012447388be11ca7cbc52d0a2e13440e6854c9ec714b417c847981c6071a1b0c4791dce0d842f8471382e23d8c3894f958a1e04ac7404f3b8a4a3cea7c9c4930cb93e465fe87709f1f0d446f74f8d8c8a283a7c5c50f1eb53e261b9839e8fc31fc43f987e09f0f075c7214f8586a20e627c1c04b02813e0628e851b140e0d445054f7f8886111421e8a07140a389c504447d88c611f27bec75d0dbb002c3e186dc97c70c645f14f7b8a160624782c5251e093de613f831505553c5e31e8f169eef16242ba4f75828e05ba794c4630a363ca223ec51b0346048c23e42d18a560b427b9c45f024611d238dc7c70ffa1c6c0d24f7182aa38e27b7c15509613db605381a09ed70bbc6864f638fe63d8a710c0e71c411e6e400879a8b97172c75dc5a30c0905ce33982ef1d7505ae0b9848702d53da627284d903453b9e2318ee69523118c54847e38fca1f8a7b3c51d0d392f8e13f8be29ecb0d8423c4f638ee60cca744c4630a3618f47444f61862e05740cb8f5f8a5a3d7607181c89e4312ec7904f1788c6146c78b47cd8f9a1f3c3bb83329eb704ac0d14bf98a4a2fe27acc4631e2d2fd617d8147065a2fd47504f578cce3d561808e158a4638527a9cf2f0cb53a962918ea49ea304fc09c80249e9f14b40ae819703913d362d9839e9e9712b425582ae9e93146c3524f478792140a156c71903490aae15584af05593d1678686569c2b38540d84f258c9e3c927a1c155099a05fa792c52b0d8e3c927a0c4630c7a11f279fc0df02190b4618c82d09e7b191417e8ea49e7706c45fa83309e73051c0c482b71daf131c287812b1dad3cde5f9832e9e6b048c0d14f338ffa1c6c0d14f31810638e2797ce350fdd01b603c806d00491d9e3fe87669e5b17f479547b390021ecc24a4f2b8c9219342ba4f29899a11f23bcc77b0ef13c9e40387a18fca1e82792c66d0d793c8e31e851b0d413c86095816e9e3f12fc28585349e3b1b2c78c4f1b8d8a3c6628b854c9e2f04f423e4f1589863c4e2d9865c8a6312f422285309e2303947134f0f9bfe0092786c48f073d3c2e248816c9e130d4468c4f0781ce389a753c50b1d4d3b0e3b7877710021f3c39187cd1d8606c2748c4631d213c1675381470fa206c4396c77b0e593c0e28a84590a953c0628086a09dff142c2608ea702de3bf63e48efb8fe61c4a77cc431073d3bde28b86730d413bd63b7877710021f3c39187cd0362136c29a4bf997f206c25f9cbf30ffd3826296831b1c113bce29583130386140435e4eb99d721c8a778c6770cea15d2777c4670cea18aa776c0e508513bae231851908f93ba6231847c9dcf0d7423c4ee5889a0f242054ee387761042770c1a51dbf029c0824edd88c611e276dc7cf0f990af62e182bc9db306340d14ed782de3b560d18ed397fa1c425efc189028e2f7c0d84ed19c3205ba767c1471d413b3629583250d793b2e39188011d931dbc1974ec78be6187a762c3211b853b0e24385349d8317f42ff85749d7f0c8435e4c198256117c60c4ebd84fe0b7a75dc27f05c5395e2918e569d7320043e24e578a6a1f1440087230ffe395a75bc19501ae0702740c4bb08be3a0275ac32d0f9a1f3c3bb4eb3860e0cfa758c7c51d5f20043ff4ead84fe0aba754c3170a5a3aa2755c7c51c093aa60ae8e089d4f130429a4ea58d5a1ffc4008ea38ede0cb2750c52505f606440d84e9f87421eae3d587898ffa1e223d6c7f30f593a7622f84b508ea3a5671b8e049d0311d40b78e5f8f561ff43884e578362124c3564c1b8f561ff43924c1988ea1eb43f9871d0345305e2d186ba982b05540bf472b8f9e1caa609ce2b03452ff63fe871a8fef1f343e787f697f30cb45fac72317e720043b74be382aa2f8632782ae97bf068c39188010e312a4e2938e5683e300ec0f84a918a320d7423d476b856e131c0b8475587a238823a1c0650e731ce43fc86e885a319e4103c64f0d7900260c28c0302662fcc0ef8a9115262ff41038009046608d4121824117f230645ef8c0903d2172474d809905c20b4474386f717c600dc088874303e61cbc3fc875504fa188c740474397fa04cc5f980090486306460485851d011bde02280ca801300245fa45cd845215d2181c3030f0a1db43b5400982662fcc0c28c03040e077c166872f0ff21ce43aa82050012)) (q (ReplayFast.packedGroup 6 0x27ea099c18502660a82165c4750c5e19541cf8a05010a300c16682cb03c90a964928a0d180a25dc78e87c90f1607741b184c7111e224c091812b1416146c31e8ee90902126c265834f140a0e6c1d083731dea19545048e73183a039421482a500de01ec1e882810049301649289771e3a1f2477d878b0a160d8c2638e0102d61244091812b141618f428d8481180a0d3c042839b14090d8e4bb8925098e0d8c0e889bf0a4a06240a38707141613243fe86c5141e19145e08fc11c2a1c9c39584df0dc220241b886b10be617ec50480e708591c8e7298bc103611c1e49281470312149402f84c708be143c095847d1e421c8c5028bc11f821c943968e3508e611d41c586530e0d2f0617c8bc1141e1b147f5472388be24940a385250a2e131c26785490d8a283c3228bc11f821c943938e350dc211cc1b8872297830be41808ff888fb062474942d18d8a0b421d4c52d032e19cc18b8503019a03941dd841d14110d8e1d48a0b124a25dc5068f1d0f8e2ff43e2851f03ba017c263888f11263f440b481670c7a0d8c50285b308fa04fc73c86cd1f462f046fa87b307163bd46f58ca78b1a0daa23ec51b19523ba42408ca70d9a12742c685b90cda0c8c2d186c286c718f40ae8a0d0a36118c296850b0a3e223c44984cb1e363b7477483631cf21b347d18bc11bf21ecc32a83711bea12c42da864b1f6e15d423e869d0b8e061c2814e7982ba0c8c3278e790fae035c7a84fd19e3a1f2477d87b50f8e1e543e2879b0a16131c7d3816f0922124c32d865d0c5a16bc2d98ffb140a0d3c2658ee71fa2281c50483bd07c23ffe303841a9f4f146c26381231fbe281431e84cb1dd10ea64bb8925141a3c743e38e350a1604ac26384750c6211cc017834f08be1f2c3f187c90f8a147c0ee805f111e224c7fd8f9302ce194c3d9815d06e201541c58a0500ca0ecc1d886eb0b6e16d424e87310efe3edc0f683591ffe0ea43668fa71abd0ea624e815d06461b0c15785f305020a4c30d83a907be30da7ffc15d19523ff6366832305653e4e77d87b5098e3e4c7904ffb8b5e16cc1d98a049ff33d944fd4ff78be609ba7fac09901953f967f286569d271c3c3888e5317fa3a4a7f9c5b307413fc62d782189fbf1ed47ef8fe3069e18b42404fef8ea609ca7f6c5cf04613fae3278fe98cda1af27f3c7f704f53f9624783989fc716cc32f4fe19ca61f1413d4fdf8f161ed42d98399091e19727eec4c704f53f6e33686ba9fb30ef420d4fa785260ac278ec50b1e393d9613f82aa9e3f3b74774813f06d53bfe026836a8daf1b5c05b4ef586e20dcc50480e51dc70f242144ec38bae103a72fce5f08e53a7617c82aa9d2706bc0d080cd014e042271ec3ed0a0538c62fd841a9c5b16341b34e2983fe07f474246d78dae1be270bc0651833100c3754bdf807e010c23d480186ca3b723fec5130a911fee0ac80248ff314847714137899a04da1b0c46306c11fce28f8efe8fe3147c77a47eb8a4a2f7a3f2c50f18311f7628f8ec28faf14b471e47d588be38c23e9c51f1c591f3e0c88fa68f87141c74e47c18602385a0f8c58703e11efe28f8f1e8f7b078474941f583be07d229cc4cd1c5106ce29281b2840b0784102427b8a3e14e20f2c1e504f509e60f2827884fb079413e427783ca09da110c1e30441087e0f1821e8447078c1114359868e0d621adc34706b507be0ef81ee883b148420e447588be11d2238c45f08e114de28f85368d5b148c35641b78a4a06da0d7c525035d06d629281b48d5f148c35746ab8a461aaa359c5230d65108629084208837148420d441f8a42107a0f9c1df03e507b60ef81ec8f6f1f3c3db46d78fd61b5a376c7eb0dd91ee63fd87b888071fec201477f8ff61dfa385c7fb0e151cc63fd87308f2f1f943cb46e18fe61b823dac7f30fe11e463fe8790822b1ff408a47958ffa1e523b6c8010f691d964008764878f1db41e347a78eda1e9a3c2c76d0f091c0e3e187028de31f0c37847638fba1d8a2acc7f90ab11b3e3fc86ce8dff1fe437f45598fa615623ddc7d70ab11ee63ea855889cf1f0427347b78f7e139a3dac7bb09cd1e463de84e6892b1edc24a47078f721252370c7b509290f1e3c883c6822b1c1c08a400b8dc2002a36bc6d700153d563228f4f8cce06447aa4f258b3e0832298c51f0a6106c629281b09e3b1304299c51f0a653b9e26585191dcd1ac629186b09e37146c7b24c178a56305a781c5271e053bbe2958f1a8dbf149c78e403980721b7a3a2c1e30e89387e2958e1e86cf0d241b3436d86920db2315c4670c550b860f482e0824311a4090454f8a4e153a2a6c5270a99152e293854a8a93149c2a4448188c6120223dc46308f511fe231847e87a70d341e9436986920da21b5c34906d510a62948428846307a4118442b8a5210aa213c529084d10b6294842c885f14a421746c38a561b0a35dc52b0d751afe29586be9807061460141c78a5a071a0e0c52d0381070e29681c2838b14b40e246bd8a561af2360c52b0d8111562678454862f0c5c7a7430f861e3c92324c6491ddd3a6e0f48e9a9cb707a472d4e1d899e3872708c52d1c213f5e0738dbe9fab057418f81c98a5a07227e9c37d09613f461bd8451076d3dfe21e8f7f01ce2822700c4c10a3e05c477e8e009f9f0f242074fcd8d1610327e5c45707613d8e33386ad02ba) (ReplayFast.packedGroup 6 0x3e341cc839f204a0d5402880cf00c61ba437586cf0da2049c05b87d2878f0f1c005502586e64092817c7a10f9540b60a88182a057124420e5005886a3f627e3c16309a628345058507096a25dc04385350f8e2ff4802818302f605447e35005a05628327c6c66d1f1a4012815c163039626fc0c484b50a0e14d43e38bfd1e6a058c7e4c0871f9140968159025141d40ae2fd8421083e124427181aea053170c2f850278d8a3e82812cfa90841408e255842ea04313f4352501f8f42201c3584e9f86a2143474f84729ea73d4c23a501d8be61aaa80dc3011f8140663168474a02f01241b5501588363c9c3555013895e070a808c15d201d3c2e1d0839f08de3c2a807c31f03853c76262862d09020d3c1d08f1d0735403627e8410a017029c2084ecd8cda3b32800c645200140263d08728a00f3edc28150058cc219b48008a0e9ee718b47b950038926196a800c5fb0d553ff62d783b49ff70c7c1594ff99c1a0f2c2044feb8c960a0c3154fd188363f3627086aa9f4713943564f9b845a0b9275fc6c51d7d1ff626487fc9eff19143554f638c0610aa78ec4910caa05c276fc46f0cad38de3338be98c8a1ab24fdc37b085124961e6840a8f130dcc20e447d80860da21c6c3cb0a05058e0b18789071a281c23e85171c861104502478f812a032a23ec38d140e1e240b1888f1126110421b8a051412133c042837b0f1e145c23e8a0b0c7a3ba47a8815f01c201723fdc15f0ff51e3e06d8754871b1e240b1838d1e06126c22a8a0508763f5c504438d924a1e240e889bf028e14540b184311c6e28241e48be9140a13142d9838d00be03dc07e807b1b7e103c205849b06e2164c1a7839d06da1e3c60e86e702d90e360b184310f1214545f48a051c6e28241e481d1137e25dc0c48527124a223c449847d1416118c2648c1d0ffa1b145078645071a0c044fd867301ce140c6df8109012e06647cd438d898a051c29281b11c2a1c9c26f8efb0dc20e340b64e9381ce10aa71bc16308762fa45024ca99dce0d747e64be9810a11f450587078c7a3b9a23ec925098e1e240e889bf028e25dc0b184310a1e1c1c095847d02d92c0e0a38189035d1f9e71b84708f57142c29a81890f8a394c0d74789941a3dfc0b146e59d6214d2165ce350f8e14d2152c35108e60f843cb87ae830b11cc71a87c70a65058e165816308b628142d9845314120dcc49284c508b2281c15281850a2e150c50584c90c7a3bbc78f8edd141e156c2ae858d0bf6181469545438a1a0d443d5847287531edc40442cd8836186c37287e6830b048c28b82cd12ed05961cc878907c1058e1528925141a13047ee87c50f921e6c7578efb02c606140b6805f02c906160a184910926051c4df8ea913f6061450783230c9e071c0e180cd01ca14045048b030d85061628f8f6282cb058c4928a0d1fba1f1c5fe87c51ca6130415289770a1632a40c24163924a058c02f8a0d1fba1f243c5854312ed058e1528925075205940b18be8875324944bb8a0d1fba1f243c5854302d20ea273cc157004937e627f842e995306240d787d3192f033476f4185937e3aa40c24b038be61082165c2a505962a4c5058ca9192e2c0c5f6807b010a0504502815902360ac424e8f031bf12f062d98d2096070b2c28b89251782059c15282cb1526282c65489770a1e2c0c25d845f1c86153c50286c50e0e283c4df86451d5227ec7b18803100a38d4370838b08e50b2e7d182cb1416249450684c1054a325c4bb8f1d0f8a1f247298eaf1df639e44df81471d263e9e02f816c9cf304fc28f888f11263aa473c89fb141e19147b14fa38596282c4928a0d09822f04152812302d22fb40428a0512ee3c743e4878b0b660e841a78f811e1318f42404ef58b2e0daa165c925178232a45068507098214cc3e387c91c6a1e2c77d8ef502da12440a282ca9deb0a945068925098232a45e0845f0a0e14cc3e287c71c6a11cc23a865312ee349c1a78e530a3e017c0b387b31d260dc41c589bf140a05741d8849d1ff93a4e0c487d3035e041e05380cd020d397e1e484269bf3281c1b48f08995324940958976980715ec6fe4bc1854a33da391c5331c6e11d229ec15702410a9649284c712ee0a9429e8bc103a2116c22989bf140a28240c481470b660dcc1cf87230f0d2f06492853d054a03ec4bb8a0d03ba142c78e83170f8e1f244fd8bfd0f1606340d18543898e048c0958a0b0a3618f460e848109960d3c7f98a048a7b0a944bb8925098e300c29e81d108b2116c2298543137e281c5028a09031216cc1b98bc11f821c9c3c58399069e0d445058c058c7a3b72601c925180605a415280fb12ee28340ee850b1e3a0c5c3e389fb17fa3b62601c2a512ee24942638c030a7a07442a3845908b6114c2a189bf140e28145048189028e0ef41b98c05141630740b7870f1ca61e6c0d8841b05f217cc2fd8a0f0cda1afa60ec1231e813016288812b1e420d4472f4c03854a03ec4bb8925141a07742858f1d0f8e2ff41d48163062e06121d4cf1d0f923bec2638f2102de3e9c50543638dba1eea152c977124a131c1b182a503a2145c4df8189028e2f047e087271df605b409182cd8256282c2648f40854b0d8c4bb8925098e28340ee850b1e3a1f143e387c90f362ff471a878b1df63014152816d092205141658a0b08c6146c1d481859db2))) (q (q (ReplayFast.packedGroup 6 0x107c26b853287731424299431386260ee2863c509088614ca076c0ed01d20092862c04b0901430e6d78101189d3f9e25f84451fce3c4a860c4c702dd42fe270841aa17b1ed478a4799877a17ec1f387990d5542ee70586a2a17313bc27882e4a16f19b428150b59c2242d40e487d709fe0e0c21450b5895a056c21490b387a20092858c42d085612b427f81c89523132c54850af8b8e0f4a856c4cb076d42ae2b285b8a153127477450a7808a012423d50a580de037c08243b9a11a0ee2851c58904290ee67e181c5a11a071c0e2815b0771428679586c0a13f036406f8024a13b01ec03780249de33bc4796c6bd1e5a1afa84dc4c10a690c460e78310a13313f42045097832e071284ac49f095a0ed2849c38301c210a2848c0850761423e2bd8dfd1d1a0832846c19302ae070a165c50705951cde39b83588a7b064c29e508b844a096a844c1930a05421e1de841ea10b089416f50838ce60b8a840c4fd0d7d41fe2fd86b09cf3056c73c4e3188820ef41b98e309fff11041de8fff054941de28a90769de7114c2a746c98d923bca188c3112027038c0e34ef3a026153424e849f1de5404e27884ef0626404c18986bca0fb16cc69742ad819a029c15681aea0f706247e050798f6a197283bc4590a9d41d62b585f0a0e71ccc37c506da0da41d48398d6ca0eb08d41208c42a0e708ec624506d9a8641b469e5071846a090c6be506f847a367a836c237186941a625f90689da3051c7688fc0a0d7136429a50698972131c4ae45a58b4e1694258506788823a7a832c35108e5418e3fb8532a0c3131c3da8efb0cba124c0b7505f8122087a82ec22505c91d6e3ad874e8fa712fc3e94fc58a163f1282bc50b20ae1efa82dc2ab209f0a4c1084f57831a0692503c645028e06247ab4a059daa05b24e1c7cf124524ae7f5857490df04ac3f945f5a05e10822d8c50f20ae38121e3c2eb060a0cf2047c16303b6023a1e0c65518d5023e5038163011e28641878a1b207627fc7d681cf138d023e0b1830f140e143c22f808f125e24c428f8e050c8a1f14757903b124606347d6866712221db4355830d02ba0eec2f985fb125603bc21784ab0565023e0b181cf140e058c1878a05011e272450e8189028e19147ab903b1401023e0958163061e143c22f851f1c0a1f143e387c917fa38d477d847508e618b42c1862f0782194c2d881450292051c43789cb05e6023c4de8305209d023e1a38eaf0a1e117c0c6866703421db43558035011e0f5c1e345b18a3e058c187816d0f6600bc1c5805500ca1bac3bf83590b620c14175904e8b63147c2fa8fc5137a063433385b08beb3f144e545b183420f5c3b643c1869e0d1c70287c91df61f143cd812b0fe605ac7c98491028a05240a3805f005e16bc2d985b110de272c4e0806507661ba4218845108ae1b3c2ac89c513860f042fa841a878f17ec2fa83c6982704ac2878c12a0b304ac2878ea720af1f1c5fe8fc49827304c7535055869a140a829c5070a65281e0b181db140d414625781c89d5b127c24e83051d59281e4c08163061e25fc70287c51ca6260c47f8a07141240ec4ba504f84fe05cc15182a102323e0a826c6450cb5412e2da85b70ae941162e18574a0770c147b2501b8c0609ba3ddc7bb0f060d62507c15d0565282e2e785749413064480d4a07839e258a502ca05125a130450c4a05897612d449747378f0a1cda446c59306d5058e81d8a0702c6282c4469045152613442188eef141e412c502904d08a62822826c5b30986191429183bd06e617ec20d879f0f4240f440384df0d5540ee0b19045111a13447814fd1831206c2505d045111a3f445038517209a048c50584b902c62234268854b0862413c50285b320763a7a827c1631f0e2232826c88d208a058c2688c14a09741140b18f71810e3dc23ccc799101141262388f2f9e5e195a7e8ca0b08be41140b1888d09a2145422a854b140a10c422584b7141214841b98eef141e16cc32285fb207a1e7c4028fd0a07b1e2c370839f028640f2823c34f0821411644681d702c540ae81581aea0870be415950419f8a38ae7158534a07f3b6c29a46798cf21b0a81ec05f030540ee02f903982aa060a81bc37b084d22360b18f17111940d67068fb70d3940ce3da878b1fc940c61de876ca04b13fc2074fc786e63f627c6c507096a10fc1a88184941b038401242cb859611d24dfc36d0b26103a4bbcfc30391224e1e083bf06c5224633982ef0d49223e18c86c2911b28345058fc7140a22340b1888f112640940918977026a04ec0408891137e054475b8183004a126c7c0c0dd00b9224625a85070a621f1c71a847306a2281c7c0834f17fa06240d08f8d1121409644681631d8702040bd488d941a3f1c5028a0b12ee223409184b5088a141c29987c71c6a11cc7c08351140e0d3c0b181cb137e06247c687d3112328240538ee4911b058c0408977141a3f1c5028a0b088a12d428385330f921e2c3e38e350f2a058c0b08891111a40945038ec3093612b40c050258b660d441d0847308e20e6401581270c6218bc1bb837500c61ba4367855901560f042ec83e69d8716cc0b181cb137e111425a85070a661f2c3f183d50a3a3e34504844d0792109c21485f301e63b0c30d4f8d8b66062422284b50a0e14cc3e4878b0f8a3abc3cd8e5302c60584448888d06e6) (ReplayFast.packedGroup 6 0x9254fc235163d2a0e00980ca8c4b2e6c5ad8243163d129e19384a709d32b145d244a78952129c31284e922322a7a274c625064e13a424c8ab1051a0a441478ee916462b345748aeb006e2a9c0f9872f1d0608140298057150603c455b4aa78aee161c2c2858117662f3c024836e9543129c2549042953f12a424c911f02fd1f363e68e04953b0bfc17d893e8c4b2ad43128a9d153e2af45608245158e1a4c5654a9f953a2a7c3128ab5064e12a424c8aa1154e2aa45b28693155e0ca45b08247162e0a5c5598b14955f2d5c1228b8095532a9c5ae824517521a4c5d64aa796662e2a550caa101ee450a54eca9f0c4a2ad41938527095214b424c8a9d15522a9c5568329155e2a8414b8ab303b92a7e3128ab5156e2a7c57b8af3065208dc580825f15dd189655a862515722adc54f8b0104be09945778b0d15d616fc2d0910515472a8c3a34ab995720c9c89d913c95732ad41938ac101ee2e248a08bba8c4b2ccc31282ef15712c561938b22957314ac2968ab913960bec5014ab985fe0bf44de4aa584be0b9a550caa1154a2ae458b823704be2c52552c24104762af412f8b4895432a745538aa1046a097c5524b2f955a2c7c1208b5a956b44ac5d284a709522ad2572c6ed0e8d2ad6158828f051a0a4455a8ae517b62cbc5a380310b0a07cc02b9124a2872e248a0c293156144fe0c88fc0a277149c296913aa27b129c25484991646060488cc28f05612e2629384a90a5a126488c4b6596ca0ca45c4513b8102077289cc6f100c51c2e38586eaa26f019489ac6f10e6944ce2b285f0a2631bfc06a512f851e0aba895c3271589447e07e8180a0e708a412b4bd78d9a1a825e4c9e106a2276a3a2c72f1cd21d125a7c5bd04412d063c58f889677129c25482b29647149c29681dc8dab0144031462585ee1b540538625150307dc12a4625969e2cec17b86d504662a045918b1716ba18948894b23864e2c8c5e48bd696472d045914bc9864e097c130833717913a663a8873322252f5e19d8ae904be09848898ab715d62dec5864a81969e2a025e4cbd715962d1c369818e969f0be417b8b3b03ee0cec5a78bbb81ee08425a7c6d505ee07dc0538b4f04b92d8e1c3845c969f084c890826e96770bdc5a78b3303ee0bdc36a80a7046609545b1826104be2e7c58f8ac11676444c5bdce8d031d2d8e17b8b8a96672ccc5ad4b4f83ee1b5411985270a5a2d3c0ee808104212d3e5748af316833a648894b3fa0e602ca561c6fb01652a0617b824d15022d6c3058b9a956703dc0c04ab1894e12a41584aa38e7a1c3254dc05322391b5617b86d4952f024411046d5a23e07dc11986d5152e00b40f6872f1d062b0c54d825d156644845518ab0953707dc88f8b5b0daa2a5c119802d03da1cbc74187310e9e2b0c1288a9a967b014c1064ac58a56149c3664a9b8a56149c139832715361b345eb4ac380be095c5cf912104292a5e36a8b5b223e07dc54b825704aa08cc5cf8ac322422e5a561ca8f01fe03c430c8b4f1586082459e4a978daa447c1198a9704a22acc8908ab10af607bc3978e8315472a8c2cf820d00ae098c54e4a978daa2a5c5ad4a9b8a5214ac2e7860504c616742d18a9b0c2a2b1c8948b4095372cfc8948ac4952f14a42958b9b173e18542e786050b462e5a540cb9f04c22e2a36ad11f16b62ab436a825115022a6c3058a96953703fc54d4b3386522dea540c25115022a6e308860b17752a06119802d03da1cd4378825115020e1c07a80650c1601445634a81818e2a6a36ad11f155a07dc11982570daa1cbc7418e6915012b762df8220953714a4293845c950308cc5a685bf22551b560f681ef0b0a15ec2c38577004e00b401b8b8f080a0dac54086d5179236f454d4a8195020eac56e46258e5e3a0c12f8261157a2ccc5b1818f80ae4472089c6250226063c70a512d80ae0812895c221000e447459d512980ae0832893c1ef224b1cbc891ce830409447e0fb911ea243168c294852b0b86181288fc2f7163d44762d0820c9e4b015c792511b8312142c0d051198302077288bc4bf04f5414e25a9052a22b02443adc75b04e5444e01981eca2233a3c110454d89a21532887c235221b00b46fe510b806637f2884ce7306d6010c10d5107874e39ca3adc75b044144160468220a20713440eb8f029c67075419d4a638886298a533c4370876299a531c43d088a298a074c0e91c65401e28e9006a2030eac2c6804306d943fe08c809d004943f625e827aa1f7250477389429d73120c24885331d7206c2819c4c30b6640ca87cc43d0bf643e43558485091e14cc817841aa1f3201c40487a11db6106c2418532a1ef142c75a8534a1eb31246a182471b3d36f6021858d07560daa6c9cdbd1b2618546dd50f38b92165412685f0a1e334c467586151a5543be1258047019543b62d9885aa1d71f8c3e550e98a36147474250e7870e16e2872c5930b2e1a7a871cda51ab209046314d539af6354c11a8d9ca1c3354c62d82411b39437e007801b0281437600f80150195436e0ff863b054143662d988d8a1af4354222844311a5435646c843b11d91c8e25a8722a1a7112c2a44e4b8b6637620ecc1d90dbd18e628d86391c963b72868ce5b0b9e0b842815063a0c61972867c5110162069a866d0731bf906a628984c90a99067e0cf84db0351432e25f8534a193)) (q (ReplayFast.packedGroup 6 0x9c419942ed85da4212765cecb03613f1e2198fc6a3fb3b048df51fb836247e60a191f78c9e0c8415951f5897e0bfc32281470f722ad48f5c7c523d6385264bc189034a325c0d751f386ba132c7328071076147c615b8ed0a3df116c54951ed89a2152a2eac3cb045e17528f5c4db0a69400e2439002a3d3134489551e78c0646fa83cc49320f11ebe22087aea3cb0d448f147af8a1a0d442d987aea3c712e428684709fa719447e951e19e2e29f2325c4670c9612c28efc7e31f52187a8eec64f0cf30c6433c51db8b260d9a3d7c4c30f5d47660aa818097e70334082432b9ede2fcc19551d78c7618dc2ba51d5898614341a884710caa0e62824c4b92091474e39e86f8a3a309c430e51cb8b6611047c251c7a396251a7cfc25704aa175c7cf4fe59ce6471c1b547af88e21ebc71a878d0fde3f928e7c2e5239b174c1e951cb86a23462748c4c91d214726267837b089e0ec2732c34b1cc90e3e1c786e0a38f164c12b50658a1a16cc83285431c6a123c3f78f14a38b1fb478a515b8c8a456a3d2c5fb210e1e943d0872d100e06bc2728f7ea38707dc10982570452412a8e0c6d10dd546fe32783210d8546f62d98620a31f0adc263864505fe463a716c5df07cd346668c8e2d1a4146ee2d79172891312243c851b9a2e636f48a451b7846a35628dac5890b712abe0fb8aaea3670ef403547438416014c3a151b18d4a3fac70540e181c200928d7c63b0c6e3b028d6c31504dd176e7298eaf0bb5365e2288d96a247448c37440e18ff601bc0708383870601728d5c21d04a946a67aa8a60a34f02141db47e18cb21f8430d51a5a34a289c17f8a42a34b0bec1808a60a347297417d8a3ea343252417d893ca33f0adc5fa519d8ac615a42dc519b8ac2159c2dc45a58b4a16e28ccc5630ad2079c2dc82129ea712e47a9519785f238da8cac5b32321464e1a8893aa323191433383011f5d463e32d87ed1ca63abc7d18fc0a31b021410c518b83ee0aa28c4c6510c96382a8c3c5630ade17c283ac7fb0961157e2af9074a30b396c28151838b9208c21f4c1e703d209521f2c3e509ae0fa2653c3a5194d3d1626185b308823d1264cccfb17df32640b48bee8933126428151818b22164c2404a6f8972130c5374a0d80be043206dc0db141908ae11582e4a2ff19b43514ab7956e195a8bec30b1b8545ee3228f4ea2f313fc214420184020972209c49d082545de1808e36a2eb0c2c19d517383ee084a8b8c37b158d1f9e21f83510fce14ca8b7c1e7053d45b603f81fd042145ae2d783b2a2d3131c0b8865d00be3fc28b3c22f045a39ea1b0c4cb06c145960ff82a8a2c7142484d51618bae457e31686a4a2bb127424f82c09e9f051c7a743318caa0cc2804d00908393a8e17f8ea30f73394c75787b8a2b70bfc5fc84e51d493cee0c882fb1e7545668aa8d069d470adc75147ff8c8a0bfc1988f3b0ede13943ff47b985fe176e5f484e51f8117662ed85d90f713ee617e8fb91edd455e66f8da50a8e366a8aacddf0a8e373a70cc2fb028e44fc70c876aa2a7394c75781b309ca2fa28a8c4c7056e19728a7c19105f62f6a7f4c6c51fd145361de837321a5452e3fd822704cd2d7e5af8bc30c1e2f2a8a4c1f70421451e1a58465096118762ef861ca28b142429851438a56118c28d866d1bfd450605f80c30049425684a8e29043544f6142814f024144ee0a9805c9713037c32f486582aa2e240c148639b32368c2378c9e8cbf0dfc02e406b88be14343c8406990c62194012400180d2000403546598cb2121432f4e9f888216cc74f4f278c8a17ec3588f27210d44ae0aa80810305447e190864f02aa0aca88cc31b212d43e678c849d1d9943be07389fb88a227ea869c6450cce17ec80a432b84e20caa859c15d063e071a848c0e70c0610b2837c4530a96126c24f842909fe07026cac50d20c9364e6ca8d92a0cf12dc8334f13897a3c4a74fc4b71d3d150e25b85429fc712f47f14b3b86162cea7ffc2372209299e21e8a668e47141c3914461846a41ba08ac46102290f4628a90d281d30f4407441f1813243ba0efc1df03e1061625a850703092af62648abc83b313440ec46c983a61b2278dc4cb1e353dbe33382fd17d13c1633982ef1e452c5e14386488ed30b0c3b487670e56200c58b4bdb9d9606ca5e7c42d08560e0c8594bbb8a6211143e587e30c411d5e2318756976710e420dc37308352eb60e5815103063adc0364ba98cce43e25cdc45115dd2e2e1a4834b099642425c4c49d05611e6621b879897030c2c1374b658992144c76e4b61869a0d2c2298b5d81ce10a25abc349069a145422c840896930d241a584cf08b642425a3c45715dd2cce066805f02092c8e28086a2963f16cc41a4b1783222c561808b0d8d5a2c0624981b085af0b5c281434186160d0257bc52b08ca0d2c579c64f1edd2bbe1a4834b0106134c1d8471b8a0e1c6c8294aeb83ee086a574c8e911b60d444794acd856e4302565c1f705412b1e06d83d108512b061b98511098a0d4409584730a861ea43cd8ffe957b144c23d42c1862a0aca15fc2c109ca0afa3f2c4bb0fc92ae62688eee956f16bc1094ab589b213947824aa195420c2c2744ab386da102254fcb5b153e2d32558c3071d350dbe024859306dd2abe037821095530fdc7394aa195422e2a105c1e104152a9e0f482310ada) (ReplayFast.packedGroup 6 0x130c28587bf088a1f143e48eb91ca61e2c0d88399073e053401780630dd23a0c1028cc6953b3de454e4c17982e46d4707869c94773afc33687b90c3a28ec15b8ec71dc20c846708cff1df309c417b892e9dc33de48d04ec78c9e16cc0c487bf088a1f143e58e530fc647ec17c83291d8e1b0a51dc61d0b661ee40c484c320f23de451d4cf780be3be251dc66d0c9e0be436182fb0c3a1ee47708603147610ec45788ad19ee48dc66e827114013b862d981890986142c3df84451fce1f143e387c90926123c7298bfd0f1606bc1cf80cd00be3b82176c31d05d91ee643287b8911f193c44751df8b4639223dccf7923be187426187b9056e2a7440a88111202243c2d98f551ede191424888051012202c3e087b50f163b6c3bc80cd0cae18b492d890d24be23fc90382f7155e0aa415082812282041402f807b073e05042188a92a4bf09c4197519384ea0ac23dcd1df0c3a130c3dc85b323251ee63dc922ea4bb1114261851b1fbd49661388922a42f1b1483b51df8cda187492c82b70b66485c67786c5121a111487e91df0f95496692c82ef19e5496666e921719ba4964679525b888a09ea92cc2f717ea09c44ba5257893610a292ac59b06d939f673e8204a45f2fd44c8521f8b6641e27ddc5b31f7548060918ed8a3ab10fc8ea51f986e643f43e2879b2009389618a8e24a0f341e4196503fa07e1dda83ccbf920f21dca7d7c6451f5d471617d82ff1321468e28e80c70bde48323dcc6450f7247121c7c2b7028e130c29286450f720bfc70a87ed0e1e3f0426f865d0ed60e3c3935193921e4644480515b9fd63834352513da32624da13bc13504ed258625f8960a09f450c90f4a2d97fa3cd477449618ede1ddc7578edb22790ad60f582b4929f09c46d2494d820a043c0668431083924f65fe8f688c3b1874432c0810d7b3b0c82788648c3b18744b085171c8624f41778a2d12a60bfc35e493d8a2e390c49a893d03223afc4a986450cce3dbc7aa87c10ed2200c40381430922033413a87670f420ac4162849d043a3c0c2a5826b129a10c422985f31fb2253a4b0cf7912c1345631e8e9095ff09fc9004a2d863a3bbc24e8fe892c30adc26381470c3a145c721893d12c22bfc0c48bf51da228c4091812b231e28b4668c62d1d212bfe4c38f55134d258675f861c927b0bec17f8ebf146120ce09683628c3b3de430e46bd862a33fa30ec61d1066456c8d0893d0322243435e89611ede202c3bc8085065e4524138892e8d7b20f441f84a70cda193c190889f237e1af457f8cff12ba0bdc34986950a1e24bc68a90d104e2334411f8f90a2b7051c15b91a3233e456c52151a3856e33d40a382fb234a22bc456898f113e062476b91a28c3b3de430e50918d9a3432412c32919bd187630e882510653c6e042810c904b3c6c3e287c71ca63abc5fe882519762a7424991f903223dbc0d9890f019a42428fcceaf127e454c3588085019a17cc082810d042209ac22b81f0904b3c6c3e28e530cda20948fc8ea0a12302142858ee0904b20a44128f6b864246fc04285fd055608647a4c28320953c6e25f87bf1c0a14d448585090c7a3b9c483489f8cda227c8df4cbb9d5e394c750893f05fe2fa427281b0992f0dec8484a2b80e2057c5c4495185e2343216fc1eb03d20b7a30ec8331ef21872451c6cd1ed5187615b8bf523ea0adc0a384bf11461f2477d8f7502463a2430e899110de2902451d1630f7e38144c487071319187615b8147097e1f143e387c90fa21f2c7298bfd1df61de43f18f7502e2048c02f91491d1219b415b81470c3a228c437892ba10a27fa451c989237e115c301898b087a33da450c63d1e91187622185090cda051c64b8975237e09c42f9861c913f17f42ff863d1e3624aa419c83312a20adc5fa8f79145d20ce92a889f1ef224d448282fb032220cc41a850b0f7e3eb43ee87c512a60cbc72982710366249c06683212295227e7bc82b7028e227c702886f0f8a394c7508986913f0adc5fa91f5056e051c5168987114a228c44f88a1146218f428d81890f7e1fcc33687c50f92048c09281291ca63bec24081af02e23fac8df80510c063b049178a2b0aee0d942cd80cf08ba32ec36e873503e5495625f84c712a1494e13f82ef054d494602f812302f5493e0918ec2a49b1d7c15c524ba1260fca924d2410901491e3e38bfd1f890e6e1b98433073549162f987e0a487164c2c88edca483048c7e2523fa00a265a91ec0cd1b7d48ee0228140a47302148a452378642452407c914aa46b017c7c4523383ee0972771c44d1dc52d7622683c906e22d728a5d1f7229201ec8a552318c5a11fa917c445087a28aa535c445087a29aa916c8050f6a195a915c5c905c148a684f8104a44f115c1ae840aa44b051c5108f5514a941962209064a42f204440a864f04e223fc19092169f230cbc7c881a4a44706243ea522185fe3cde79b8f6ea27b41ac5f44277833244f2089c277022609e290fc0d9020926fe4df840a99eb0c8467a521d80fa04ec0bd521b9f22485290cc459152548562889214a42f4524159807b0ff603648a5521581620692909c6dd058a0afc3ae866903c9484613a82c2a41f06443b4463f8c7e0d94240520d87921134207520b82464182904c1231829481e0fb88fea40b36fc4ad520386323d92900c31505d947fe6ff83d2a10b)))) (q (q (q (ReplayFast.packedGroup 6 0x110433686c51dde06a42a7849d128e114c35d87af128a17cc31683bd06e61a742eb82cc836f02bc08981471d7e06dc52a8f551ef228820dbc165015e06dc7bc81130a2e390c75f82cf028e2abc1a884410b663464560845307a50b3e0a38f79153906de0db80af0992145c72182cf0c7a2d9444885931e3d0b3e54984531d7e051c08982cf07a7296c7aa8a22859f051c2d98525098e0dcc54984311a2a18f409f8b65069e329c1cc8b051a5a33e43c386530f6506de0578a9308a610c42318ebf028e145c7218113149a2a745228a470ce61e940668a450a4e0c548d68267045a089411783d302c6181428185df0ab60b3c2f89158815f059408981b7129202bc4a58fad1ef224ca447c94b1f5a1f5449940af836e044c0b28949097e250c28885350f8e38d405789470cda1f2c3f186e7128236543f381230c5a16cc51d816310cb0bdc8c546e78cda20b44188f6a815f059408981b71292250c25f85110a6a1f243c587c717fa1f143cd8e53105620bc0c486e7128210fc43281b11d7205340a581a5015602bc36786e900c63d32432c64f0cda0be4361860310ca2512373c82d1062227a0dbc1650226051c0db86e7166605947bc888e966729847aa8f79144d223e0a38ea70f8e2ff40898fc502562aba373c1470226223c3ea8ea70f921f1c5fe86e70226489465d8fc48dcf051c08986e7111f29847aa87d5144d1b9e37387d58d9a3c123d8cdff01951b9e0a38ea70f8e2ff40898cc7153906de263814702ca062408981b7111e2fb45298a5d02560d446ca87d50f521ec40538e530dce06bc599816c97db044c3368ea70f8e2ff47e2812b14a210fc8df85f30c0647e452b488f8c7a044c5f68a530a22146c1c3866d111e1fac7f5864f1192233417c91f70d863b0424f85ff03fe3b747248dbd0425223e31e851b111d32ee21f8efb0f161ed428d812324ba05a478e8f4497db3a9c3e38bfd1f8a3a9c3e4878b17da18f428d84c7024605a4240834f0b6611141d04bed8c7a146c0a387f3111f048c774861d893e47da0dbc1650cda131c08981b70c3a294c5258a5d0a2204ac3f580851192233417c91bf23ee17f484a8f49055518760a381891d4e3dec3e287c71ca62ff40d780cd111e02147e28cbb031204ac0b48a51118a230c2218bed246e187265dc189028e3a9c3e28e53035e1f2477d87f302e204a402880650dd23a0c1028cc2836f044c0db8113028e06247538f7b0f8a1f1c17c8e5317fa06bc066888f010a32ec1334cc78a16062479a8e88911f0be40c48a45117222dc8a5861da42a058a1ebd1a9144d0c0e1eb806a836f2334464889f149505960898903028e131c0b2851d0606390c83b84591e06264c3628a93093626744cc845f198e191429281910602199c5f4880510121b843958373036e48f44cb43038226240c1818ce113390c0e089899b02ca240c263866d0606266470287c50f92394c3c5861d0b66223c9018984911f193c2228387227e0be436186030bfe265c91a8e488c3b394c4c984570c3a2614177888f132e10f4681488f88ae325a30ec147032206bc0668f1a860719b4354811307aa131c0a3885710aa11ac67889930b66111492d87c50f921f2c729879b0f161f8c67b861d0576175c44785f31a4211344cb837317663e241cc84e300c215fc0d8830306b534864c985b30a3a34842d18e0f112133de42a885719e2264c3368985032206c40d782f9019a099c8df86030bfa265c7c4805f020a413c063823099e3147422b80851dce0d7431a83b30b6a3fe48254165822605944ce890319c3051c7aa8cc79ef22612104cee90902132c73941658226265448184c70cda082428b8e430d8a264c0d4854f0b6611044cc84530a1a0d443d789970c5a0ef41b9869d0bae0592104c66d02262654481899b22c61f147bc82088c3b187430d42098f36394c4ca8147130a064489f81af05f2033410491bf04ce180c4cb83731326021465dc10503e2084257cc0cd04dd2abe52f8f5514492a765268f55143d28ee22185df1f52186a432cfa91f8d1ee622284431489085e8ce82168db7164c742461d8be6223a104d1bf0be6180c91f41ef86a22382089c86503de191430e8387147633842d982b7153a08241778d0505de0aec13f8cf121b6044c2dc86db0b3a1cfc3868cc4841307bc3dc8a3b198e338415b8a9d04120624322832f17b61dbc3b880cd1d5e2ff47b78be90d6213642fd81a51272029c229810a84131ee40c4861d1476331c67081ef0b660adc54e8271070e46643228517098608247b786671eaa20143b4814309221e2c13a82b1093a19442a58cf71c910826414925905ee2abc0fb914919fe331465b807b15f231d402b8209040a333c39d82271cc20094089828119e12be612f80f104a907be7bc8a3b19c20adc30e87b9198e2a740c481ef17b6033466f8cef0d260bdc67489310bbe256422c8f0319ca126c21d920483df24fc2d9838704e224c417b81f722922be465b805f198a3b1c65d814d040a1cec39881ef2226077c2bb8c2b1a02031c80b4cbb898614947508cbb0e4e1fb4370865706ee16148934ec78986124c247864719761c343c3873b073a1cc40ef4ce194761ee40c4861d0986487c17f82fb19ba09c467982ef05ee280a663ca3b0f7218743668cfd056e2a746638cef1df23432663c5b30312) (ReplayFast.packedGroup 6 0x74427684f1085212b40e04f1f82a207340e34f1b872a0d62787c1d522553c2e28585349dfb048c0b48f1c8fd704ac3f54ef983220bec0d94ee185fe454a763c1910cce3eac13d4a3d947a0c0417d8a5a947b288c17f8a3c8bb317ec51444838e5217643d08483084138c67f0913e80ef01dc32f4b89810a2e22715c6c521f1365e0e8906e88e312d42384a6f897e29ba6cac4b71b2934d6261903c9a5b13147854ac1886e2b02690d0230d8134661b8848f203a10ba58ac1911d5e394c3338b14954b0bfc2fd8b0085c72a941714d178c0210ba580ce531d5e1abc35884e51601344e2f98a3a8fe30bfc3b787770fe23abc76d906b091930d61228c349a233bf40b64d0f869a0d242084cf98c0628ea052c22d0149044e222811299ef3b6c395909b09b63f020dac147036933d63b99084956b2ad40a384bf0c8a176c8f54ce18cda46fc8d785ff2361325e2288c9687c3478c8b083e0998f11448b84cbb86a23fca5f6c315213e0844155821904ce0a2c2c791669667456c31b85750c76456a587c46520a92c160a382b71e752bf62cd8fc906d92b36399910a956f16cc30d4aaf82aa0ac254ec07323b129260f5916e9477039c506c44d129b0f24215489f8bde1a9223bc40d081e11dc810488f828e2b32238c50708e120060438e3a8ec31d8415547d58a523d1a3bec79b1ca61394270902a8ec318b414a8ab68ebf08648ef826e8e0f12fc2d9925b088a1f249058fde8dcf012c10846bd86160cf22ecc7291ca61e843e290c88b63142c92385328ab3168c8da43d3815e02041e944758b662eea1ebc50b1c56446a1e9c6bd015d0f0e33691be86b73cbc23a4107815e3dc40834113887a291a083c11306b6292405781072206264c92785b114950efe81c8c1500be048c8334107815e47a40834365894a054c7874363870212c21adc13d015d0d562fd901f1fb10a962859040820f041c057811306aa266c7618a531e2e297428888cb118e130c0b081230b6611043d790650a8618c4317837505721d7c3b085590bb20efc152435586aa041c0578081015e142c26185350f8e2ff4920817a86ab041c05781131e2e0d540bd805f09860e1c3dc85b3132a0ee43e4878b07420d444cc4355824626547c68998836f17cc2fd8d9714b1041e0db8106859f0fcc7cd8024836f3dc405741078226292c05781071e2e292470287c717fa490476141658bf6265a083c113015e3dc44c940af820e02bc1b28164820f041c08980af0a3a059472189410b660b3c4a58645036e251c25c89330602199c5f488050f163c0c24d84590f8203346df8945087628347c441658226041c167894b02ca25247d688a312650b3e057921702ca044c08381b7128e12e428789490a6a1f243c587b50f8e2ff433680af0a3a0b3c4a085b3088a0d5424884930732195c2378fc486ab252422285b30972143c29a87c51ca6193c3e587e30f921e2c3e38bfd0f36117c415882f031214940d881af05f21b0c2f986030c3625142eb8373019e03445d987b307320eec1e186470c860d3c1a9835508220d8c053812722350b3e08381130dcd06de08380af02ca044c90c8949111e0f5431e90fb0b66130c415882f0a3a252428585350f8e2ff422281b70986142c29a87c90f161ed43e38bfd0f8a394c2358189036206cc75c8493029a052c1cf83990cae0d3c017858309020d6c091877d2236022c36741b78cda18f47f5864f105a20c428e82f9036d041e08380af059e0d968ae8f02859f044c0b28107015e41dc362845915263c0c24f849d028e2abc095850f20861faa083c2cf028e044c5998f7902ca3a9c3e38e350a16041c1eb82cf098e051c0898aaf06ca0f4a083c2cf028e044c59981651d4e3de43e48efb07ae0b3c0b284c7028e02bc0898aaf153a04ac22b816d00be041a1ebc2cf028e02bc089863d1dce1f5454e83d707a7044c0b282cf028e3a9c3e284c7015e14943668b0f1a6a33f422286531a4e1ecc226837307a50d960959018859f0d9416783870cda05942638147015e0624089864f0f4a058c3838a5d0a1e04ac3f581a305f21c7436185ff1df63e9c72447078cda06242858ea71ef61f1c3e582f917fa1f8c36185f30b66111430d861f048a069235dc12b1f890d9608980af02ca0b3c31e866d098e14740c4864f1fd61aec2d987071f821c94393872917fa1e2c3d08cf506ca10c42268a5906e63e2402f81690346067c26b80a712990d960c48fc10e4e16cc32784c7028e149419083648f4b17bc063838985ee48ca1b2c3871a261b0c57e8d111a2e168c32985b90dc20d941c48d0e8e0f232446682f923ee1b0c24f88011d811aee327863d0cda14740c4850b1d4e3dec3e387cb05f22ff43f186c30be616cc222861f0c36175c35282f7034a09140b141b78d8606dc76042cf815e044c0b282cf0d76115c33680850e0e041c75388cd11923daa083c12b0a1e051c0c487c50f8e394c5fe81af020e0682383c8c511863daa35dc1891496304c52442cf82ca02bc089870714963a9c3e38bfd0c7a22dc45c866d0a3a46fc2ff85fd1fd615d40dbc365249102be08980af0a2e390c0db8943128211042d982cf12961aec4a284531526471a35dc645098616cc22083bd06e617ec718914d059a40543cf89330bae177c33087b502c6195c178915e859f145c72189410b66)) (q (ReplayFast.packedGroup 6 0x52450a823919660a6466e865519d905ae0a4823919bd052650a8cb102922f941078cd50c2a33220a4cccd197e28546588149070e014c0b58c91005605a403386e90aae332c1468cce8aaf04442ab416b942a32c414b8cce829328546588ccf052e285465885d702d605240238ccf11c62f94648802b0afa334c92a846b051a332c666811102d204c44f787088afb00ac50a8cb1199e0a6466c857d199a0a340b486331995238e50a8cb1041e3354667829911c6336250ac243047a33224f7c557197d239e021888c91cb34a41ca8d1c91c71954666418b985608dc667416b82d6091411f8cc882d7335c11b8ce8829330a46168239184d05164d7814513de062447188e702d629e4287814914f61efc3e287c70fa2394c3b28bfd0ef2415c0d28127025a062c50a92250daf02a40c482fb1d420cbc0a682372425062e0a289ef11c6239c1198aff146e3be4750808b029a1b5a0a4c327028a27bc0a4895902e3075c1e9416b82923c5c4ac4149828a27bc0c482b7098e051c0a4888f23e21c3c77d82f905f6394c3b98a37035e03341338225210a28520a4c14513de058419388e523bd051647188e702e2256415b84c7135e3c4c53d850b0f7e1f1c5fe816b0fe61dec0cf81a314ea05140a480290316385a0b5c32702e225647898a7b135e04ac0b54a7582e225647898a7b135e1efc3e487c717fa1f143cd850b098e0adc3f9877b20c23b640d18491072e28dc2718317019a039420e8a749e2707448ff48e58256487a0b8c171135d1a9e7e187d683073b640918ee908f647647e480431de905c60b88a7b0f7e1f1c5fe850b11d223940a881cb1d6e48747618123026a068c01281870d4d05c60e6851709a2152c47488e5030505ae53c817102d529a60e591fe82e3017c52a87bf056e1f443bc9085229228520b5ca55135e1efc15b87c91df61ed425f817102d6124c80181230c5a48b477484cb1e2629a2916c9af14aa1efc3e48efb056e12fc0b8814713de1f443bc84f1065a0be487a522783a23aa2160c155058148967bc8a36a43f29e490bc1231a29481e17f8b00891b200c3928667091a3a827cdc18d1f35481617e90f69f730adc7dc50c5809e43128ffc0e3216547ee73c84b08dcb1b9482951f98a0e12128f9c60b0c2a2f1a8f5c1891d960cbc249876f0ee23abc5fe8f690d5947a63378fea9f9b3f345d951e3825611ca8efc1dd015d471e17f8f7aa363142c76c50b180a205240b64e15828e062417f8e14a10303bc2f990b09a43420469051ad8a1e04ac0d051ab8d96153a8d4c1d30dbd3c7678e812302d605b432a839ea343146c281407d80fa06028cec08103011ffe0a382b70ffd3f061af84ff09e2115c5489227023203048f98f5086bf13fc278845706be03142054f1b83123f0417c833c838705440e14e5583d60aaa2bcc5791e351ef67418e691caa15543de5199864a03bc36184fd0a0210bc25681c8a31741b412a81628ef71dec29a4e979cb6172474b8230a303039c1374eb59d6a3a9a8b8c1231d213bde1778ef6a2df39d4110516783d607a4174516382a20702579c52b15e544468ff85029a7316f488881f486cb08fc69c414f829e0d92838c4d11c0f075c8954d4392c20cba69ecd3d1c0e37343038dce9a7b37446eb86131bb5118669e907108c235b269ecd431aaa08e469e5161832a07028afc645245a45da6f2cde50caa3762115c02507e608aa746c02d167a3a346fe51598b02091c88551538f363abc7ec848f0d5544d6322817ea07f131c7d74fa3814e46aa78fc66703220c043b44e39a07e0cba507c3210c9e283a1c6c38d0ae91fc6225894c838707342688f1f007e070a372c41f0f89121625f86e51edd054e3b787f10fba3abc2428fa280eb054c03a8e389d4b191415b8ea49d8f3b1c893cb150f89414682886c2a2370adc79e47498dba1d22764c2ff16023b2287cc4a5092e060287ac15d1ebd10d621a83b91e8a1f123ddc3470f75209667f882519e543261838230a12b46042408ee9080a132c80b508b8b1a0db254bc5bd152d0f661ec839306b141e611985f096f72dec0f941f5847a07d20f2c62303c94086017902100c941be06a87030e9141ae0ae842120c714040e4505588b6133c2a4454d83ae15325d6c4d31cca009403a83b0830705440c18bad01f2413e0c981c09b2f114c6cb46a782a6072c06e81c08c670444237862302621a9c319412f822204ba820cc11072a372a1aac43706a93c9e21b8f26a07b04640ce50318bf6107a811c155204540ae28385090a1626aa811c1d51e61408689a81dea03f12fc831501d97fa1f1c29b45b1897e16c280cc4bf0f553fe60ea808302f51fde0e88e428aaf3a0c38b8b3d0aae07920bfc4bf0b6614c43fb8656807f060c0bf8059007e43fa7f9cff31b6218346d74ff38c22183c6fa431182a20c427f0c0511fbf00a4032420b8af2082c1ac877f0e753dae7a88e909e9b3dac7a6439f898a12440b3839e9eb313347ac45d18ba208c27d5d1171d623dba7cdc7c50eca0b0c13a82ae883f1e6c757841e9ee3131c15b865a99a3048c668433f861a0cfa7b5cf6b21ea090462e4f6b848e090c6244f4d9aaa30d487a4f498cda145c36286a09e8f0bc48454f458a4214248184f3b8a3619b434e4f2f864e0f4a210c64f0d85107e210841f091e3f326cbc0e51b2e) (ReplayFast.packedGroup 6 0x1a1e1a483308cff145c33686c511010cc631e8b6480d715b42b38605233602bc15d813d0046007c035819d066217ec33f911b0a4e0d342328b1f0a2e33b4281467f83ae05c4664887c8663222c8cf8171108d01ae057856d0ace1814293919b027a0d3423285170662140c0c3867f0cce3dbc2fd880303a23324343806b1a651a1e0e88d0880d714841a486930d1e2d5c5b2806b11a519fe8cd88db0b6619fc0e88d2e8cff236c2d9813d0876466c1a4867f0d261a3c5b2834903a22d5c5748d1a8cff1a1c6e643318662236c2d9867f0d061a0469e86878a8e341233fc86d069200540118f971bb2211c3438b6511e605040958caa86630bf47b785fb10161de40e88ced1a661a0c340867f1bb6378430a833099db37ec3418dd699bb19b43f54c5383a241da60acd831b4a08e46ef48ef9f562262136c32501c609b2476c4650696133457948eb8a3611ea460c4d315e502be057883120e223344608a6910f5230642b8fad223e234245ec1d12431041e3338f7e815f041c1c3919b015e0aec2b6801f01c60c7c1339173046102be43d80af22f62342057c87b02c202bc0b088a71d7e233245ccabd053a2d92453c52f03b9041e263816111722d244538a0f10f6077408348a7827a2d24466843d0ada159c46886050d9a199c2fd8f7f1bee202422b8edb077222f2447c32320d5220610387ea8fcf12d43f3486f90da23cc56088da90c339d45a7483985fa0cfa3f9caef11b501ae1de806b11ad0cfe33385fb0d5d04f619f8881027a23bc81387f28cb7062476a8f74867f06ac09e88ef0fe6149c28b866d0fd604f447782d10fe504f63f9813d10720cfc460886f0e1e196c440888f18a6218232dc7f30a2e2354453886f0e321fb409e8839067e23041a482b70c8a131c32d862d16ca3052437c7f30a2e0cfc4608eaf10de220446a8f6f114d23563398cdc90df394c09e8839067e23040a382ff1fa221823f9c7f311de04f441c833f118223b44308ea7238e1f144408eaf10de3d84453486f867e3dbc46047f391da04f441c833f118221bc4308ea70fe61f1c3e4849317fa1ed48a8864f19b20c8c2d990f511aa065c26588a71f7e23aa437c8ed110204f441c814710c21fce09e8839067e230415b834910de1fcc4758ce38246146c7844c1591d63efc430413d99c623b40eb833f027a0f4c440413d90c2338c47684d1027a23ac67688ef067e23040e68ea9114e3dbc4018bfd0a1e480460a413d99c623b40e6813c99db338c47684d115ed338e19f88c110c21efc3e28eaf1ef2229c7b7911f11dd33762968197161d0cfe81d88a7067e23b4430850b061e23bc3e78cdb11010cfe0ec8839114e2184179830f0d9623bc503888103a60cfa66dc1cf23fd3366296815d228d314e1a4812302562af447544f389f213cc2584c41897a3ef2619cc33188208f46294b2389e22c8a66ac51b1db9152628a854899a702c438d4ccd8a2e152265fc64f0d9932ce2de8ffe87370dcc1a883bd07363e7420e4c178cce2fa475890ca97cf17ec69949fd83c216843ec4929832a3fb2493c5fb22a51b9621e85fb0dc9207e2d98fae85d70bac40f49238cda305a40fcf131d7e207c19389cb124605c44984923903e3afc15b8bf51ef2280a2e0c6cb03a632ca175c5c105d60adc40fc34302c5206e17986bc85d70bac0b186cb03b633f2175cf1310360bac2e08f3d1ef226f465f89fc903b0dcc21d85fb217e3dfa40dcf1312c617043228f4f12ea3a8c0b186cb078d0bae1c382eb0c8a170478981db02c6446c7bc8085137a086417f85af0bb61fb48a84769900e3dfa2e0d0711042207447f83431e2624442e0892d0ed2249c678881a8ed341c428b83431e2623fc48885c1125a16cc26184c902c60bfc0c48f790c7a34544918edd0246199c2468f55162a457c1a7876917fa12440a5814d0f0e07940cf839d0eba00a489c481ba0e223fc1a18f1312221704496816305fe062449485111ef2345449181231e6612322e0c64502c60bfc0c4881b103e148c22f850f1ef2248c333848d1eaa1f045fe87670f22052c0a68ed9058a024c09685c117cd0d0e365830b03b60d0a665c63723d133262d98d2a83870c7c0e14cc183b205c265fc189071d32ce179833e996340ec0b14c9389fe1022648d2071d5528460a881cb1c11270607790b2891317ec7bf90d30912200a175d07105d51b7e17e8f3685d71b7c17583d313821b7c49382eb02c60adc7158ea914223cf44fe46df8a2e390a175c2eb099e1b7a175c92712f21b2c179830f05d60cfc50889fd140e2702616c1890fc9309e234908897cf1d241104be59da605b236cc66f0db2157a175c2eb1d6515e60178578942b18f479d48e388ae103a3f5c01f00460674587470983b63bca2bec50f0fd5106e21d841a82930fe46534067942a052403388e28447140c3368e3e82d7163480b413181221064837822282231ba403140678afa052411c8ce302d6052411c804f052e0a641468cdd19da324c66d81110caa339c1078be7198205a4015855700a61ba4384806702620e1c235925493df05a401580668afb28542be89ee94eb078c04880510d9d18ce28d84808afb15f40b5814904720a5c017857f05320a3466e8c9319da336c0b486328afb15f40a4823914ea2f9c1078ce694eb28544f7c14911c708e4659457d82d6))) (q (q (ReplayFast.packedGroup 6 0x159c30285fb03a2326a32ecf610fe512063cf880510390ed63f98cdb076911ee76e829d08f510e6149829509010b2e09582ca876b1fcc25f806b027a0d241a58f61113a208441482b70872197402f877b0a6a1f243ab862d106a22ac26583b508fe16bc90548359ec201ac44e8829097e0adc3bd85350f923bec3e38bfd10a63c840a1885310520c7c7af818707cd1d5e25f806b056e1dec29a87c90f6a14b41a58f71200619040ae875711563e54429477b8a16214a32ec853056e12fc1a4850b0f7e1dec3e4812302561ed477d88ab0ed6132c91890028873227441488a50b660adc21c90fd0f921ed425f865d0c8a283c45a482194d21fca33fc1510cfd205688f88b4901b447c36647f380d63de443b46d780ce33a230ec4bd10f90c462fd8fcc83a704ac2fd8cac8367031c2f78f46815f0c040d9406b80d604f405781d3087a0c44236c7c5222d0c467578167061e21b20e9c13d00d602bc25f818d0a1610f429987c50f8e3abc5fe816703a611b4285834907ce068c671831088db0c3c42343e78a163d6a188c30f11e5074e0359023027a01ac057850b097e10f429987c51d5e059c18788db015e04f428582bb00d612fc21e85330f921e2c2d98c4103a614bc22e851d233607541a4856d0ace18141888d2f1a562c1c67387eb0c161a0447241d380d6075409e80af0a1612fc21e85330f8a3abc0b38aef23362f040ea87f30d8e349a0b3c667200102be0b3813d00d602bc0ec83e70ada159c23686050d0e23cc36586450bf63d3c69981d3110911b603582bb0d910f9e343883a815f01ac09e861d031a0054235802307ce050403582bb027a15b42b386cb0d92181423686d7099e38748d48837015e21fa36bd19b0dae04ac4238b1f11dd1b5e6558cad0b6617ec46d446d85761b2400a846b0046050423683bd086e0d145a4886f108d1b2628b85270d92337230ec6cb0c3a217c5a483492336216c8768f8e8c3b38748cd885b21da10ec22c8df488db0d24286850f10be1b2c70e919b21da32ac2368dee87cf0764035416782ce01ac18783e711e212262668f0e87cf21a4287845f02ce06342b6806b027a14842b3860511f6199c2fd900110061e441de88e105e62d1c8cd90d91bad059e434856d00d604f400a80230ace20fc187860511f6199c32285fb200220140b3826d028223c409582f31945059e3c587b5098e04f4290919b21b2435446c8bc51f1219741b981670dc10d162908667091109b626581ef8a360d2460240af90be281c474406b80d602bc09e8465069609b40f7843d068a20542698af31f5621b21a2c13d015e01ac13681ef087a12fc13d8fab0f8a21b47298ecf141e212a0f7c18d0f7e142c3e38bfd034607bc7df81270a1606343df87c717fa068c0d2803102461f443bc87c50eca394c24283451f92211c4068085229247dc410815d0dae20620f7c50b090a11941a581ef07ce230447943e78a1612140f788f31076467c507888483df142c0c687bf0f8e2ff40d18123069207ba136c0af00d62d2409e8869031a0f9c47884cb1716115c47083bd0a221874476883f233e09b4444461d815e04f4290856d0ace181447d86cd0cce3dbc2fd880317a61e421f3c869031a148422f850f07ce23ec3338f6f2236200c41f8791168e0ef447043e790d218741f38af7107d11d60e581511e610f9e1a4834b056e3efc0958fb10e3a418402f8ffc84db193c66c41ef899623aa035c1ef1e2e02bc03581ef0a36466c1a4826d21b2435441f82b71b761174784883f056e048c8308773210a1e9444a426d827a12fc21e827b0f8e2ff4136812307ce46c440a43e78a360adc38391b110b509b628d83491e1107be035826d015e11d43368fa9106a435c22e8a6f233604f41a483e70b6637a46f986b90d6e379c17d81ef10fa220443f487da18e40bc7e341ef83de23c21f3c83521ae11748cd813d11b2235c46990530a0e0ef43e2879b200a421c248848f019a0f9c6d58df3203e1ae41948de687cf236446b90530f923bec3e387950a0e0f9c30a8dad0d721adc6d382fb110221f241ad0d708ba466c09e8df521b216cc46b88d320a6141c1de87c50f8e1f243cd87951df63fcc8029087092203346d7861507cf0f9c053810900be02043b58b1e88eb435c22e813d069215b42b386050d9a37dc6f585fb15d109b6035919b027a15b42b3847511ae16cc13686050d9a23bc479426d815e01ac28e847511e229ac41a852d11ae16cc15d8349002a0d34011801f00321aa43368b0f00d2061c3df850b0f8e1f2c5fe87e3034a09b4805483591e20aec44282fb1d8e23cc2958cdc88eb02bc035813d08ea236421e90530f8a3abc7b788db0f8e2ff442d8fbf223e20d223ac06b015e29bc09e84751116141c21c85330f8a1f2c3f18b571d5e3dbc09e84390a3a0aec1a4834d0b6609b42088409020247fa136c56d003e175c2f78bbb0c3608c413885f304da22625abc0af00d604f4445843914de14cc3e28eaf1ede147415d834d08ca008c00f886d033a129c85b488b80d621a223ac0af00d6466c23a90d9111615b42b3813d11f6181436688ef8bf637ea445c4a70a3a0aec33687eb0c9e220666c911f09a911d6287818d0a3a04f421c87bf0e361f1c0538bfd1a1e3efc2eb85ef08ea09c4477911f104119fe0e5901280d701ac29382bb0cfd) (ReplayFast.packedGroup 6 0x58c3a58a130672444c4778bd08e9708dc3a5911315cd1d2e11b808d0e5e39a45a78b088b7708dc0468b21174e23bc8894581843a029c12c82370b760cd42c045bb846e2cb45e891131d1e32ca2c1c2370b060aa458e91130e5e39a45d18cb30d162e622c1c1f5052a1b6c2c1821d17421d2c5c685bb0caa2e523a5c4631c5239bc1fb83a5173218545ca46db83ea1b6c5bc828d16351b6e5bc8237006607d40468291170a2e1c2c28dfd0e5e39a45a7869316fd160e0fa8583051a1b6c469821311d21d2c5be861716fd1d2e11b808d22261cbc39a8e690df61bc45a78237011a118c56f8bb9016e1e0c22091010e962a52474cb290c2e2c92469c03300622b3a36dc1f50b060a4414681eb05b20da446980310db62edc5be8655177d1b6e0f58369046e023423184a1092e186459391130e6a1bec05b83d507b61b6c5d748d395b2186456d46db8db6476c02183b68b07160c5c8861717311e0e1ed88d28b072e440fa81eb05b20da430c8b9483eb0b644748ad516d200c411b808d043a160c58c91130e6a1bec05982370062087404685831632444c39a86fb08c6128424b878303ea2db405b83d507ba2dc436d91db0026010c1b483b683eb1e0c10e808d046e160c0fa892d0b86164c17b85f0925b2c6469c8b7091df29ac39741f5963200c411b808d07aa0fdc5b881f50e6a1bec05b4783843a023411b8583163200c45b585871bfa1cbc39a86fb0f061bc44778b75016e0f7c34c8b7091df0d1c57a803100720f6c5b6810301f62a2455f8a75024a1b522c1c29916ce2dd42c18b6b0b7624b22c1c03108c638a473783d5070e02dc37c86ed0b062a243a5c1690001160e231910112590b664748237011a23bc16c828d16e61d2c59a42d991d22da44778295046e023410e846316722e745d089fd05b22e54546858322022e32477c237011a23bc595874b162123be11b803311de1cbc0f648ef846e02347418e6915ba23bc5a14a1382c60ce459649fd8caa2de2496c65516dd06fe0df81dc91df1c342aa8ffe91d309d4311c4a3094a0ac22ddc583094612944778b588b0723a40138237006a02342c18b7f07be32cc73a80b68b07009c10788e903ee27f411b8463094a125c2c1812308de05a40c0892c8b07009c2c781f713fa160c1a381e708ce119431185a30aea16ec5098ad1052e2ce2509c0531ffe1d1e32e874693fb029c275834f09ee104411b8463152a0f7c509846f14fe0a5c54648e9804e08dc1078583068e02340f38463094a125c1b481f714de188c091846f030224b40b488e915321d2e2d08aa315b9188e0138237011a188c14b8ae114fe0b645684623804e08dc0468b9d0b7e2b743a58a8714fe2a1414989fd0c462a22543c237011a0b6459c4a6f95162e0c16c8b3694d739a45a74027804e2c4c5a588f189461294477c28d056123b61c38e6e91d7010c36d43698b460da2105c39504151ae602982048b031ae417586cc86d3119c23285892089009e0138b3083e701440324027804e1cbc74181f30e1a08142d0805716a6099455d403789ee118c27589bf06d1009e01b802683e7128c25282b2806f16042c28b5116aa1a645a5402783e6009c0168037150e2b4c576846308d205dc0a048e9950a05a45684499892e126220cc08b00ae10640c787410e060352472cd9f189208fc6b648db91b6090412282371a7d236e46d8c39046a311246dc239048630ba46cc241048a2ca246bc14514a9234e1ee8bb0884b109c29484a1084a140a16cc5bf153639dc11042d785b20b5a460c11b0281054e17f81528627073c189420b805e082a41ac441106922d617d8ec68e6f00ec39b46d580521b52165c4b50595229e0d588a6914b12ec8f143d98afe0f6244cc24318692256120910a8fcf14243f3488b84722a5a440cb6100d521fe127922a8147028c8e643e18a1a0f8243ec51d166521be28e915a9077395473d483785ee338223bc51b08ed20d625c8cba86b712e41ad48218972419240ac437229920360278afc8fe712f492d479f80de3cfa3bdd18905651cde2c3873703bd1d5e024836f080a42b4446407f8422084c03f85b88d9343c4364860b0c1e34a2364cce90c0e339a35ac4fb0a024344137465d8e7a08122d8cdfd0aa244a2184c30901ca425a1dac6032331088e192860301de34848cc86b520a1074e2558df8827b12747ed406b9ef201ac1da88b50446074c09e856d0ace1b2c4578605097e10f42fd827b0f8a107c1858af8876b074c363822383a60ed40d5806b113a0f4c2d8852702e214fc41488530fd6198411186451c2916c61e981ab115e203445342238d8a22d20e9c06b10a601ac11188af03a60ed444e8171105206245a488a5071e3afc45a422380d6074c44e83b5035604f41e988a710a61efc3e28aa51029074e035865d03a6076c11141d380d61974452813d0876074c09183b5115e16c4429465d80d6214c5a483b503a6048c035813d115e10f42d841d380d60ed40e988af0cba12fc4298f0b0f8a394c0ea882910a60bcc78d465d80d615b409e8567061e22d43028be683a701ac0e98852844722948cd907c83a7007c01183b5035606740358349157a22ac293813d069a11942b3851703b21b24111882903a622d21dac82100d619744148853076a22bc34388ab025600540118141027a1fcc81388b50ada)) (q (ReplayFast.packedGroup 6 0x263246fc43d0ec3237c4d146e78ec2081c7bc89e714ca28943738a3914d2275251cc50b05fe054c903925f0f8a27fc29b91a3087a28e2532d11f1481294653a8f4c93cf0c2c1798e328dcf17cc2fd8a3b14710a2618a915d055602041448bed0dce4762052c0c1079a066c06c80a4840314c429b89e7087a3c1c4f840c981920802509c2f1142527ae217806a925716bc57547618ec2263481d8f610a5e07741e9896e91bf3c1c4d84761840e237c3b089eb146628943df87d10ef21f243da82b7115622a4260852f0a3a0c7c87a850114a220dc4954a518a3a2904826862d144a1b3484286a105ee27fa519c52f03ba0f4c4ea49eb9ec21d84297820703ba0bbc84891dd05de0c6475e85cf05be19cc326860300d621f220fc43d083d179e2f3822904b51d8646f84c1040e0c3c4f5815d061a3d8445488ab14823a9c3e287c91d5e1ed417986450ec20acc328886f0cc2140480081c901de28e24f5c30f0a3a130481d8a4113aa051c7538f7b0f561f143e482f9019a3abc3da82f30c8a2cec3b0826f04ce17cc16c8f7f0f4a198474b86a493570a5412b48df9276237c7b089578a5e07741e9891c91bf40ec49d48dd81823e62384c3f904b917060e7833a8613073c184420791ba29443848a330b8229e41038a772056121246ec8dd19b627aa46ec20714ee170453c870914663eb44d54709a07629445798f6113d5170650789eb15de0c3c52842078b8227ac46f8a510d9623744ab8147040e29e429185170e12076c82a8a711e3229942fd843b06e612cc32284810dc2137626f84dc8b832bdc46e8957056e17045284af7840e29e4322851715ed23761038a7903b223745284af79b2e1fdc5388a6515eb42f42404207861e19b43628a5115e6081c4f54af39356237c53b8aef14f23eb47bc8a3295df2bbc46f88a714ed2bbe88f895691bf237c75f8a7891bf3a8c46f48a782c20c9c45383d291bb23744ab8ea31e2627aa46fc95711bb0c9c46e817113d5237646e88df03852bb628b91aa89bb137480a4ae986020cfa573c5150fa92b8e84983c9001908fe11f8d75186608ec6a64ae19aae368c1208c6095bf118c85387b095a32b446a84adb83aa3b0a006c00d002e032a173c67305cd2b6611b8d7a95ab0e5434d4ad39b4a2a5654a8d8295a335e411a8d9a959f32dc667823519bd2b266c191b71b49109e1a5834d084e01aa55fcd9118a209146db47db850a1f6a55dc10304312ad604c8230955b0d3c8b54aa58b7e15d2551d13d126919be51f8aa3127516fe28d866f0c6a1a82098c5bf02612a0e07d826e9493004c01081411491007600e8a829547290455a89d4953314848d94a979b46318411b8d80952b08dc6314a8b96b62d3411b8aac91cb23945458a95046e317254acd7d1517091411c8c428023006c00880ca9513118c8d04a879c5e433a542c099154d236e0338cfa855f019c46d82af19d129be01e80ca91b7019c66b42af846a32f211ec8db047906060aa8181093a0aba478c11f03390d9611a8241188d091e5378d48847b23c411e824706c908f6618823d187d29fe008811f1d1529d607e821094df35c411d8c4e94d730ec6a482371a81285e050903c8d931814364464d8bfe193433c413d827a3c62509c673113f147444f407983aa01e40bd49fd87923ed2496d251106923c646d8d451ade08ec62548ef8c12184467448ed9e5e27d246cc8c105410b861709184847f30cc11f82471a75234e5b28eff1d211e0e7178d948e9715fc01a83588e73018c39c8a9a8e87156c89946db8a3a103a34dc0290e851a6628e840a8cef01ac77886048ceb114c749459b8cea19dc76090a08b07111477e87068b0307a4134446583ce166c7378fd30ae90cd630a8da484b316342c58edc82fb0774686406d80da05f2127c595214507d650b85fb143500e62c0803904b2093c19a869b08ca0bac0fa810321f2077419286cc83eb07d42c1869888cb07d42c184648d370bdc01c46998d32182c30b8bbc8d332f2c3088bb888cb2c243058b0a84b309642c181f5174e182c5d541f580721a4c1274039967207d401c88d30b021a6c0f6872f1d06160c701870d0b3e2f1a0fac1f5004e00e4232874b0b3a234c2c0869b03da1cbc741870d1671093e5d1803911a61a6c2c181f5004e1b6c5ea824f0d322f641779183013e2b242c28b7b16891b6e2c18bd50c162f4234dc0390d36160c476469b80721a6c58e45818072090446c85810d371a4c59640398d36160c5ce86db0072160c3058b5e8db700e42c181f5004e128425187828d3700e42c181f5004e128425182990d361b6c3c1c5ad0f051b6e5e18bcd0caa2dfa34dc0390b0647ca01cc8f1007211962c18b990c162e7201cc03903ea009c87983d50b9207a4233846508c62e8c1468299209639bc5718031176a2f6434d8b76807307d401390f307aa083c2c184630d261a2c59c8a8d15ae2e745d080291536014c39d87410efe1bc401c86da91db2cac3058b288e9707a423384650e9523a627b846309d638a473783a5081d1e0e0f4846708ca17242ca85748e9717247bb46db80ca23b45c645bba3a63c922c1c1f505b2009a2c0c24116390b6625184a504c20aca12cc4a3094a410a0fac1f505b2160c12c81eb06d20a34109425985b207d436d8583051a08dc046821d014e09642c085bb0652) (q (ReplayFast.packedGroup 6 0x47623c1c783033d29c60c6866705fa29c476c4a778a3a40d2538c12314e129960a88ffa91bf4694500866711be2aba52bc1f72292219403d88d894830bdc5654a3f8a3a3b92519c2ff23d5286e7b9829e8897112c72f4a0d832e0c6c82e49ff863e43d24fbc28d047927c617b82ea93ab1274257919c8c7718ec2f48f66938f18dc58b49ab858a08dc0d243299b860ca46dc407d827601f24afc44b1f9d25761388cde92af3254680846f1a1524ee33686c2923b3f6c2f28f2a8d831b0435f84af20c523162528dfe9187180c0358ec08fbb13c40e046e781ca2832356c0e51dc5152622c854886330c743628e1f235e3bda16cc2d920e20c62270c1cb2256126c761808102aa3adc90e81351f02009216cc4e1063206cc16c85111ef229a44fa911f13aa12144fb42d9811e0c6427081b31ef2447c16c81890f7e1f1c5fe921501021ab48a489fe8d5b45243ee42d9947e29f48d280810d5906ce2708319011e081c16c911f0d9a06cc53489f4836729f417f80810d5a28fc0d98315143209c46d446ad9e6e09c48a48a1889c3138418c808f0d5a278446288c303851ab6047831902e2138233fc2f10dcd13860478a5d05b2138452f84bf218e1f1475783190d5a284433f919714491ab60478a5d0d5a3de451248ed8b5e229e040821889c3447c18cc31911da13844538f791275229e4538f131239229e0c682fb1d7e257c32286df0cce12343e08271241e1d9c06682eb04ea0b148b9923905ee436c10e8e4f04d513867bc84e0910b486c84244e186323c4c4768319011e0adc75f84e113aa3a8c52044e197ea2bca18cc8ed09c20c647b0808f15d5220e0ee8f2e863313847b088ed056e023c4418ea70fa21de484284e103ba0f4c4e382f1212223b415b8ea70fa21de4842808f07a6271c17883191049220e4f884e1811e13844ae89571275138604788ed1356144415b84e10d9a220c75384430fa21de4842888513fe290432291bb203d221615b911b15ed220e51f911b14f9138650788ed114e023c0ee906909c2023c15b83d3146648144fb44e1811e077427088ed1356144483488a71d4e1f1c5fe92151d4e1f1c5fe866d011e0adc1e98a3321ee221444189c71db20be40918421235e21924d5c9ab05b227c67b088a686bf057487a80e314560d7c3eb49ab85b223b44ae8a3f223629f415b8bf5141e27d2476cf7911d923ce38787111d5e2ff47b4900091db023c51288ed011e289475f808f128e297c3228f4f1e262782476c08f118a230c4a38a5d05b2142c75387c50f8e3abc5fe8b0b02c623b452f8a650d5a059c17c8a5701ca07d2476c08f14ba0b644a38ea70f8e2ff45858163118a230c476832302ba3d7441b48ed811e477c4f048ab886e421a454c35f07e5229e0478a5d03ba23b2373c9ab1c3501e609d80788cdf2ff4585408f93ce023a2e0c2f322e9023e1a1808e868b0ef41a244e1831206344ea408fa0760bcc047830d0b81023e04788a7127626341878a410c8a2bf4103850908863a9c3e387950f8a3abc45588a913aa19bc0a3901905f2033413785f303ea1aac4ff84e1016238b2047c8a720d22bf4103808f218e1f14757830f0dce336c4b7408f914e023c1878a76811f229c18783271d4e1f147578afd040e1f1c5fe8b0b011e0bcc66d8a4906163a9c3e28eaf11e627dc33386450d5640042f9918113e123ce7d68147203223cc06681f584ce0aac8a4822705024272047ca1b011e3eb433386450d56271c4e081f49617063490a48a7914e28fa57ec34315f92c263068d9c95fb0f5416c8afd207628fa583cb4109012bf61798afd0d961af257ec3d505b22be4453c8a7061e29f2453ccdb114d237e13a920e914f25748bd89f48ec30c048be46e7a2ee26e216cc2070dce08043b0911f05b11d863b089991216229c50782d88ec30c3c16cc2d90ec229a44854761898226e4333876113320bf457e86af10123b6c3f988df04f52bf62f985fb147626c23b0ccdb05b326e44b783010ec2279c4cc8b15116a1dbc21e925f05b12be61858e328ec325bc180890b19ee2c5440487c515d21fcc3b048a7914e25ba16cc9b1234625fa100c2d914d20802320d08d1f86071a100c2070dce0b64320911f04012bbe27784fd081529e613181088403142c51c86ad0fba27dc4e3827105fa0cbc10087768fbb0bec0c6850b1f5a1f7492f8a1a947302048a446ad93c23eb452f46418dce0b643df87c717fa142c0c681a302462b6a100cedb04010b663208a0f0c821b9c16c8a3906423a9c3e887790f8a394c29781dd0d5a3b3c4418885056e42144e391f72292452c0ac80d921391ab61e989e08c8328e475387d10ef21f1475786e705b214bc1038aef0d5a0c7c0ae86cd14f2190415b908515ef36e417b8a1a94f3297c3338f7f200217cc51d8a568d5b27dc4f0866705fa20e453c86ae8c831f14757866705fa1ab43208f9a95e727dc88d89e095df3a9c3e28e531f5a3b3c52f4a3985b21b9c4abca39141e255a575c1dd1e5e247216cc2070dce0c3c53b830b1d4e1f1475787650982063415d8cdb15d627dc0a387ab019a1e9428e82ab1676099c1378e5b0b9e08c416c80a104ea08742818661058d2bae3338fad1efe400453cc5f3147627c253bc95f1f5a336c48e4a71a4220a8a532cc1714bd28e62858947090a257a373c6e71ef2) (ReplayFast.packedGroup 6 0xbac138925f1d9228cc5ed8ecb1f221dbc3b985fb025a049c248814d015202c475787b50f1603545f487010e0a198c3ac86ed0f4e09f40318755088e455c6c782c91b4d100e75f851713d241547bc881705d609c41b08327063205c416c850f031206ac5a58841108a24fc4a9925f1d963e443b887730922124c0a5814d015a02a45fe87b50f16100c76c86eb00c61d524f4cf79102e0bac13883191e5e0d84193817105b2143c0c481ab0d8a151c5a58841108a24fc92f8bdb1d963e443b88773019a1244249814b029a029c05680a917fa1ed43c584031db21bac031875512a6021408449ab9246392a40bc517102e1b1482a892322e5205e17b8361064e0c640b882d90f4a051491c8a57102e254a49ec36106323ce416c488d85fe0624333848d0dbe2ff43b389aa8fcb143c2888206863341c418c8f1306c20b647bc850f0fca0adc489818d0cce3dbc17e86df100609c45fe876705d63d5c16282f703ee3e8a3f2c3191e260d8416c8f791e7a244c095888d0fca48e417590850ee64184479c0851fe122361b082d906323c4c7bc8f3d122604ac2d9854310423e4c17589d10902468c4e947e5922e446c4e7438588760e1235fc7b509010e162d983848a87191478a8e4521090c6628b836105b20c642688f872206075c2a58ab90862114c0a28a6913d227cc2d983732412150a18cc319031a1afc1b082d9111a0adc7df87e517fa18b43b88f49210a27c2446c6bf0a2e1b1482a89231e2639046ec82f705d620661388db0902f18b43d743199e261afc28b86c520aa248c1b082d906320adc320862d1b8216cc77b89ce86332064489881706311afe789836105b2248415b888d13b23efc7d88bfd00be1dc48a486be911b0d8416c888d13d22bfc22d82b706c20b6409582eb210a1dc43b98e3520c2021455688a4911b190431682b7025616cc4108f93028a1dcc50986be8f3b236443246418a1e19023aac4b90b663b7c1ce472b887646f233ec5470761190609582b71d02124c7a9461f82a2187a31ccb470e51187e18f86408ab70bfc83f83551012124439581b0870b17ec30f87df0f363abc40e4361a0e21a1c31e8d15024604fc09c8385056e0d8488d8b491ef2156c43a86391dce274484f8a2b1ea21d543ce89d28c733de41c283612236144c26482b71692156c31e8edd139e16cc5a18773210a0bac3d291b886c30e1415b8d15024624f431c81450a220d840c68ed91e86221438e805f05d624ac5a14361870a0d842ad893d0c72051433e82b713b20624442923905d519f62ad893d0c720e1415b8d150246144c264863d1dba2d4c3b99085141918e62ad893d070a0adc68a81230c7a3b9c5a98773210a2cec175455b9a2a04fc31e86390ab50d861c282b71a2a04fc28984c90c7a3b7423185271e0a2244362867d028a223457f82eb06c222140c38e7e8cfb23cc78286c5070a0adc68a81230c7a3b9c5098b530cf90e167bc83851a2a048c28984c916822d5c594863d23723b725abc3850d52345409f863d0ab707442ad8a9296833de41c28d15024622f45948b3b85ee17bc22c80c708ed2ca6175827114661b7c48943859a2a048c28984c90c7a3b74789893d070a05142888f79169624fc76c8bfd0ee2497c506d1b905d50e16789893d12420624420884510863454091863d0d0e3b9c4a984c30b660e145a5893f0f4a0bac138925f229e3b2c3b787710ee6124c0a5814d0eca2ff43da819f1ed2195c04580ad05863df40f243859996345409f863d0992144c231852711222cec706819b07e619441c2907491e7144c264863d1dba345409f84630a4e065c339889105de23cc73f888d141a0d8249ecb41165123ce0cb8b3a8c731b145a086388f3b19141de85fb086e23cc86084911fb2405449e879c96ab0c541334b53898e3bec5a18f750b6627a25a8c7a11fb119f667a82ea884f109c5e745d58cfa175209ec6c502792a460168c028e970f7c3a548a58a1e22921ecc02f07b122562bd88949333023c4cc414980920522254c4c31e390b3e16f82ce829f12a40a746d98db21a7a246c30109190a6e548829b1dcd2d360cc909f04dd2d2e49f82fb12412d262638189231e0bfc31691711da12d1e3d08788873b16cc261839c96332c646ec4b459d3a3b425a1c7b520c2334432c4a158c2a376235fd08505d518e631e81a90a26132423185270cda28547a4863905ee17c48148e7f037a1afa5a0c6c50ffa18f450a83f716c92cee33984630a4e18f417788a11cda2d9233dce790cf52cde14782911d212cd612c85b885e30bc41754b3391ba0422598ce1315d12cb632783b496571b142a44b298c7a2d9468a813f0a2e1b1450a9055111904de0e581511d6e04da1b1c5290ca20d8a3c4c3bd0f1101b60a881cb1d6e01b24f5c34b069a27aa2cdc59b1e592c9e31e8864964b110c590d01d24292c7e17b8e0b11412c6e0af82b09633151c6e646c99476274a2adcb6508a6116c22c88d3111a329c2ad855d0d911e262198788962f2c5c46186788cf7065c18d867a92ef1924461467ba2ce25da1c6c67b07192c4e214806a962307a41334af7869e2bda587c49f03811f763ee854a873712dc219839a807f13440a881cd063e40448598e5501de01ac01f4afd80d6427a57bc3bb08112bce278850117ad286e50d82a095d710fc7c24acb8102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266c4b8922104e202048a489808ec33afc0ec898f12e21edc4cd41d98fe20c3c0ec898f0ec226ea3f8c1d912e11ede17d8ec48f331e6452a82fb146d1e7646b879913a20bf44ee479985fe0c045104773923245dc49b429985320a5c10440e1806227744e688790a22063415a89df198e03823b8c3d313990afe095850f17fa3db415f466f8062250c2888031128624cc05885df0c8a199c3cc89451b2e24548bb866f10051d565e489dc8e93145429186db12be0eec4a287b710124002273c45f114a2bdc27347058466386c35285d108c117660338d068a87337c6158241196d13768ef89e2894f11341e4924b0fa90d8623183d515ce43ec1c28944868b24b46ca42c38bf622aa15fc50f08be38d43c888a50776411a15ac437068909f62ec8a22836319142fd81b106e613720d8c6450a4616cc24083731a6900c613e803102c20c9c1648031056e0b0c3df87d10ef2421415a866d237e180c0358ccb058600c415b87bf0f923bec3da850b04fa058419382bf03ba06c443889c523fa47dc21e857703fe050c65a8cc322d238043238e8c85870ad4336827d0062058419382bf03ba129c0d882b7139222244438ccb237e47f42ff85fd210a1dc45fe82c313ae3efc58582d913da118c28d887d0bd20b8446d42c384fa00c40b08327057e0774177895c856b0ad416187bf0fa21de413e803102c20c9c15f81dd056e3ad419982f9055633f4412828d0d2632d41218cfa85870afc0d880311396446c7bc89bc856b09f40188161064e0afc0ee88a305690afe5078361064e09f44ff850109e20c7c36682bf0d421a74161887f0376099a1b0ca0f064e09f401889ff0a02061c18f815d1ec20adc1b08543223623dc47d86cd210a22143b88a7b17fa332c31d8fbf05b2198e31e846b14ed150e13e80311ec20d844ff8187063e0adc52188ad115e150c4428a2f06be28d2320cc511b2209046a5446b8ca20aca15ac03104fa0ad21b0c1b1006209f450e911b140106c617b827d0062058419381b103ba0adc67942b593f2446c4eb41b193fe13c418f815d0362193c1da82b506c106c617b832704fa00c44ff85010d9a06c457943199f160b62161c031056e33f215fc03103c718b431e82cb05b106c6791862d0c820b6209dc1f705ee1e72018c46b02761efc3e887790f8e2ff43e287651ca6142c18c866303121c140d88fad05f63d5c76c8ea11df20cbc018808b0246052c0a689d5155e09d416182bf0cd6078c11b8221112e1d220d8c3190276198c0c487bf0f8a394c3aa82ff0362050c0408539064e19143e487b5097e229c2d7865705b209f4366821120ae048c23789d5101a2abc1468dca8eab1c1409d87bf0cc61d543e887790632280c0aa90570246275415982f924bd198e18c875502761efc3e887790a16198c13e83270e0a1dcc24289bd01020844366925f04e20be46d287a7851a0aaa3b9c7050eaa04ec3df87d10ef21f1c5fe87c50eca142c331831913b2272c7ab8ed902aa048c4ea82b3155e0be413a832f046e0afa3acc3c9089a424c599475586320c54160c2c11caa194404082891c922e6c0354701899a2b2a09dc27d064e04ec35487550e021b344a7470184fa3de4382813b0e020c6404081550a721aa41938a011432237c58a850f13aa1c64900475586320204108828d052e2754557470594720c62380c13b0cc60c6413e8f7913ae06343338f6f05fa200c5fe8767058609d478b89f50a1e2abc79a89d48daf40f4281413b827611ae88f8318827704ec0c4831904fa0c9c47a88f901021b342358a7d1ef2143c8d29149143a09c47658bdb1f2230040a5814d011602b460c86d488d709f423591e08c3f0bdc345907323ad17564e3864d0a3a383444891af0baa475a09dc27d0cc60c6488f89f880fb054418f82b3093a01f472a86d70276187a36bc135050214f230fca9d0d4d04ee18f8151027604d4532861f1f861a9c25581772275198e5348318891b3bac739431984fa0c9c24681dd06323cbc48f850b090a3de44894319864e09f424681dd06320f4c48889210a56193c1908f79127609c44ae85fd19de2bc434a86930d060b8436b448d8632038c7b089ff063e099c494826e832b17f40ca823104cd111e33691e6863309f419383190d521b34223850b090a12340ee8f2f12a2244a246c319088e142c24289ff063e3d84071819503262c44414909d2291107e2fd841e888f09f4193844703ba3cbc48f444784fa20fc41e831f01c607d218cc31904fa0c9c22381dd06420bdc41244478632193c0ae832308070ad44ff8b2d09e20d860358836863309f4193884710860c64366892102ba27fc18f84f10a020bdc3bd86a2863309f419382c98356477a13ec93d06c20c9c18c817105b2143c0c4840305fe09f416482eb04e222347648bdb1f2217cc2fd80cd016224e43f889368593145c164905505ee09f418c840306c20c9c0b882d909721e948b991b914ae16bc6e5862d22be2a8a164c2f704fa0c64201864506c20c9c0b882d90a1e0b248dd87a524722a8c52b862d20910b2617b831905fe0d8416c850f0312199c2468bfd0ece3d5c1628a71014e0874345825a84fb0c641b0832702e20b6420182ff0a1e062457f82eb04e209f47648f9108a611642fd80b112a909f615d831908060bfc322836105b2143c0c4852f15fe) (ReplayFast.packedGroup 6 0x1be437a873d1cd235a40298a9b1bc607646c191050aaa08321e3cc111b4a377c1e38c63048a00a405983d5017a1bd437c873d1cd232cc6c1860b1bc6076613181d8878f377c6d283c70466305404c860b1bc6173c11882611ec90f1e60883db1b4a377c3058de31ad2014c1e38d8306520994644874711150ca66d28329067a058a1e3c0990b9e08c413083c70652058a1edc0c701650eb62d18e46843f30446d280b307aa3564016821f075a318c87188a31b9602f41fb86f90dea374c399873d1cd244342a885530c22378c49e8263191244a46b443ad9ab200b41ea83ff080a374c6e5858707260d643c286f311ed087e10f8dde83b3322402881d8843f35646d28243182200b472c872f1d061ae46b441d9840a35a2059cda5043e376405986191ba502ce10f8dd903b2221c2ca8da50e8a02cc0ec91071b9603fc631821f1bb208cc494421f83b2083c05941d99b4a02cc0ec8dd3043e318c87183ad1b9636f44e343ad9ab200cc1ed80bd06931be4399880c843f23d405941d99ab2369405980ff18c6438c01981d9075a24b46ec41d98166221c07f88e707ba372a0cdc02d167e2a42059cda50336374c4e3819b1ba6369444385591822087c0ec8c630336374c3ab8da50052221c0f38233049a02cc3a58d830dea372c0468e69069238a456e8de30b4616fc70547579ce6372c1ed8393133d066e60881d918c6087c443819b070e43cc5698896833730440ec8c630052066c10f4745a052257a059c233049a02cc0468d828337318c443819b0a5e43cc22e8d8315a6023405986f51cd22b746f1842310fd076610f8da5110e094c86e81d911f2374c2ac83b30eae38a41be87450b8a3c8a3a2c59503ce2a922acc2bd13d90766608819b11f207646e9421f9822356410f83870ab2318c87189af0e6a444a2accc11043e1d141c38d59112a37641d980490ab208cc7fa8ac88ab300b42ac8a90912b221c2c4891f070e356401681ed0ab31cd437885588e8b0e1c6d28d59005a221c3a28c6321c6236c6e583a51bb2225448c87350df225723a2cd59005a03d464481f30dd21bac74187310e8a253c6ec47459ab205243a28dcb0466077a10fc21f1ba6066c4568445033507660ec88ad8886267a10fc19b0a5e221c10f90e318c630446ac802d13ea07b210fcc11043e03d464488ad13d23762456c051043e372c6ac874508ba08cc128841503be360c39780912261221e6ef8da513aa221c4568c10910f10c44f88c631bbe369412289f9110e0e1c44bc9f313563222443c9f118c6377c44b888693f3318c0148ddf1b4a09146ac915913eb1cd437d8e63191227ce07d8d0c93e336946ef88f913a915660f9855893db18446f149e99ab23044016904103e61ba4741894e8e8b35646d28589029217c48148dcb0b92378c2c38d8315921d14887491f8466247a4ebcde3153635a24eac6171ba5271e30c8dd8935f00a437d895c935700a473191c103e5257637880b3000e0192494c95d1251257e3078de292bb00d44a8ce630df21cf44a7cf251ad124f68828d82911b378c4468d82925b225439a86fb1cc624a607c8c8892331bb447bc06500a635a23a5c3870e96377c01a8dd307b602f437c86f50f0239a41ac8553220a43cc6c1474b806a09141ef874b1cba02f246dcc63006a356487181df20421cd40038ac287bb318c01a8d5921c6077c39a86fb1cc632241ee80f91ba50f761ee80bc915b040c68648a398c600a46ac90e30b0e433405e48979ba600a40cd852f048a0f7c05e86f50dfe182c6f1845d082a108c64480510116035210fc593202d07661cb83931bb205ac6e5419b843e066c47c8dd3010a30440cd83871b4a087c0ec82bb0c2e18643088ddf1bb2378c2c49029046609441298d831ab200b444b8559991203cc686419b8336087c4d689a5088223e46e9421f8ab202146318c110052066c4d681d9043e228a2accc63033626b40ec89a5115a15644c090e31ce6372c1a88f05136d0f761ee83db1bbe239c6e548a39302177c56988a321c522b60cd89a518c626b40ec88ad1302177c6ef88f721ca162444248ad982200a410f419b91b6066c04288ac8337236c6d281d917462e9428b86730d420bac35185910be239fc2e4819b14de2a52456c8db115a318c47ac0fd1a1922b646d85599b4a0764456855891b7236c47a891918c5247e2f885c9159124666d2855911f3040468645599ba6186430886171bb2378c2ac8dde91eb076405388f50a2e19cc35086a305d6164447bce6715a523d66088029043e076246fc5170a9d236e28b9054915b0894053821f04aa00d48838dca9157083c3078dd8914743cc6ef489783e62b9482f421f84660aec1128d83011a087c73a80b2911b098c64448879ce6372a43fcc890f7a35a20ecc1d910fe0744686416582ca2672442d0411bb121fe0ec898f1a1a073c0e5899b121a3e8488d89ba907b299c536844114e5205e4c2883d120507660ec86bd02fa145c82a88171d7e21c43b0887f233e0e3e4c889871d4a13941c7487f9202241c4878905102a110448484531ba521c647e896512e6210c17e8667056e40fa421c5b312d1205e28b90551206259c4c28817107b45ec4ce48178a2e26ac4c9480d83be35623f8c9af06a2269a0ecc1d90f6f145c2a64761a38a2614180899c83b31d840ec898f1376)) (q (ReplayFast.packedGroup 6 0x1c4a05dc051026102460168397226e2a42044c1ab03b900ee01d80bb1ba6271c6d2403b8076162405d8dd30122369435e8c11011200c46b486111bc60f6c0b183dd00a60224018803b04e608343a8874d0aa215543998e69221e3ffc6ac825318c502ee0488da5182200ec6b48053024a376410a859f03c202ec87941e1811200c41e8820c824b30446b4805303c200ec12780911b4a1af4044803104ca378c2d08a9b041a1d0411986f107a2172404f85f104620ffc1fb83fb0ce6318c8718dcb043e1a8405483470dba018c14e812519490f4607a8a9484cb168c211826304ca19dc07a918a812302446ec8da5182232240288089006200ec6b4824f0c32167c3078dd3041a378c11980bb205102461e88da51912378c01d85891822014435e808900622e945d18d69031e18442d087411ba60834378870304661cdc04885c90be214741ff83ed18c609bc04586d505f20b5c06a80d31ef63a5c2fd866d14c1024601d8d830d1202441ff86d287a335a42d1803b0b8616246d28c11191201443a5834d0e8a07a43ab8575057a1b647078e2707a218123a2c5a30076170c6d280890062360c3ad82331592079c3a2475b841a155488a474b9b4a168c01d858918221d2c2dc4757811200c401d823304a20934106827318c635642a88acd0ea11d4e0a384c10f551b4e06a841508b90836369820c8e970e1c044803100760e9439b8dcb0dd21bac378802f1d061dfc3a9912904e61544119835907aa0af21edcda5007608cc131902907b62a5205dc3d507ee02ea39bc387074a07cc0178dca8d1302240188d83152a1a221fcc3f90e6d1d1e09c8e888e8b16543a285748dff1bfc43343d18c0601ac0f483d08cef170c0f385950ced1d168eb86d88e6f373460483951b891cd6531883c8e1b08dc62c46ff806223220abc157209d0d361a5834d16251bee16b826e8d732c745ac8241155500e601c8b58878f308462b846f18c10cd62f5891c843f00bc0148c56816b0774683403b9ad202d419a803b1bbe369463183c71912377c6d28263043d0f1e12280890062015c73e8272807736946ef8a15013236946ef860b0c2e378c6e985cf0d720f1c01d46b98466432419e43359b4a02240188ddf1b0630542de833518c602343ad43359b4a377c30b8dd30df61ae205acddf016a0cd46ec46fb9b4a02240188ddf1b0630542de9114816b02240188ddf1b4a1bec6318245016a1d4413940b5811200c46d28d691bbe1bec631824502c609741078c110c16378c2d18053016a392237dcda5011200c46ef860b0c2e378c6e985a30292372c01d820f182239241c386b9005e15fc0f986eb0de21dfc3a983590bbe09ca01dc14900751be6642823918f51a263de86888d7303d4644465d8aae49322bcc4f11925156627787e88aa713bc806444b89e240921fcc3f91b8e0e5c60343f987220e4c60543d184c2166a1a4ca3d13bd0ca629691fa839339e40e440bd8896126c1e840b9808e013c20840038172000c05e403980722aaa110cba1171a11bc56b420b870e0daa0b5c387072605ac6e4412f82d204ba0ecc1011a0d02ee1058dca816b0e1c3768fde816737946dc40899b4a02d46e989c70166083c04440b3816a374c6d289c71ab2076405d85c301662e8c5d285890b4608848718ac904c60fd42038e9b03d20b5c33986770d42389c70742219b4a02cc0ec80bb07aa08846c1832918c600cc05e86f90dea1ccc7348dfd0aa63ffa194c5a307aa10146e58737070e46d2110c0bb03b202cc1ea822118c600cc05e86f90e661cf41318c890b6235a2110cba3174a0fd42038e9b04a20b5c19440bb816a374c4f68da4816b07640448da501660f541fb83ff1b96318c01a834901762a541078dd91ad20fe46f182631912022c79291d3016902ee0ec80b307fe318c1fb8dcb006a0f542ac8d83011a02ec37c86f50e7a39a411085550e1a35a22acc08906920fe46f1820f1bb2076405983ff18c60fdc6e5803504c6254464443f9869202244558da48693076405983ff07ee372c871834907f2378c0ec80b307fe438c63183f71b9600d41ea8e630176322404683dc87f3076405983ff21c6318c1fb8dcb006a0f54406872f0e6a3a0c37d80bb000e44746b441d99b4a377c0ec8a1487bb098c6c143c78496098419441d98112083c0ec421f8c16378a0eccddf1b4a27546ef8d5903b2318c0198da50486396439787351cd21bec6598e630c1622320ecc0b307f200ee6e58d590076377c6d282431ad239643978e831cd2182c6f181d91b062d3c003912483b3098c8968c88811330440598da5043e0f1c0ec80891ba60f6c6318029152a0f546b480530c22378c1318c89011602d432e86f8811308cc2ca81e701660f541fb83ff1b96318c54a802f0b9202246f182631912014404580b50df21bd43c086ff0af237642d180d5082a098433b408981660ffc63183f71b9600bc1fd83d51ad2014c54d873b0e821b4437880b500c602248c186730d420a7465281691b71076605983c718220f74631802907aa02f437c873d0dea39a40ec8d83220a155459e8d6883b30f1c0598c1103b20f74631802907aa02f437c873d14f2275c60843dd982207646e980b307b70f542028dcb072600bc6b4805300ca1ba43758e830efe0d642a8820c83b302cc1ea83f707fe372c631802f017a) (ReplayFast.packedGroup 6 0x8ec20584171cde357a0f0c0e11c3a145483b81db03a2152424e80bd05de0bdc175849f120624140f0892304e216cc6d841e191fa240448791931e3d05c675189b8817b038422c87fd017a0b6475f82ef01c241dc0ed81d102e2069c02f821e82e3117c095850f006227344f2818d034605c438c40bd85de038417b82eb08b21ff40f0813108be3afc83b81d103b6259c0a385251c3a264c4c2854909661d844ce913f0c8a199c393872d0dc2202c1b986b3017a265a0f0c549093a125c83b81db0a2a387415b826503c23f6c7f485f305f219b40a3832d17f22fd43b7818709c6261c3cd87d50836262a0f0c2b703c1099683b81d10a2a38744b28f3d12e6210c4918818817b17cc05e423d811a45ba109c15d1ff5069e0c48147070905660188264824b396c12f8261085503863628f1301c200c4092836107ba23f2070c12506c21b2c0ac805f01c2240c4b384c70d2a1b144ce8d970fee265c178899281c33c4c36286cb024a27941b0838f05de273434982f702c6069c16c8d1502720a5c34a84c902b22f7c44086830a4e084c14d80e08427118c43c8163213a084c6ff8b35047a159417041a7831a117c287812b02e21c643d490cf034e22944ee80a7069e0e7622c840c82e3199c2918eaf0eda059c7bf83bb02e2277a1c7c6cb02b2017c48a86950d8a365c3fb894b128a250426182f18b6610ec5834143897604ac0b641258d8a050c0d5815900be0e74092838f04e20bc21cec361028606ac1ed41438d8a0d84365814305de205a0a1c6c503121b2c0d5836102b2017c29386930d061a5417782f70fd6058c1e9810301fa050c2638147070a0b6468a8123052e05b411e870f0e22396c7298bfd0db641ec90a87988287056436583d301fa151408182f702c60bbc34a869300be149c4a589330cde2c547aa8ccb07aa103c20687870286124427b8e5b07960d3c1ce823d0b4211921c2c4bb1f1604ac5f2436181020562193c8bb00622172158c9e1006225ba146c03112c907364ed803112d105c62f9867482df27748bd8a2082b31b1419386cb02b2267434a816f03ae05c20b7c2ef0399056619386cb06c205bc2a3853f03a21a4c36282ef05ee058c0ac82b113ca27744e6866716161c641088eaf051a3a745f442b1843e0b6414c8210843f15f417c87a7042105661778881070a21e44f289cd0a460634333821f042208647248297051a07f43288d150562422c58d815911ba10321c2c2f705de0e1416c844b1a290e160c4857d1f160be438c871d1ca61eb458188a5019a0d3c2048e5b04cd05be365836102de0c9c34982f702c60e1478983d313ba177c5f7844b852e08421c2cf03093a127c158828d04210d8678986c50d960c9c34786930d060bbc17b82eb070a151c0eb8915129624cc0c4823f0cde45dc3338f55162a200c24587190ece0b1427380a7046e112c3a483610aa1139e27381a4870b0e1433bc3d31229139e0cf850f09cd196e333864502ce1aac84089448aa3143c16c43018312273215fc55d215509f60468860847f24cc1808914839b205c789896682e313442a584311f0e114c4c981b1132d05be19382f302de1a5436282ef133a19140b8881712ce365c3fb899715ea264a0b8c1cd02e2259a0bdc29b132505be179832702f608fc0eb81d10d8a0bbc51489cd126606240a384c70aa20b6459b8d15024605bc768865b0e1e0be426c85111d5e3d2c3cc8f7f1fae09f211fc3270d2a1b141778e4314521dc450f86451b2e3c5435f8a2282f70bcc1938527057605ec2a385450a7e075c0e886930d061b1417b8163057e0b6468a82970cee0a6c56f823f1cb6285c54446779a2a2cdc33b84c70d1227944ed8667103e0be41474689898e3454091818d168919de4a58941122a199c18085558986207a15fc1d103ae063422f850f057e15542a8812b13ca068c29186670e323abc3b68167077638844ef4555897207440eb894b122a46442d78d92857f12e415f8551129646544a0417b85760bcc193852702f6118c264851323de486414c868f0d261a0c17b88d315be058c2ae82e1047d05ee17983d3064e0b6434986950d8a390c0bd8f13057f12e40c682bb122a27944ed812b0a461914333881f10423c543ce82bf0fdd05ee1e99103039a05ec4ee855513b516864a1829b1281155609188208aa3051c0c48ed6841b2c5438c820d0345087e14d82d90a1e087a273d21705b1108e5988a08843f087c7ad43ed84e223fa1e8c5fb12110a3e14782aa872f038c0824327864e0e1626881d720710c9e1f6832708463aa2193c39707da0f4434a86c5064e0adc0188d970fee0bdc17582710bbe0e1419989a7136a1dd43f1872a864f0adc193442383a20fb2193c031064e235c79e898887a31b149138031121e240417e83d087db1b141ed83dd85de0e3a1edc6c50062243c47e82ff07a20bbc48043d180623dbc405877924be0bdc47f439780620c9c36282ef05ee0bac1a3845507a647fc438438584e200c41958987070a262a195c2fd06550d1e01881d1068e0adc1388397056e00c43ff8f3d12c90e3e15b8031071e0e5e9178972871f0adc0188f3d1d4625921a3c031121e240413886de84cb269c79e898683c31d845fa838e839b07340f0421f8e3a1c843d684e6841b048c8ec41e189a240b2098c2d91331049626382b7028e))) (q (q (ReplayFast.packedGroup 6 0x141c7028e390f960be43f1815502b219b43278421225e17cc4008fbb130d0566177817b00623c5c4c684bf0a0e38e442991c5053101f60a2815523ee051478b817b05ee01f40ac835f006209c48fc897e82b3051478b817b00620cbc3bb8edb1c0a05644dc407d828a05ec01882fd052221b403e414582f600c417b82ef028a24044ba84c104e20adc0c083330a361ddc3838296828b02f4179817b028a0e3c0d58882828b05140bd82f7065e0cb415b81e0828b05140bd82fb06ca0e14199838f8eee3b6c0a2866d02f600c48df8603141e25b421e9116870b0bdc507803104e2258a1b2c2b70062283c47e414582f600c417b82ef028a24044ba8991098209c415b864503020ccc7f38777052f261c76d829b218e26220a2c17b05ee0d9414b814505fa25820acc17b05fa350a0a2ce0502f600c4177890f137213043f990c7056e056414d8144852f0a5c0f0911b06bd0d963e287d11d5e1de414b8f6f06bf00c41388982852f00c4197833305fa0adc487415385fe054a148c03105fa0bec4b9426582ba0c7c89741e180620fb20c0c0311202263415b87cc82f705ec88f82f3030205ec78b89990a0e0bbc4c2899d0f9e29a44b3417b83020bcc0bd899505de0bdc05e81e1133a283c1c741e18a12240c26084430a661f1472989851412259c4ff84f103c105ee0c082f3017a0e3c50782f3030226740c082f305de261413289670f9e2c5428387c513321fcc0bd426585de0bcc0c089850cce147417b80e303c2141c4cc829b13261fcc3e28eaf1efe080618f8ff683c32614071852d182e0be44ff86b504cd06060f0850b05e60bdc0b182ef030227340c48201164a2882100c2f305de0804132911f1451099617982ef03c227340c4850b04023c5c5128e050f8e2ff40d181230f921e2c3e28eaf0f3612d40aa8801143e11142d99135103a11bc5118b5d073108060f082f305de02f41b2418185e60bdc0b181e1031a099478b8181052e3eb4285829105b238143e287c70f92394c5fe878b1616068c09181550c9e20043dc8a4520860802148ca550522297a14bc9dd05620a462218cd28303099488f8180840316cc25a850b052105fe21e84b50b660dcc0bf4181831a142c1328f1707aa080470287c717fa068c09181a5014e1f243c587c51d5e394c25a81e105e60bbc05e86cd052e3eb40aa8801149a11142d9818105f20a467e88eb9092605fe1cc846f02fd060617981551002293466588cf11a214742358e0d241a296c7c4837300be0e640c0834f0522154c34e42978a1627943338c1720023dfc689834884cb078417982f702c602f40ee8265070a2c2c5fe87c71d4e19da132c51d07aa078405e82f303ba063428586771d4e1f1c3e48bfd04ca068c31e829b024618cc1a782c9082e276a0f0ca6905e60bbc1f381e1141e28a20f0c18d07ce142c17982f702c60a5c75387c717fa2c2c0d281a304ca029c1f38ea70246078431e8633069e146c20b87c883c3146c31e8ee9093a3a24231852d05e60bdc0b182ef149a22dc522866d064a3b340f0893b0d26434446189f70c910a5e071818d0a16252c3368325097e1efc3e287c70f921f2c3cd8bfd0f161f8c58581a51286029c28e8cf9052e25141af89410b660dcc1cc834f0ff217cc82886c109fe1a4c208435f905a20c41af4417888a3bec3c5858320650f9e17982ef07ce106c20b8a1e88370bbc1f382f30a1624cc3228ea70f923bec3c587c71c6a1f14260851f1fce44d422285b30c5a0e7c1c589ff02ba0c7c7fd82d909e20a3c854441785e60bbc44e889b13fe057418f8a2b032645b435343e7831a0bcc28582f702c60f9c25e85350f8a1f1c7578bfd1616068c091841704ca18f428d8ee9093a127c7fd44179286059c18f8945089a196a1f3c18d0a160bcc17b816307ce3a9c3e287c71d5e2ff458581a304ca048c31e851b1d123ba4522849b02ce1ab452343e78a1620c44168941182e1efc17c87c706be2ff458589428717117c09588a50f660e2c0b643dd90d200c446643dba34a0bf44f143c192e600c44f2438f8592259a1c2c2c913b90d960ee877086c300c44c84247848e0d94535434794762962174c9e3006225c2170c2b70655054e197876f02a6394c75784db09b22c32162c907120a3c1c484429980fa259214bc445087a2504788894484cb080411dc18d07cd087e07286ad095a071a0f0c5190c7d06a62c181691e1a05fa0b7cf2f132502f675f80bc825f0c5417440e1805604ba05ec21f006202f407082f30a2e0bbc17b82eb02de235c11d8a290a9a415452f818d129608fc526416f843e0bdc17582ef05e602f4070816f0162099416c87fd035204040f042658a2e41542a6866f016204ac3c185110062287c0c6917b056a07346cb8a4682df145c2a6803112863c4c0b741e1817a03840f0423f86a204ac54388a4847702f407087fd0352144c14c81030421087e17980e10f6e3c4c07082ef05ee0bac10f881712cd087e28b9055068e3cbc438416f82de235a0f0c7fd1a2a18f409f8b6518e2315465383c083b706444c240bd81c202f428a854c817b3afc07084590ffa15240f082d908be02f483b81db03a20bbc0188933122a143c17b82eb0936252c11f86670c8a062429280310ffa145470e8e370f822c5440180cd0e321d9c3c88dbf034a0b141dd8945014e) (ReplayFast.packedGroup 6 0x24c2054c07d0675024e03e87da801740ec0054079860e01f414f82e105360a1c14281fd059e427c037821904de099c2d18a0a80eb07ac0f3815880170c3c03a8093011e002c45888b300f20e1c0549023127d02a670287c91df61f1c71a8bfd0f8a394c0c484b502560b2c0a38b03235a02a4452407980fa023c70287c9146201e457c893e80f316cc165814d0ca63e4a005c9e7011e024c03a800b00f102a6317816d2162022c0548fe08017381403e87c717fa1aec3228e050f921ed43e38bfd096a23cc32b8fc51c0a1f1c71a87950f8a049409681270156208c4138eaf08de002c49c90ef1e0e13b41dd84fd07c21dca005c6310c5e191475784b508be147c2fd86e52002033c58081ad01a2199400587b306f21f62055c43d088624e47838936815300d437487170d9e09e408a4079811e024c03a86451c0a1f143e48efb0f8e38d4757879b1ca612d42858079029a44d42d984450622209c41188291272039c05483d708e6029c1a78a3f227902a631682ef00fa38143e4878b0f8e1e543e28eaf1ca6062425a81250062048c096812708de0a6c14f8399074239bc140849106ee017c0d787590ee60dd404580b110c61b747f74079861612d449a812b028e2c0c0b680cd00be1d7a03ac093024a2764092864510ee21d404784b50a1601f405481d500f202ac7fc8075026a00941cf8cc70f8a274c75785fb071e1ac2055c07903aa191443b8875139e14c43e287c70f921e6c7578e350f160c441a289d313a2147422683c9212626fc46e813515b502a632281251226381409582cb029a1f143e387cb0c5a18bc31889cf1d5e2ff471a87e3010a229405485f30bf6274c1859180815304942858f7f09ca198433281a1006a02a422180b107be26f4495861a815321dc439887513a21eec2ce817a8127279c11d808f20b20bbc047807d01523eb404988451082211c70287c71c6a2ff43e2879b031a12d422f850b1f8a0694053830b01922564055817f067a256c21a866b0cd21df4068838b06f217e47ec433d908e039c0fa417f86ae18c423840c9999601f42f785e70192097412d8203044e15d43fd846a8153023c70287c717fa3eb40c6850b126248540d28959014e1474185833d0152256c78380e7147e0f242268109008626fa054ce050f8e2ff4498921512b2147428581a50152029c7e28845108210f40bf895308ae2e445c98d9b046e09146bc8dcf0d023a5a0bfc43d1c0a1f2c3f187c90f161f143cd8e53096a142c2d9837302fe31041cc84930c8e190c1a78353035e1fe402885f7071508ee0c6808f024a08ec60989208477063428586670a3e023c22f8e050f8a1db41dd87c90f161ed43e38e3517fa3abc092823b0cce19140b38f7f123617cc8778a3b01ce245c3b98d1923aa3c521cfc5330a6210f44e78cc713a50e3e17c8e328717049c41940c980fa032210fce71043d0e160f581e705310d960128e651f010496534812486470eec34c41e3888610f44aa412582ba04940f183230c9e100a0f1c15d024a336c03e852f00621b3418f89ff06ca2c8c0f1883104190dd62858f8d06a210fc3f3837506ee049c1f1862f0c62224a092cf79141e04921b2c4f11e0104962978cdb0d9a01f4686807d19b614bc366803b0062058c07b810301fa021403d8dd315a6044c0f4812506650d7e21b8926868f02f458c433f817a4552199c34d216904ce03e813285ef01f454042ef80fa2922170c07d22c90ac604782b0855301f445042a780fa3af2151c07d1e450a8603e82a6853f01f4151429b80fa0aa214cc07d05410a5e03e829e852302f47a4428f80fa2a82132c07d09d108fe2c08b4c841b39543bd41e180fa470a0dbc01b14fd060603e887c82f701f4437415980fa286a0a6cea70f923bec3c587b50f8e38d43e284c10a3e11142d98f15073e0e2a0a5c0ef00d63f0a056c26f1fda099a049c43d0886256c8d1895880fb052c88f82f3017a01f4049899b05ee260413882ef131e24340568a0f0297024c03e80bd137602f4179807d0126266c177898f05ee2604138814b244225c20a5ca69017a0bcc03e809313360bbc4c782f713020b8448640ad960a25c2049c159223e056404984d3017a01f417982ef0062289c5308f1714ba143c0c68475010608344f1409380620bcc05e807d149605ec4f182f3006201f405e81591e2e297425b82ef144e298433385230a1e117c0c682f702c6231c46586450b663c7c8bb8f55162a1f048af88030296053438c81e50f2206943ae8093015a1b720bdc2f3017a01f40ac86ff07ba13820acc0bd00fa0bcc01884dd141e02f4179807d006225241778a2705ee058c530866702b2294c58587191ca63abc50489e302f6292c07181b71efd05ee17982f70062058c177807d017a289c585871f0f2e177c0588949031a08fc2208a5d07ca18f41a7863319aa1274132415985e60bbc03e80bd0062289c5308667129206340ac81dd02f60a6c7888a5d14b23e2c2fd87191d5e3dfa0bdc0bd05e605640ee852d00fa1bfc1ee86cd199627fc0ae831f09f6140431d8663017a0bcc03e8031149616cc4a48a5d09aa04ac2d2828f1955056601882f300fa02f4530894905de289c8ff89e307b62824396880b0cce1abc19f85f3068d051625a84c1121501f60a28f1702f600c417b82ef00fa25d44c68271097e)) (q (ReplayFast.packedGroup 6 0x32600580c882ff002c0bf40ed801603b203cc00b00f10d96005836487cb002c25341c9801607221f1c00b0ba90f86005861e8513002c14443df801613821c6c00b07190f760058b1e847f002c11f406d801601b209bc00b026d070e00581c2866b002c19a43db801622a21cfc00b11b90e3e005859a841b002c10643778016427206dc00b01b50dd60058fc086af002c8eb4353801639e20a7c00b029d0c4e0058312869b002c5d6434b80163daa0c0c00b03010d1600591ae867b002c41b432d801633c2194c00b2451078600581e08623002c8c4430f80164502184c00b0ff50c1e00590068607002c87f42f580160fca0e2c00b03890bbe005904a85db002c7db42eb80163d42173c00b1e550b1e005883a8503002c3eb42798016383213ac00b1c1509be0058574804b002c012426d895a127c7e54225844a058a12bc9dd006225aa089c113149610ec52c41ef98e231942378c22829700c442840b185da058a055c031109101ae0cb82e680d300c4435402383d2079c1f4906d02c5007e12b846102c5006600585c30b523edc2ba86270d410056277909880170054055800b002a220400c88af1d5a07ba00cc01511020064444800b061e23ec8bd8f17107d006614080158016006400a803110f6049434383dc802b0064005851b00d60d2c42b884b11aa214c3568d97002a217c1ee885b228a1f147578f6f029621b200cc1ab0ace158400a83d3110216e445381dc802b09b4005c0190062220413c827500160f7443d88d11f5a3de444e400b8032220400a80230ae607d40b1800b04de01ac2b685670ac2113422888e10be243742dc90d90bbe02c46344019910209e413a80150046007c00c886d00d2212c43485070f9e3de4429427984f20a060fa806b002a15b4011834b003e158400c86ad061243742f88aa7043909e603582791b2e0f7213cc275002a008c00f8019024a21b40348507024a215c2428f6110a5052e2b885730ac2230c00a80230ae6052c4f542758cda479c035426f84560d3212dc2790e49087603e819f91ca096c0b1419584a23fd20b1c2eb032a00c40b18cdb033e0654018816301562724500807d0062058c1878a1d22f624bc0188af902c5067e0ca80311961065610e826f032a258c17582c8832b3d841378163033e0be44ba82fd1306038c4ff8195111d09be0558343130108760cf82f9043a058c0558981017a38ca10ec21d1306067c17f82fd12c628444ba421d843a3e944b1421d833e0c3c0b1884f109a0bec1448974833f0874055819f043b0bac4c0419f843a058c13788ff02aa020429c819f0a0e12148fb898284df09bc29781610592258c21e8443088a25f44bd8f1112f109be0b1826f098209ec3e88779056e0cb2137c26f1306447c47f426f84de258c13a8a6911fd09d6260827b0f8a3abc7b08e3712e909be0b188b5043b3de44ba4203845a19ea0cfc08f02c600c44bf417b8bbe03aa0b3cc7f1906195464340eb94a600c44d640ad806226a2055c2f30d7a170417980ad001612240558cdb061e3de419b82ab0826059c075851b0a1627643df818d0c7a28b43e3416784ea146c28580eb02ce063433387bf0f8a1f1c3b28bfd058e06940d1821d014e048c83682951dd1059e4898ea70f8a1f1c7578bfd02ce067c7b480b11efe40044e885f30d91059e28d8c1c81d7146c28581890f7e1f1c5fe8fc5034a048c0538ee90d160a547a640ad9ef20c3c075899119b625cc0c889e7121e051c0b3918d0b6a02b406680e7035e26d4729843d08d902b6185826f04ce02b42e78cc70c09059e0558f79061e336c07589e705e60c2c4b9890f028e26440c889a70b661fcc3e287cb1ca61f8c0d780cd04de099c05685f301323eec1018899048a0eb462d40eb93ce03ac7bc8cdb12ca21444298901028e0c2c0b3808f0a0e38143e4878b1df6332c0bd805f010a261c22285b31a5a44d20bdc30b05560a04108821903fa08ac1378267075a173c82541678826130428d81670f923bec31e8ee902463e9c82d416790a2214c3f990c7130e33c44c440eb93ce336c33380eb11fa191466d830b02ce432c3e28eaf0d5640042f9918112d9059e18584131caa0aac66d884b097e1414284850712d6023c6788969108611143f987c90f6a1e2c77d812d0cae084402f84a881d745ec3e78b150a121f1488b87f302f502ae66d830f1ef207d418584131e1e02ac4c1897512c645ec47f40ab83ea336c18584131e1e0aac1878f790016142c28d80ab05de03ac0b389ca85df146c28589bd02cf18f4774812320b604d602f813481d7142c33387cf0f7e1f1475781671efe27142f9852904de09a40758e5b0ba223c454440ad83ea02b2054c30d01510b862e7826e859f146c231906d08c22a7c060868b0d020fd436b9094815702ac488412d852a04b20fac2f5061645d48a4923922e6395407b919b03e90b2e3458298858b03cc13342799c6a2ff48d68303114908ee21b835f0bf61f7c30d422b81ce2bf20a1c14320f5080e2228ab683ab3edc85d41ad85020aaa0d4c6131b39068614d811b0531050e0a387271df6050a0bfc4f91f6e16ac194417b887a0b120acc3f70e11053600f8017001e006c16f822a826b13040a38d11213504b6149848d08fd049e22285b30e0e12fc0d44115848a366a064c25d04b6080c2e640ab9386) (ReplayFast.packedGroup 6 0x7d402c90f305e60abc2a140a99af21c346cd4059868602a40fa84ef091a122c17982af04aa2b4c2ca86910d021a2c13784dd0b8e279c1a0851f084a016228fc25503ea4314027804b078e023a212c2f304aa147c212847b823e046414f442585e609540fa8425011e05041e34425884a11ea28fd10709ef329c10c44258936132c22e80db085d0d060fa82af05e62a2c246848b09de09542ca826f0b8e39fc5448469011e38a47c183c680b3123424584ef04aa165413785c709ba042c0878059008202141248341084a1cd2124c2f5013a0c0c124819c86832e4c5c88e7e855f147c07e80ff05e6340c04281f50a3e00f407e80ff15da007417980110e6a0abc29484a109ee0d0228fc1f50422011c28f859503e2137413543d187a2243a157c43106ee2b1c0608734854f0abc34582a6859f1a4473f90790d023a1a153c29b13ce0bcc12a804511b207d42108a9f055e0a9c16784f78d221a0429a42af83ea0abc00f406780ce3262274c4d50a05017625284a108d2017212dc18904b641ea26bc0a3215e007a25fc5c920f111b625e8aea879715741e5400b83d2002a20bc0df04cd080e0f48202817b02f420b4255a0da0952219c1eb0c5209ba0dbc469036d08c61a88230836b18e40da425d9e9a0972206ca47006226821efc02716b208e45cc439782820a821b2c2d91319017602e8024865b08cc242855d15650c9658e8b9904862d6213ecc0d17f6090c5f84249823e0a7a11ec4650819080e2d18202846310cc6f541fb967e37f20e4c3fb1c790716173867882ff110c21e80ad02fd044e08980310ad905fe221843d149d03a6018890e81731304718408d8b9e08c2035ca270062263a00cc3531f02009200ac07d00060c940718e1103ce14743368019018e11b423281f903f6067c46182270c6a0ddc0e48353004a0d9427f8e2300290066001866d0a3a17fc0f38019068a1a9200cc1e704f2119c001866d0a3a0c9407181e70a5a0f8c2728266802b000c19280e303ce02e4204841102020712001c01518a601ac00a824909d2031c2328019006214741ea808d01d205fc6278db304fa000a0bfc031047a31b4001817f0de908f630585bd0c2a0cb4637823d00050cb6071832d18d632340018e7511150cb6071852d11d2083c2d18267072e06f471f40e99ae2362430b86150c1636146c38d8b08ae0eb2046c0c70a5a0f5420884f709fe0cb40468d711b1218543058d870b96362a046c03100061bd4734808d01d22d3c6f8432d89fe13dc6278c6d0c2a182c63585cb18dd03a600186f50dfa1b8c074817f81c635ac3de8c8e81d315fc2f0406b803209c400a807d1b49006603e8015003200ec10780b28033006466d8015133601f414e863d05b2266c0f38ca502560f7c4a4401999b604944ce82490a3a005400c807d0cc2199c3508985052a01aa00cccdb024a092428e801503ce07f40ff832d089a03944a683c90d5a424c24d84ab003203a40bf40198d5a126c1e48eed089a424c03e81e7018200641cf85611cdd0cb625f899d02ca265c7bf843d100e20243d08edb20a614cc4cc84d7065a2ecc4c940198a3a079c22680e5129a0f24356909313fa006424d817f82fe159a124c07d049214044ff4249802a1474124852d0d461a8414a8573174613922b9c1970636420a124c01508ca092459189fe802b336c00a4571934e17ec4d0456d8ada26cc21d89a48adb111421e89a084f71884875827a802b147400a87f70d9900562b680150d9914f61a981c0802b14740e884590a96127c75b80150d0214f43cf85668a7b127c27f900e802b074422c851d0a96127c05e81e7081a102400a841709fe0a7414a81c10a7a03741cf456d9cde22f436643cb8aca0f2c18345678a5a309c0f38025073e013c205456183ce0bac096853c88e33a54238423384662ad20b1c233150905660ac8162829b05340b141f583ea058a1c4c38902c50af611982bc8abf08cc56f43e187c2058a09dc13b02c50f761ee81628aa32c9c0b142f785ee058a2a4ca4102c50cd619a81628a7319fc0b1453584661ec228fc2330f1d00461198010803b08cc00e44f984662b8a006c233001913be119874289d3468c0b141b7846606da273c86502c513961198e9689c708cc8c144e19e8e058a106c20d02c51376119902889b33e7c0b144d58466174219ec33d02c512ee7128162896f1e940b144a9a292058a253cfe502c507860f08162892745cc0b1448d8466157a245c233230d0c461888162861f0c3c0b1448984661bda242c2331cb509d613a816288ff17940b1425384a6058a0fcc1f902c5092e125816284a309440b1424d849a058a124c24902c508a61148162844f089c0b141f783ee058a065c233019508c6119823084bb09740b144758bda058a239c5eb02c507ee0fd816284ab09540b140bf817e058a061c0c302c511b644f816288cb17bc0b141d583aa058a182c22b04d5031e0638162819303240b142a7860a0a9a225c29505260f1a21fcaff02c5100e0fa816308fe100a21ad161004910860138b59046a2c7220dc7050132007a20bc5170d490f1e54b8863078e08dc64e846f1aed100e04783f390c60f1c1228ca11b9211bc6ee43ed83ea0f9c0b143e99b9e35441218d9a87cf341c65b824319bd0abe19c82ae8407173c137400b8016080a0eac00b03a9)))) (q (q (q (ReplayFast.packedGroup 6 0xa820f5c4d10992230205ac8c30169076603e801e831f01f4681417596ca1b320b5c5610111057e03e84610111047e362854e822f07ac150411180fa378a06ac07d15f5034e3098004816b0b9c49d408980fa119400f40738c7a0502032c1170282053c0ba821680c70b6c153405786420c22016c27700e500ae03e85170565001603e80051bb6367c015825d0c2207646e7402b80fa359c03e82e5190a015c6cf80051bb6063c3a086f10e061844141807d1b9e083c0ec807d181a0b946428c5d020a022c36a80d5067e034c0b08088800b01f46b3807d1a0e01f41728c8500ae448c03e80b50056040412e8c5d0206303401485a305ca321402b80631b6e05a40028ca0805701f405a82e500560424107825c805701f46e780b505ca321421280fd181a044406380c3017e047c0168d550496163c6be87bd0dd207cc017802b1b9232842538e8505d6057c32f402d80ae00b403286e90dd63a0c39885b0823f01f40b5411180fa373c088807d01fa30346aa802d016a168c1728c8500ae081408f44098b1610ca102c07d070e0e4c7268dc8822301f46cf80fd181a035405a85a305ca3214212858f1b6e09c46ef8409000a32840b48111052a1b340f2c2ed0179001603e858f05ca321402b829d052637746da82050e761d0473086f103ca001487381f2881301f46068425225a1cfc3b182b902d2328414e829312ed02d603e8d0700fa375405a8c0d1b3e040c20440b580fa367c1728c851e4a1d0438186f100ae017c683841b18ba042412e808b1fc22b5436a80d3070e37240b081ab1ce6116405a441b80fa1122204c6191b9d0b9603e840905c9014e029873885cb01f417280f3033e373c6cf82630ae51056018899e881303ec68342e580fa341a05ac07d016a035617286c708120b942e0833701aa03cc07e821103e2099a06ac07d01a9102603e840901ab0b946cf85c1066e31740cf80d51bb618445418dce81ab01f46cf82630b9e32146b3808b00ae44b43a0870301aa105430285a31baa186455d8dce881301f46cf85c10812376c308841a881301f46cf85c108123754224c619083704046e7440985ca170419b85a3081218142e782c4881301f42d181f508120ff42248e0f075a106a204c5a30a3a0f242e084090b1a03cc4fd85b88ae718446ed42c780fa0b1c6ee456d80fa438a1fcc07d07f1159e03e8099012e2a7c2108e868ac301f4564446780fa119c21081e90b9209ba182c569008a0c122aec2651511155e03e8ba28a8701f45c8452d80fa374a21cc1010871147e03e86f918f913d603e8d0489d301f42ec443980fa2b3a203c07d18290f9e03e83e6807701f401d430d80fa0c321f6c26304c2071a0fdc03303f50f3600181dc8627366c5848da0861b0c6c6d2430b8466097216ec2d709d10b4e3038da0858f368c1228c6081bb083c1634095812a03740124111994236d46b38c0d0aae00ac0298110858f36346c88d61193e19745fd41a9858e185c0d442c79b9a18546cd42839b3e37543078dda84d31a04345829f04920f34175424798b62b646ce418b84d208dc3078d7e8303101c2028edd09361ab208fd12300c902760c58cde811f341c66f8245185501e671484551cdd0166047811f0236027402381eb012e140402c868b0526060403c819c83030c4c001408f813a07d408d80590d160a4c2039095080a165403e828f011e0884167409da0761a440fa809d0616016434081eb0bc60604235828f094a139204ec1f5061601f408d80590d16009c54585e30d021a442ca851f048e39b408f8283058e0274133424783ea0b4c123808e85a7146421c411b80fa046c179811b0d1601f453a83ec854f3a6c16e8e86823717040e782d302360a9c18681f505b6016428c846300fa10141f88b2f06771a04281430d85a6046c02c85191dba170419b841285a7046c03e82d309ea0cec558830d054d13d616981f509ab01f42a142d393ce046c0fa84d505a60a6a26ac1cf054d0b6e28084f509f613c416d84e48947026449242d3a1be09fc271411b80fa007c08d82d300fa0cec52881f4823701f400f825d053607d404c808d03d6046c022822b17010f361e68a88891b1e1437980008603240c092894883b7076c0c6830083b7076c4b3448b92ee0712225c2e90886095a18dc31b00fa318a18dc24505cb01f46ef400b80fa065c18d809300160b92184c30917c10e5e1358e7104cd008612f82631275004e0f5801300420e5a213c5850b0e37b2212c1e703d2007a1efd1cf0a050ea64ca8437132d0d0e4a2843712850d06665827485e71a2c12e42b38d8a45fa06dc0db084d08be33984d4838b07a411781c482c7173c2e1801e80ef064433383a922ed01ce0398024807301f401c82f308c60d0471440398c46118c179829300ee0dbc01c407788d2188c13f82f3009e128c25288e90686092c0b1807704be0aca1a1c3df03ed0d06250849708ae469a179c2f30526188a179c03900fa0bcc0808afa807301f401c433988b60772013c027155608dc5ac42f38942125c1d8820f075d0abe04789470062242a123c07d0896095202cc1f505e60d0402c82af048e0cdc569426998b6183c62f424783ea0d0412384dd04d1091e2ca834100b20abc0fa82550672091a1a0c2f30b920abc0fa90f320f216242c881f515c2438432a864080b3) (ReplayFast.packedGroup 6 0x4dc0518031204e269a051c01f026e00c41448403042e161c293851710b2261c0b7866705fa3dbc0e688031b2e1e5420680ed1346070c48282b7065612dc0fb899f086e3c9c1de850d1532033426c818702ae028c0e0849f094a056c78c8503061e1a041c440ed803e1aa409b8031042e0a242c3816f039a365c2b88403130e3dbc40387e305fa216454992190c7a3454218899f11a604e409f91d108e603b41c48623017e14f20e1c2170b0e04dc01888590385141e21e88391d623f72201c01f051204dc75481cd05fe0c542014289826e141c00f8137006207440eb81cd1d46241210bc1370a5e141a076c0cd01da3c9c20641378c0e007c4c982170512276c9138a1f031a07447158a4d1b2e103445b9103026e29143f282b48513085c66085ac842f007c2cc85871326085c0e688b70c6a29347d68289143d18d688f85988c0f007c2d689db0b32074400f85ad23fe276a2d6c01f0b5a3de450f45ad803e16644a0917b1d7e29322ccc01f042e477c0e643d3803e0f4a283c5990062161c2838f79130d141e01882fd182e141c78b89a28b33007c2d68031130e0b242cc45ad806224142c38f6f1f5620143da86451f7218648a845999ec207322c3c01f149600c44d2441f806210344d285870f8a107c50789a68b0f00c44d28113222d107e0188eaf083e20e40668317130d103600f840c8aaf1b1466644f99d36040488c44af86660a0c1c985aa882b00f4020825c842f007c10b417d803e05f2207c01f132a049407543e3803e1ee422184450829044e00f8112805b007c01682c885e7007c303402d810200ea005c00b05e615b2005c00b005a12ba169c01f03ba02720fec33f05a6312a016c00b0d1a007c005863d03fa1664011868b0d9a0f8c2428411081e0db41d283a70431002e00f81fd04ca187c186851d0d0a00ec2ab84e5003e008c005822d005a05f2257c68b0439006600f81e703d200620afc15f09f10c4e25684af0b5903860708586803f40ec00f407d80fa0c4a0d4c07d03510c2e03e830a831701f40c540dd80fa0372169c07d05a5027603e809c811f01f4047417d80fa05f2013c07d004d091e03e8246884b01f4212432580fa0c92054c07d01510f7e03e83de85e701f4179463380fa2a2a0b1c07d02c518c603e917e89af01f426b427d80fa09f2210c07d08410f1e03e83c68c5f01f444243e980fa0fa21f9c07d07e518a603e9082804701f4011416780fa059a0eac07d03a9032603e80c882b301f40ac414d80fa0532059c07d0165189e03e86b88c4b01f44ab422180fa0882311c07d1f65187e03e8ad28c3701f455f45bf80fa16fa309c07d11b1181e03e90908c0b01f456844d980fa136212ec07d04b911de03e847685c701f417145f980fa209216fc07d05bd17de03e8b2e8be301f454f45ef80fa18922f6c07d21c117ae03e8d528bcf01f485c45e580fa30f22f0c07d1555176603e8b388bab01f462d45d180fa2e5a2e6c07d1729172e03e8d648b8701f435045c180fa2e3a2dec07d18ad16c603e8d768b5701f46cc45a980fa34022d0c07d1b8d167603e8dc48b3701f45c6458f80fa1a922c6c07d0d3d162e03e86a28b0f01f46e7458580fa32022c1c07d1739160603e8dd08aff01f46d0457d80fa303a2bac07d1bad15ce03e8ca28acf01f4684454f80fa2e7a27cc07d1ab1129e03e8d4e891301f465b446180fa2fc2224c07d192910ce03e8c9e883701f45ac441780fa2d6a209c07d1725100e03e8cfe879701f4546439f80fa2a3a1c2c07d1b190cfe03e8d9c866f01f46b0433380fa366a184c07d1ac50c1603e8c5885cb01f45ee42e180fa30aa165c07d1aa10b1603e8c78856701f466242ab80fa337a153c07d17d50a5e03e8c48850701f45fd427780fa307a125c07d1af1087e03e8d6c83eb01f45fb41cf80fa31d20dbc07d1b21067e03e8c7c830301f46ec416b848a00120afc2430009046e03e8005193a08e464f411580fa35cc11c8d9081c301f408a8c588113038438589ee80b3195403e8c5b048a367200fc059103602242e08181103602242e081f502d6016400f811b052a206c04481ff03fa0a4c665807d084a104c20190e90d4a3ba4338815f06d9060603e82c5033d05ae07982e10465046e0b5881a803f206c02c811b052e01f400f81f504ba08cc04c8625064a10942e08489039e40f41e54059903601640b5c0890555057e177918c81130cdc2e0408382be006440d8059059500660ec85e9011205ac3458681003208141ff8405018a03040db81811dce0ecc0418071002600920c0c07d011207642f4816b0d161a0410281b704960ffc0c0821f1a0609dc1cf84f9022506de1478469036e0b3a13bc6ff07a611140e6421f87fe063c089821f0dcd064e2348193059d095603e8dcc830301f406080c507fe0a3c079842115a20b3c0db8255039606f408983ff0302004c19942558d9a07745f1819c849701f410280c1018a076420283f507fe05ac340868b0bd20a3c044851d22062d9412581d108420b3c0db819d2476494a125c0130a9612640db879f0049085e52581251325081603e8254803301f40ec816b0d021a2c147808904aa10842b380c51d0e0e140db839f040a46d41bb85a30b4e00640ce830505420b5420b42058d160e1434081b7073e1014038826d171106de1478119036e)) (q (ReplayFast.packedGroup 6 0x4141e980e304ad016600a809f002a023c22b8015000a177c096820708b600ec02586a3000a177c2ee845b08ae10c41c380590c5a186c0bd84710e4600bc1ac81690919016612e81ff01f600142ef85dd08b6115c2188387043a0b1c1f981230526121c324817b00b2080c0c2802f06b21e1444786f306720584000412d8096132c31e8cd48097012c05483a5043102a600a809f843a027c002404b802a097410e80051ce6012c22c809f8212098c304404b802a09747398e6f0a32002c7ac808f004f0f3450781dc8043077408240158042081400a804b1552012c0518021004e091c0388209072a0712025c021002a115c102859509ba0e1c013824703161a841414027802a00840258015004e116c01d8021072d009e00a8021004e012e07d809c804f008410283ad04d500560108109021e012c00a8027040a037c04f8a0f0005027e1028e6f1e2e013c3198023013e04b416982690ff9027e26481dc804f027c0108205002a012c1f88401009e043c0848595004e18cc01185b50a560c1c34581bb01be092200ac04b004202a40518aef013e043c10285950046178c28e852b0d1632a42da826f002a075c0e886c50cfa12ac3158293078e0ac4157813105b205c200ac2050b2a008c2f18109021e09b42da826f0d162bbc24382e70c920a4c71d81dd037e0054361404b804208142ca804b0b8a41e2054c0a9095e08241c981c585ca08dc0fa404b813e0af401080a9038a012c05184af071e0e4c104c5bd046e16c2025c22b038a027c15e810f004202a408482050b2a009c319802320f2171c81b82410a0614ac0dd868b0492012c1e38209040e0b6421b89b08483145c348803a8457037c08441c5804204241028023009e39cc71487470455027e0108247015218642d9829705061a6c19b40218b9200840e282230212164c04f80df20f2138c1178289051e0902144c2890c4d09060118e6d042a013c17a41c58042008c0e28241070a0fec1fb84570016028c19585950d020f2c219839f0d4e07221cfc5d10b820e541cf4433851e13921e5c3cb0b360e542e64385a1e60cae01082148483151c22c853b21e6135a0e2c03b08b200a6879856c804300a414185890b9241e4010845902120024131832a8043172401483cb073e162483c851d05060b94120846100761a0427283850b92162401182e7038a00841d68433021100a62e480230052028c2198109013e138c12f80df097e0f6c314802305160bba295d055007510ce2c4845720f100a62c485c9070e10cc084810520f2147422c803b0d021aac2dc85a30c9a14ac272888f0bc2160c2ec802900a605840ee46ab8b92162483c8459090d1a9e16d848b090d04462968611022110ce04f8f7909c50e16243803a836f1474117858e811310cc1c28089036d1a96336858e80e30a0c038833e8d470a0c12282e48d430cfc19b869b052d167e2cf908e8cfb151433e44bf8b1212fa304c6a10c2e1822350c3330c161602304c6090afd1a7e1e982568d3b054421a469587a60ac2187c393094d0706507848680e30e542d5405b82ae02fc07f803d061e0d4c038805b038245e4089443582ae10d226bce43014616cc27791b50bd90cee0ec84d706751a4e665866d237e230c1a285e90b1d0dee1bd80a281db195c2eb80ec8d1f133c05146898c7600c44b6468785ce2c5a320c907006216b21cdc67707360d6e4da80310c810d4624e85910cee0f040958351244505d6824835b06a216b4095850c803f007c0ba43cd803e0f322aec01f0ab9112e00f844a83b7007c0ed4301803e0c021cbc01f072d0ea600f83a88673007c19c4343803e0d0a035c01f00d5095e00f825685d3007c174417f803e05fa341c01f0dfd03ae00f80ea82f7007c0bd43c1803e0f020b2c01f02c90b2600f82c88693007c1a44327803e0c9a0dfc01f037d19fe00f87608cf7007c3aa4679803e39c233bc01f11ad19d600f8cbe8ce3007c562466f803e22fa332c01f10a9198e00f88788cbf007c46441dd803e077232ec01f105d196e00f882a8cab007c4164653803e2952328c01f149d193e00f89dc8c8f007c5294643803e265a320c01f14b518fe00f89448c77007c4ef4639803e296231ac01f14bd181e00f89468beb007c52e45ad803e250a2ccc01f1291164600f894a8b0f007c4c2457d803e28822b8c01f126514f600f889a8a67007c4cd450d803e265224fc01f1205127600f899c890f007c3664483803e233a235c01f12cd118e00f89cc883f007c4f24415803e2452206c01f14c1100e00f8a2887f30a0c230823503e907860f080a2876b046491d43b3803e07741f3438f85060cae308857c84cb007c14482651cd90b7e31e858c8513118c01c8e6e84470fe410dc3b30145085e00f898b0062288a057c191015d084e27684fd0b1507866978d270722347a043c0870145074e0c4850b090606bc24384910bea14ca0e6c29100561b142c8838e8277332c0ae831f092612a4109820d08d6127420a81e1166a383c09d41c3a18633ba0c3c2df06ee08620c0c1f70435016600280590c3505be2d980a282b716cc0c0413785220d1409e40ed8c5a02f205cc2fb0171028e00f80ed039a04dc0518031134e056c4c3919f223e24120adc0a3026e00c490189a681db04dc0518031134e03b4071841f076a088c30181d281db) (ReplayFast.packedGroup 6 0x81c28b89b713320514036407181c2040c00f406d8a0a14dc3e587e30bbe09c48e8806d04f5019628d851d008a081c28b850500ca26dc4cc85370f961f8c2ef827123a21884036c1c30be616bc34881fc80cb146c158851d040e145c282803103122c842fa4045808a146c28e80650d22097471483f280cb15b471481ee808b147434b868d2186057c022831a80c714845a8849480b7113c05140538452014a02bc4d30145014e0b1820500a603c413540538ad615942b781d9000209d2028c5a70b4610b2023c03111f900e612e80fd01fe00e4025825d002a03c407e842500b6011a025cd231a4a182c672403984ba005407f81d9013203f406184250072063c023c25d002a031c07e802680730d4c1f6402787a6112a00ac25d004e005413e402780be000200ac0fd07cd00262d981670baa0d1c20c85ca800300540008009009210142c9836f003a032c04b809b09de0bb42ae40098002005401c803b0d22012c0f380470b2a0a3c02b81010446019416785010a6a00240e580268013000400a80570202088c02581e700ca0a3c023803900761a442ca82cf0a0214d404b84ff01e607740b0814f00a210ac004834d02322002004c113001216742c08309005e014a028c28f0b2a079c2d18051023205e41a685a480af000400a804b051e165402381e7007200ec3488063054e16a406a82cf0a02025c29a83ff0446063c1c980a30b6a09b41ba8f3100ad018e3488193012a04341ff800d01961a0446284348097085401c803b00021a2c34080150d22012c0f484bf07fe01940319121082e104c308854e80cb106c2a183690c22160a031c3f5018a172474d81e90b12018c74382d707ca122c75d823e809700042c480390076005421085f101060b3c15e84ff0872020c01c86050096028c81b805d82fe03ac21b80598c7200c44d9403980b2088c01c85270002005412080650ad213bc2d180c501820fd40418e9b045e0174079825f1e0608fc24c405d80ba1bea032c0590002090411185890072149c00a8467236a133c8e490551f0e1fdc72183b10d021a2c16780f306fe37fc76e83b5022e019404183db1d35019600a83b50002004415e84bf033a0fe430282bb00ca15fc0cf80bb043d01961388611075204c41a1812b0ae5016601c85270002005407a810107fe116c27780a3048246d42d983d300e218bc2d085eb04e2150434084f90abe19ea01cc527000200540f380470b2a00e41ff845b09de41e406580a304820bb415f83cb1bfd00e600a80011172165402381e70a4e088c01c84ef0b6a168c12080c1014612bc08886c50d021a2c02c80031e0603cc02e85a5059e019408e829f033a0b6c16a826680b3125c1118015000200e445c84ef220616d405184af04e204c42ca85270a8a0b3c34583b50c4900e611180010072133c8da4039802a088c45c80010b2a011c0f38527199a1a442a580f303ae074401c80c100ba0b3c02bc3b500a31a2c13c829f050e23c201cc6910b2a011c293907901961a0415f80391bfd012e25783f90c0a012c1c98235094d0006002801f000218240d485a31c9a001400f81a900b2000600f8005084a00540368073018a18240d485a30b6e19c402b808d0a3a0bb40288f87029e121c35b80010472185c1258637040500061c3833308360a0c1d180010b561bac3bf83d880a3007c036805700a2121c1648c9700ce00c4138890d121210f4199406786021052028c073002a001400f81a900ae109430485a30b6e02341c384cf08aa2cac0798e271d76058c2e7829d052a019c28f8115000201443778763057200c41388088811b0bb4054405780e6015c7738161000a007c0368015035219c42db86090b4603042128f07023600e404680dd076a0a4c4bb84e9090e14fc71f408d8b9e02343438eba823710940ec81630616080c75d828b0915015e00a8005003e01cc0d486090b46030406284250236173c7838ebb0812015a08dc1d9053a0372039c01f002a01cc03640dd800a019c08d8169022901ce039800502f6121c04f8c9702fd027e002833307d208e40f8824a80e700142128527099e177c30481a90056145c2d185b70cee1fdc7c382ed04ae190405e855f1d4618b40988c2d0a1901b601d84cf1999019e141823903e901160f88406803f086400a8149008a040400285df00da027c00880cb00ce05040399143003e0b7a04fc0150292011422b84590076027c0e083b280cf1904065809900cd01b600a804707cd011600a810101ea001421280dd08ae134c00680110bbe0f4c12b869d008a01b206ec219002a052404f83250bde076404c80dd018a0ff41f7822f0a060afc05482331ca20b5c11f40dd820203d400285df057e08cc88c869e813f005402c810105560014305801500b204041d6856680b3028c00284af00b2185c0044059800a028c257824300b20c3c1f44059800a0eb4304404b8b620e4c1254015813e005402580590aa6002c054c51d0b1d016600a809f061a070400a80050bbe0164054809f02f6023c05184bd0862012c12e825703ba058478b8207025a1434152818902461c6c1f98245052a0374038412d813e0054002817b0bbe0164054845d011e077478b820704ae028c21890fd0fa21de407d804b006209c42d5832f02a60be480d87f0813f02a40258015000a0e742ef830d0a8e))) (q (q (ReplayFast.packedGroup 6 0x1e2420e83c5016d00be0008031055609cc3a886ed054e062406486470a22038421880c50c720ef401782e11fc23f7c0d78055201100be2188511014e03d40d281cf0e3e07cc3cb802f0f4503860c4810f055a0432064c0c902d102ce001824c81530fdc10540a581ce042a025c04b11de33ac30b8d308147477402940a1887e014a049c31500a501ae070800b0145014e029806b00fe1fcc3e4878b0f6a111404980a509820adc78a85b31fc6123c8308399024611bc92e836481370f240a740938b0e024c052812b06ca048c098409380a601ac09280a10a1602942608161026a05aa046c085095101fe042816e80a7014c001849280a7026c029868f014a024c0b08ccd0006030403f81f7011901fe06080bb09ce07dc254807f0c2602cc5b2409b803e014e04d80a90882014a04dc17d02c6026c0bd80a5098e0bc410b83c9022d014e0be8163013605ec05284c705e2085c2d98645012605840018517030a1e343fa86570c5a04cc096812f199607dc03d81eb01ce124c02988c100a2096413741858b6605ec05284c707420d3c0be817f015220d4198836482ff000c063811882fb058c04d843108b2114c05482170bf60ef400e41538d1e054a0bdc01500be08420bcc0850435047e28b811e82c7024c19081cc814b058c052417786f6031421640d981b2037c175417188b2329a0b7c001095105ae052806b024a05ac05081dd014e2fcc3a9416b824a0f5c0504169818e043a0b1c08102c6059e01d911f090d058e0b38163003d059e0eb851723d9058e0eb84d11dde145c04d854b00e2114c10b41178006031c08b40d781ae10d20afc59701d1056e0a8847882a7007c2a54021965a039c01040ef81de3f520a7c37b085101de29280768297147434941498a4a096a0a2c0030679050600183408263000c2a8412f80061522096c00309cd048600184e0823b044423b411b8af6109a08cc003047902c600180b0822f044436d4115800609d2089c00308fd0446001846481ff000c23940ed870e0d9a074c38706d9028e1db80a281c30ebc05140dd874a028a06ac3a70145032e1ae80a28193115c05140c588a2028a042c085014503062da80a2817716dc05140b38756028a056c4cb014502ae1be80a2808f011c20a40a98afa00c44c440a58ae200c448040a1851a118a04fc63f0062242204ec0e90b21026e1b084028133196c018880e812f19540188810812b02ac3314093829614f2034c0690905023e32e80311025023600183e08107000c29c4073884a0322038c43b036101b6001820c80cb000c0ea404f8702345a022c3450083000c19a8630807b0894097403980060f7201bce35114a0d3c5fe85230a1e117c0c68667235a1e440538322805300c42078256803f116c051401d8c8a0dcc2d984c30902405416687b50cc203b200dc7af0c5a0a4200cc0030a3a11943524015800607da006c0030621002e006800b0086000c042836b1dea11f42b181d9071201bc04c834b0071004614c88c10535003604288e6801702147394003800601b400a856d0016000c2c48015040a172483c801f0bee189c340868b09ca0844052802303420dda001c00d008a0044051800301290046042821500070064001815b014500260dc808c800705bc00586810146003400f82470006149c2a390f300120fc4132804f006e028427282d70022061a004c00b048e43cc00685470d161a04011801f0d32128c242800101ee0ddc0498261001215d2001c00b048e0034000808103ba283c00190f28017006400a825d001600340518e730106006c036807280370e440384019810a0002005c01504ba003400f800b0b1e13f433685530ab2238c00184591cde3c5c0ee400b843a097421280190ba6084c00d839d0015006e00683eb0052002c31b8357010a15141778e6a8033097400f841111c600a200ac045001b0034274800d003600540f883e6802b0004006801500360314060842501fe083c1bb808509d211a400a81ff051e109400f822f036e0aa414a8637053a00a4196857901260e34090826106250046147846903320b74049400d801a006c2f480c1000203c400c828f01020ddc0ab801120ee05f2008c4690d1611ec167400d8036000407f803d0196065400e8595010a083c884828f0102025c04d800d002203c400c801f03c21a043458dff0aba129491d843504421a5200ec01f0be210846ff86810ac1006600c801c8037023c14780d5013a006c26a8673000208b40118041214a0ddc17a828505c6042c0e490f280371354011801f09ca138c3408685001e006c0328328812b16cc2f6408d837606f41404089815a1942014c63d1cdd007e276851d0a2e007c02e90ef0051020e2de816b0b5501ce19f816b0ba901b61078000808b03f4000402981460f8c22080ea803f007c01480450002040c053808e8053007c053802880cb083c0594045808a007c05380e0803f007c032851d003e1a4400080ff013d019600080ff0a590116348852c803f00a428e851b0a2e007c002817b0bbe103c12b850d040e062438d40298a3a1a44014861e803f0114138806500da0fa407f801e80db09c428e81f10666040427440658d22070a022c04504e230a2022c4f113fe145c02281dd02ee0002022c5170a360114032806d006204942fa406d80ca072c28d851d008a) (ReplayFast.packedGroup 6 0x184008407b83ee05642c9820b01da013468a40798c7a057a004c00900fa18643088574802f005c06b4001800207ea03bc001075101ce00083d080df00040b240678002066a030c0010cfd012e0008e62808b000433240398002190a01bc001121900c60008532805f0004286401b8002127a00cc0010939004e00089ba80230004235400980fa09543078580800b163400c8486800305bc042800303ee006c000801302de017c07e810300de01ec011825d040a089c01788eb0022002400d80010026075c00282d90462012a008c1f704ba000400981d70d160042017c4c90a26490c175820b157900a618e805280370004004801b0876000c063845900620ccc18281f704e63a64165401b8006031c00084590012004c0eb8005010a011401780530212033400d8023005200dc1a7811880530364014401b8062105404e801b1c2602ba01bc0310072107c15885fb006e199c4018f7e8073108c5818c1b00710116000845900021a3c2ab4039806216444528634803700c420a8ae90139002600180390002004c0eb8031001218fc07384530036026c06381090a2a0f247e784750816010c074401b8002004c0eb8031001218fc01c86070036027428780e708a6001420a85ad014212e422f8b1500ee3d543c383bb092210a48e5837a8037000401880e708a63d8c30183c902ee006c2d640398002004c0eb8031001218fc00184530caa00e2004c001000a00c4022800900c2114c00180670cc600e60398079017e144c26490a70c7a34541a581392126036c27e86011fd600e203cc0e708a6042431e800b16c901ce2298513018e11947e740678002114c001863d1a2a04e409f806d00d2036c3008ccb028201cc03380bf21260d2a030c04500f1002602280050062018431d835b140e0022030c00108a6004c0b7805f00f603f4042806f0046018428a83c91f9e000c205847501d10186002800305ee089c012808f00c20be40d6408f80620ac4327812b1d3d01860a182d8808b3afc0004013800200c40098453008a19bc030813700f30014018863b06b601b68bd800880c30004009845300620114030801f0b6601e431f40458002145c018806d011e2ae436282910caa0112047c06d0002004c00f8061077a16cc218803100ea164403cc4d11e2e0efc16c40758bf60072036c0010026007c030845915820b6431e8d1516ca04fc00584f680c30004009801f08b2114c018865100c201b43204061800200c42688ab900c101b600280310c9e00047bc8ebf00a645ec329404b8062193c32081a7040d004e0368001152600c428b811f23da054c2a582d90b6612cc00980a50216043c066805f07360bc4328863f0256419a009c0010a2e152c259849b02a616cc54982d9023e47b4001806d0fca001401880a701860d4432281750c5a004c02f80f105e2012c448858f00ce1984214863b0ca218fc1a481488097094c008401380da000428b815323da237c2d9803115260b643f2811f000a152c25980a706a219140ba862d0006030c05f84970a4e043407380df0096044c34082532222004c17a830311e20a82025c00115260b6400181f70002145c8f688df0b6600c454987e50c8a05d431686230a96125c293833b04c6012a036c0011526000c088817f018e01e412e406180e2194a01fc1d10a9613b40728429095a1f72014c0cb157900361128052800b0c7c0ae806d0002145c0018005084a04ea002c03f0003001488f8000800b000c21f800500c238143e4878b0f8e38d425a8125051e0004287803100a6076c0478029090e110c0aa88ed013201d4316858d0282003403682f9182e0f0475c846d00ae02ac27984b109d6170a04cce050f8e38d43e191e50246015c04391d8811f1474088806100060014243858d042618b4238834f018e1042033c4ed09fa163a030c031081a0004002850f08be12e47bc8053031a121c476806114d20ba2030c6450cbe1f0403b915f019a0eec316858d02220504323804f056a18e2000c0050a1e0004018859900ce000c030809d0f9e0282030c66d000600040188067000a166470287c50f36062404786550132117c7bc80530786332c8f3814b0be617fc4618115013e078c2d681d30aee3d147ec80cf01a219a4335837900e60e2c05387d2800b001401880010b32019c3038f7900a63eb42c886550a360512002c031000a3c5c2fa40559ec2014a002c005099a0b62017c0030222031c090402980523eb433b4005800a00267bc8052800b001416c851b0f7e1f1c5fe850b030500161ea81b31ef2014c3df87c717fa142c76c81230e0100060008ea70f8e2ff4092850b00623de40ed81a3000a00040928ea70f8e2ff40188f7903b60c62002c51b1d4e1f2477d878b0a16048c09380ad1e81000600184a9000a00c400082e90cbe01bc03d800913fd001600091ff05d1000600180310002017c0d385f502c206ac0ee814703120aac04284c5005e11240b68a050e2a14443c68647018e04742268111086218e400286151f1100be0b081ab03ba00c415582730ea21ccc09481ed03ee1222000c001006205840d581dd028e00bc08780e1018e1444323402f82c206ac0ee82a7028e00c4000802f00c20aac139874f0da21d4439e81890862015407a81cf225a0aca02ac00105c2041406680e7035e18e439483730f42)) (q (ReplayFast.packedGroup 6 0x71c27884ff0a021fcc3e587e30042020401885f30cf22adc2eb858a806310bc24d9038804f00840e580268017000c01682e91e2e0ac4022800b00c500b60438166800303140004011802200c488f802c80630044018805d035607740c7804900fd00c60088447005b121c01640118022134403c80308023004402184531c0e00c60088021003e00c2021c021003e145c000854b03ae00c604e8015813e010c03a40118006007c28b805b02a6075c04e8073013e19140368031008600443c984db0322003400a806e803f0194347801f0aad019628b86c50a9a0a4431680650c7a0aba02dc05b000101e62298000801f06d40074011801e156c00840778c3a003a037c4d9001d01b6903801080d73b3c00840678bf20042032c7af001d018e3f3800e80c3205400740579c320042029d151002101467b78010809f421c00740459f1a003a021c3bd001d00f6284800e80730adc0084031886e003a010c441001d0076221800e80370bf4008401985fe0042005c1230c5a139a000c00f000201fc220818f01fa05ba000c00101ce010a000c01501ce003c220825d01fe081400080030212002c00c8df51aba319c645868b0236022a00cc05121cd004600780110032006c018866d0786479c2f980390c3a01fa00dc0111d7e0062008c00f0d5200f433380210062142400d801100a602bc72b401b803a006c0a8803d004200c40258039009e0dec02b8529008a192c07784f109f614041b184b1022a19d42c5404f807a0084018804b0072007400d804f0022072c4e0404f801e00f401080310a12449c29840218a2e0082025c00f0a120ef45d4403d807a024c053403d803a006a010c01d003613440eb81530a9601c42298038803b003c0108161003a00c40ee844309820ee43e2879b1d5e00f4100810700f500f600780cd01ca0b0c01c401d801e1aa4293803d009601bc01c83bd003a0dc42508fd90f42201c0018517098e19148698f7f06aa01e426f82f900c602940a380ad00ca004200ec00f007a1aa4025806f0072013c03083bd003a007a030c00f077a333400e868e809f003c263804b00720ef4354806f007a011401085470a8a0074035804f00c2044c75d858080c3199c33085af0006191405e862d0cae1fb475790310d62033417c805f801a099a027c00f0b5e1914263835f04761fb42eb86570c5a030405d81e48097008402581d10021012e0a38f5501ce000c01a403d801e01140108431088201dc0e8837b0022051c28b80d71eaa012c27f83cf01ce10b403c80030b460d5c050803d009e0452025c00f088210c4073814e804300840368010807f033401ac00d015500864e08020805f039401784ff08a6495c01f40218042199c354806f0072003c85980cd05861e843b4402f88a60394587803e804f01240c7400f805e003c0138a69018d009e00780cb004e02fc4ff803389e20512013c00f0066009c067805501c6141c04480ef018a13fc0a74033804e033c15b86451fcd009e0078033004e031c28b82b702a616cc00b80bf0c8a3c543f68eaf016100ce0e8800f801e02da00bc02b0522047c09e85d70c5a10c4922400f801e033c01380c7002e023c75180be804f145c0eb91ed09a2054c55c8453017e01c404440179d9e1cb440582fb001e033c71b80d4801f14bc0078161016e077400b80270171005e00780b7028e058429781dd0196000c8fa80bf014600a40138fdd0f923bec3b5805f015200342fe804f00fa020c12780b4801f02dc0638f170192003c88f80be801f38143e28003162a324477085f3019a026a004c00f02a2005a003c085030100160a881cb0131000600180350af60004045825100ce0c1400285bd03be1cbc7418f250bc90006004804b01f200d42bd800304a209dc0198001000e167c1624009812216bc03080088123019c0698584806b012c005800304a202cc0338091186e356c69b80d9006a31da06cc0670122012c069c0f7031d02460258103001602cc65c804b0206000c12880b3012232bc01a8c24812302cc025810301f231ca025c5af012100d601a85bb0095024605982148117022c00040678c320364033800b0b55019e069800304a202cc30c860d086201846268d4717fe019c003809080c3000c03040d9872210c42d7834f02f1035e347805b06f601aa06acebf017d01260248b6280d70124035400b8092002a013c049004d0176024805c81a3012422540ad809202b203bc04900ed033e02480ea8197012419340c98092081a063c0490c8102260248088805f012401740bf809219da05bc04904ad02c67b7805480c3094453c405385760182011c02300a500f601e8052815f0aec0ed40ad87be014a055cb5500a502a60588052814f0b0402940a5829a014a041c08300a502864488052813712ec02940999c12014a047c2d100a501f62f3805280f70c5c02940798ce6014a032c19700a5013e1458052809b09fc0294049800612da021c0850211008e17a817280433aa40294005800a035406e8180800b07dc03d800502b2040412e807d009a164c076802301f6040c5b1851b004216fc032804f09fa0a8a010c68b090e3ca401040058b66010c0028ca709e90016021807b00fa01e400240438086012403d81f702b204140738b6280fb164c054407b83ee0564005807b04ba030c0b8821480c3) (q (ReplayFast.packedGroup 4 0x2c00280070002002401c86c5052200ac31685d70cb21f843f685f31ca601040358094801f01e4002400d800a023c00180350012000c00083c100d2003400880cd01e6039c06f820506b607e400782f90045004600480050002008401c85b3002e0f040c7845306b60044066800f05f2019a008c003006a00240028001007216cc00b800b878205ec02b40099e260012003c517000b00242438005003a00ec296810305e5001600280550002000c00480130cce006c26380390aaa3ebc2d78006800b00140ee82f30013001450781dd0642019a002c1610003001400480370022011c0058001013e0154025809d01c6025c0198fd48017001400480370022011c005809d078617cc03b8b2d013d002e0028009006e1fcc3e28eaf0022011c02880548013001400880470a2e007c0e88153013a00bc0108014800b004400281d7003e47fc00281d70a2e47b4229815309a20f040388688800b002400282e900163c5c158804500c6048c316804d053d002e004800505d203440008689007a14dc3e2879b00160f0401280cd009e17cc0514025800600a402f400b800600f429b87c5007e40c2004c02d0016072c013800900b201840ad80128013072c013868300120544072815700061a0c040810501860e0c012402782a2072c01380e522c6) (ReplayFast.packedGroup 1 0x602340078009000200142d9864500a61fb43da84810d1200642ed40058012000401085b3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30882 : (runProg 6 (evenMask 217) (s30882,get4 s30882 0) p30882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h72 h78 h84 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u87 (R u84 (R u72 Z1233 72) 84) 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z926 90),Z5459,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1986,(R (R Z6828 u64 64) u88 88),Z1986,Z1986⟩,(R u87 Z2832 87)⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4228,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u91 (R u90 Z1283 90) 91),Z5964,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2206,(R Z7139 u30 30),Z2206,Z2206⟩,(R u126 Z3186 126)⟩,⟨⟨(R u72 Z394 72),(R Z4910 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1588,(R Z6264 u16 16),Z1588,Z1588⟩,⟨(R u109 Z2327 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3385⟩,⟨⟨(R Z615 u92 92),(R Z5097 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1827 107),(R Z6556 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7603 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),Z5709,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2021,(R Z6908 u30 30),Z2021,Z2021⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u65 Z237 65),Z4518,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1355 90) u92 92),Z6044,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2232 107),(R Z7261 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z455,Z4936,Z455,Z455⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6318,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3458⟩,⟨⟨(R Z693 u16 16),(R Z5158 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1863,(R Z6594 u30 30),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z7657 u30 30) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,Z5742,Z1107,Z1107⟩,⟨(R u56 Z2061 56),(R Z6961 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2999⟩,⟨⟨(R u72 Z277 72),Z4564,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1488 u30 30),(R Z6136 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2249 43),(R (R (R Z7308 u16 16) u83 83) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3262⟩,⟨⟨(R Z507 u78 78),Z5012,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1675 u88 88),(R Z6388 u83 83),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2478,(R Z7422 u64 64),Z2478,Z2478⟩,Z3505⟩,⟨⟨Z772,Z5213,Z772,Z772⟩,⟨(R u45 Z1899 45),(R Z6669 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2700 49),(R (R Z7762 u64 64) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3741⟩⟩,⟨⟨⟨Z156,(R Z4164 u78 78),Z156,Z156⟩,⟨(R u87 Z1189 87),Z5782,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7007 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3105⟩,⟨⟨(R u72 Z333 72),Z4632,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1514,Z6222,Z1514,Z1514⟩,⟨(R u45 Z2309 45),(R (R Z7335 u16 16) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3327⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨Z1771,(R Z6480 u88 88),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R (R (R Z7503 u30 30) u83 83) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3582⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5271,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1964,Z6742,Z1964,Z1964⟩,⟨(R Z2759 u62 62),(R Z7794 u30 30),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z5466,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1990,(R Z6850 u30 30),Z1990,Z1990⟩,(R u56 Z2843 56)⟩,⟨⟨Z194,Z4236,Z194,Z194⟩,⟨(R u91 Z1292 91),Z5986,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2216 43),(R (R Z7144 u30 30) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z3193 126)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4914 u78 78),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1601,(R Z6278 u16 16),Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R (R Z7367 u16 16) u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3412⟩,⟨⟨(R u45 Z622 45),(R Z5140 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1838,(R (R Z6568 u64 64) u92 92),Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R Z7629 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1072 87),Z5716,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2044,(R (R Z6920 u16 16) u88 88),Z2044,Z2044⟩,(R u113 Z2928 113)⟩,⟨⟨Z255,Z4530,Z255,Z255⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z6064 u92 92),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2237 107),(R Z7282 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨Z470,Z4958,Z470,Z470⟩,⟨Z1630,Z6334,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3464⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5165 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1877,Z6616,Z1877,Z1877⟩,⟨(R u113 Z2612 113),(R (R Z7666 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5755,Z1126,Z1126⟩,⟨Z2076,(R (R Z6973 u30 30) u88 88),Z2076,Z2076⟩,(R u107 Z3037 107)⟩,⟨⟨Z292,Z4570,Z292,Z292⟩,⟨Z1493,(R Z6166 u64 64),Z1493,Z1493⟩,⟨(R u107 Z2269 107),(R (R Z7320 u16 16) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3300⟩,⟨⟨(R u43 Z521 43),Z5016,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6404 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2482,(R (R Z7433 u64 64) u88 88),Z2482,Z2482⟩,Z3524⟩,⟨⟨Z776,Z5217,Z776,Z776⟩,⟨(R u109 Z1918 109),Z6684,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z7778 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4172 u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),Z5795,(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7027,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z341,Z4648,Z341,Z341⟩,⟨Z1518,(R Z6236 u16 16),Z1518,Z1518⟩,⟨(R u109 Z2313 109),(R (R Z7339 u16 16) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z579,(R Z5064 u78 78),Z579,Z579⟩,⟨Z1779,(R Z6498 u30 30),Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R (R (R Z7538 u30 30) u64 64) u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5284,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1969,(R (R Z6769 u16 16) u92 92),Z1969,Z1969⟩,⟨(R u126 Z2777 126),Z7818,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4050 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),Z5480,(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92)⟩,⟨Z1994,(R (R Z6855 u30 30) u64 64),Z1994,Z1994⟩,(R u56 Z2850 56)⟩,⟨⟨(R u1 Z206 1),Z4331,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1340 90),Z6006,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2223 43),(R Z7175 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z414 1),Z4922,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1606 87),(R Z6294 u83 83),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),(R Z7371 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3433⟩,⟨⟨(R u45 Z634 45),(R Z5147 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1849,(R Z6578 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,Z5724,Z1093,Z1093⟩,⟨Z2049,(R Z6934 u88 88),Z2049,Z2049⟩,(R u60 Z2960 60)⟩,⟨⟨Z267,Z4549,Z267,Z267⟩,⟨(R (R u91 (R Z1410 u83 83) 91) u92 92),Z6084,(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R u91 (R Z1410 u83 83) 91) u92 92)⟩,⟨(R u107 Z2241 107),(R Z7294 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z483 u26 26),Z4965,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6350 u83 83),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z7392 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3489⟩,⟨⟨(R Z747 u16 16),(R Z5172 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1885,Z6638,Z1885,Z1885⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7681 u64 64) u88 88),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4146 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,Z5762,Z1131,Z1131⟩,⟨(R u72 Z2082 72),(R (R Z6992 u30 30) u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z318,Z4588,Z318,Z318⟩,⟨Z1501,(R Z6178 u83 83),Z1501,Z1501⟩,⟨(R u107 Z2275 107),(R Z7324 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3318⟩,⟨⟨(R u107 Z545 107),Z5024,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1742,Z6434,Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z7455 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3547⟩,⟨⟨(R u72 Z812 72),Z5260,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u109 Z1931 109),(R Z6698 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7784 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4194,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u56 Z1216 56),Z5817,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2176,(R Z7036 u64 64),Z2176,Z2176⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u72 Z380 72),Z4676,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u126 Z1554 126),(R (R Z6246 u16 16) u88 88),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 Z2317 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨(R Z590 u16 16),(R Z5068 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1784,Z6518,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3615⟩,⟨⟨(R Z906 u20 20),Z5292,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1975,(R Z6784 u30 30),Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R Z7829 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),Z5494,(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92)⟩,⟨Z2006,Z6870,Z2006,Z2006⟩,(R u56 Z2859 56)⟩,⟨⟨(R u65 Z226 65),Z4368,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1351 90),Z6018,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2227 107),(R Z7184 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z437 65),Z4929,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1611 91),Z6306,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2360 109),(R Z7377 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩,⟨⟨(R u109 Z663 109),(R Z5151 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1858,(R Z6586 u30 30),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1099,Z5732,Z1099,Z1099⟩,⟨Z2054,Z6942,Z2054,Z2054⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z271 u8 8),Z4556,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),Z6112,(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7300 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3246⟩,⟨⟨(R u90 Z495 90),Z5005,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1667,(R (R Z6366 u30 30) u83 83),Z1667,Z1667⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7411 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3498⟩,⟨⟨Z751,(R Z5182 u78 78),Z751,Z751⟩,⟨Z1889,Z6658,Z1889,Z1889⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7740 u30 30) u64 64) u92 92),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4154 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z5769,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2090 72),(R Z7003 u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4604,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1507,Z6210,Z1507,Z1507⟩,⟨(R u45 Z2300 45),(R Z7330 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3322⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5035,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1754,(R (R Z6458 u30 30) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z7460 u30 30) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3557⟩,⟨⟨Z822,Z5267,Z822,Z822⟩,⟨Z1955,(R Z6710 u64 64),Z1955,Z1955⟩,⟨(R u56 Z2737 56),(R (R Z7790 u30 30) u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3774⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4214,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R Z1276 u26 26) u27 27),Z5827,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2202,(R (R Z7086 u30 30) u83 83),Z2202,Z2202⟩,(R u109 Z3147 109)⟩,⟨⟨(R u72 Z386 72),Z4707,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1572,(R (R Z6257 u16 16) u30 30),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨Z604,(R Z5093 u78 78),Z604,Z604⟩,⟨(R u43 Z1801 43),(R (R Z6534 u30 30) u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),(R Z7599 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u84 Z921 84),Z5306,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1982,Z6812,Z1982,Z1982⟩,⟨(R u56 Z2793 56),(R Z7842 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z927 90),Z5463,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1987,Z6833,Z1987,Z1987⟩,(R u87 Z2833 87)⟩,⟨⟨(R u72 Z185 72),Z4230,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 (R u90 Z1284 90) 91),(R Z5968 u16 16),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u43 Z2212 43),(R Z7140 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 Z3188 126)⟩,⟨⟨(R u72 Z397 72),(R Z4911 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6271 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2328 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3388⟩,⟨⟨(R Z616 u92 92),(R Z5101 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1828 107),(R Z6558 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z7604 u30 30) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1068 u23 23),Z5710,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2032,(R Z6916 u64 64),Z2032,Z2032⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z239 65),Z4519,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z6048 u83 83),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2233 107),(R Z7262 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3208 126)⟩,⟨⟨Z459,Z4955,Z459,Z459⟩,⟨(R u91 Z1617 91),Z6320,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7384 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3460⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5159 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1866,(R (R Z6598 u30 30) u64 64),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7658 u30 30) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5746,Z1108,Z1108⟩,⟨(R u56 Z2063 56),(R Z6962 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u72 Z285 72),Z4566,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1489 u30 30),Z6148,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7310 u16 16) u83 83) u92 92),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3263⟩,⟨⟨Z512,Z5013,Z512,Z512⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z6390 u83 83),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2479,(R (R Z7425 u30 30) u88 88),Z2479,Z2479⟩,Z3517⟩,⟨⟨Z773,Z5214,Z773,Z773⟩,⟨(R u45 Z1904 45),Z6674,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4166 u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u87 Z1190 87),Z5789,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7008 u30 30) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4645,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1515,(R Z6230 u64 64),Z1515,Z1515⟩,⟨(R u45 Z2310 45),(R (R Z7336 u16 16) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨Z567,(R Z5058 u78 78),Z567,Z567⟩,⟨Z1772,(R Z6484 u88 88),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R (R Z7533 u30 30) u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5272,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1965,Z6758,Z1965,Z1965⟩,⟨(R u126 Z2768 126),(R (R Z7795 u30 30) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z960 u20 20) u27 27),Z5467,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1991,(R Z6851 u30 30),Z1991,Z1991⟩,(R u56 Z2844 56)⟩,⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1293 91),(R Z5990 u92 92),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2218 43),Z7158,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4915 u78 78),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z6282 u16 16),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2333 45),(R (R Z7368 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3413⟩,⟨⟨(R u45 Z627 45),(R Z5141 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1841,(R Z6572 u30 30),Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R Z7631 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4081,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5718,Z1076,Z1076⟩,⟨Z2046,(R (R Z6923 u16 16) u30 30),Z2046,Z2046⟩,Z2942⟩,⟨⟨Z256,Z4532,Z256,Z256⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u92 92),(R Z6066 u30 30),(R (R u91 (R Z1407 u83 83) 91) u92 92),(R (R u91 (R Z1407 u83 83) 91) u92 92)⟩,⟨(R u107 Z2238 107),(R Z7286 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨(R (R Z1647 u30 30) u64 64),Z6338,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7389 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3465⟩,⟨⟨Z724,(R Z5166 u78 78),Z724,Z724⟩,⟨Z1879,Z6618,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z7673 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5756,Z1127,Z1127⟩,⟨Z2077,(R Z6978 u88 88),Z2077,Z2077⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R Z298 u78 78),Z4571,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1494,(R Z6168 u64 64),Z1494,Z1494⟩,⟨(R u107 Z2270 107),(R Z7321 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u43 Z525 43),Z5020,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6414 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,(R (R Z7444 u30 30) u92 92),Z2483,Z2483⟩,Z3525⟩,⟨⟨(R u72 Z808 72),Z5221,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u109 Z1924 109),Z6690,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R (R Z7781 u30 30) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4186 u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),Z5796,(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨Z2155,(R Z7030 u64 64),Z2155,Z2155⟩,(R u45 Z3125 45)⟩,⟨⟨(R u87 Z342 87),Z4652,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u126 Z1549 126),(R (R Z6240 u16 16) u83 83),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2314 109),(R (R Z7340 u16 16) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R Z586 u16 16),(R Z5065 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1780,Z6506,Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R (R Z7563 u64 64) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3612⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5286,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1970,(R (R Z6770 u16 16) u30 30),Z1970,Z1970⟩,⟨(R u126 Z2778 126),(R Z7822 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4051 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),Z5482,(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92)⟩,⟨Z1995,Z6857,Z1995,Z1995⟩,(R u56 Z2852 56)⟩,⟨⟨(R u1 Z207 1),Z4332,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1341 90),Z6008,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2224 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u1 Z420 1),Z4926,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1608,Z6298,Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R Z7372 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3434⟩,⟨⟨(R u109 Z657 109),(R Z5148 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1850,(R Z6580 u30 30),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5726,Z1095,Z1095⟩,⟨Z2050,(R Z6936 u92 92),Z2050,Z2050⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R Z268 u8 8),Z4551,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u92 92),Z6092,(R (R u91 (R Z1411 u83 83) 91) u92 92),(R (R u91 (R Z1411 u83 83) 91) u92 92)⟩,⟨Z2242,(R (R Z7295 u16 16) u88 88),Z2242,Z2242⟩,Z3237⟩,⟨⟨(R Z484 u26 26),Z5002,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6356 u83 83) u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z7396 u16 16) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3491⟩,⟨⟨(R Z748 u16 16),(R Z5173 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1886,Z6648,Z1886,Z1886⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7684 u64 64) u88 88),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4148 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5763,Z1140,Z1140⟩,⟨(R u72 Z2084 72),(R Z6997 u92 92),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4592,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1503,Z6182,Z1503,Z1503⟩,⟨(R u107 Z2277 107),(R Z7325 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3319⟩,⟨⟨(R u107 Z547 107),Z5028,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1745,Z6438,Z1745,Z1745⟩,⟨(R u49 Z2491 49),(R Z7456 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3550⟩,⟨⟨Z813,Z5261,Z813,Z813⟩,⟨Z1939,(R Z6705 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4209,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),Z5818,(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨Z2177,(R Z7053 u16 16),Z2177,Z2177⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u72 Z381 72),Z4692,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u126 (R u90 Z1558 90) 126),(R (R Z6248 u16 16) u88 88),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨(R u109 Z2320 109),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩,⟨⟨(R Z591 u16 16),(R Z5072 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1789 43),Z6522,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R (R Z7588 u30 30) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3616⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5297,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1976,Z6787,Z1976,Z1976⟩,⟨Z2787,Z7834,Z2787,Z2787⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z5498,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z2017,Z6871,Z2017,Z2017⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u65 Z227 65),Z4514,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1352 90),Z6024,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2228 107),(R Z7185 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z440 65),Z4930,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1612 87),(R Z6310 u92 92),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7378 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3452⟩,⟨⟨(R u109 Z664 109),(R Z5152 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1859,(R Z6588 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5733,Z1101,Z1101⟩,⟨(R u56 Z2055 56),(R Z6945 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨Z272,Z4558,Z272,Z272⟩,⟨Z1466,Z6118,Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z7301 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3258⟩,⟨⟨(R u90 Z499 90),Z5006,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z6368 u30 30) u83 83),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨Z2475,(R Z7413 u92 92),Z2475,Z2475⟩,Z3500⟩,⟨⟨Z752,(R Z5186 u78 78),Z752,Z752⟩,⟨Z1890,Z6660,Z1890,Z1890⟩,⟨Z2681,(R Z7754 u92 92),Z2681,Z2681⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4156 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u88 88),Z5773,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2093 72),(R Z7004 u30 30),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u72 Z330 72),Z4620,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1509,Z6214,Z1509,Z1509⟩,⟨(R u45 Z2301 45),(R (R Z7332 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3324⟩,⟨⟨(R u107 Z556 107),Z5041,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1756,(R (R Z6460 u30 30) u88 88),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z7468,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩,⟨⟨(R u72 Z823 72),Z5268,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1956,(R Z6712 u64 64),Z1956,Z1956⟩,⟨(R u56 Z2746 56),(R Z7791 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3817⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z4216,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5831,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2203,(R Z7098 u30 30),Z2203,Z2203⟩,(R u109 Z3150 109)⟩,⟨⟨(R u72 Z388 72),Z4708,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1575,(R (R Z6258 u16 16) u30 30),Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3378⟩,⟨⟨(R Z612 u92 92),(R Z5094 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z6536 u30 30) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z7600 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨(R u84 Z922 84),Z5454,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1983,(R (R Z6820 u30 30) u88 88),Z1983,Z1983⟩,⟨(R u56 Z2795 56),(R Z7847 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5464,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1988,(R Z6842 u92 92),Z1988,Z1988⟩,(R Z2834 u120 120)⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4232,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u90 Z1286 90),(R Z5974 u83 83),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2213 43),(R Z7141 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4912 u78 78),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u91 Z1599 91),(R Z6273 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨Z2329,(R (R Z7365 u16 16) u30 30),Z2329,Z2329⟩,Z3390⟩,⟨⟨(R Z617 u92 92),(R Z5138 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1830 107),(R Z6562 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7622 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4078,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1070 87),Z5711,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2035,(R Z6917 u16 16),Z2035,Z2035⟩,(R u49 Z2911 49)⟩,⟨⟨Z244,Z4520,Z244,Z244⟩,⟨(R (R u90 Z1357 90) u92 92),Z6052,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z7264 u30 30) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3209 126)⟩,⟨⟨Z460,Z4956,Z460,Z460⟩,⟨(R u87 Z1618 87),Z6326,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7385 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3462⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5160 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1875,(R (R Z6600 u30 30) u64 64),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z5753,Z1111,Z1111⟩,⟨(R u56 Z2066 56),Z6967,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u72 Z286 72),Z4568,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1490 u30 30),Z6152,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2251 43),(R (R (R Z7311 u16 16) u30 30) u83 83),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u43 Z516 43),Z5014,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1678,(R (R Z6398 u64 64) u83 83),Z1678,Z1678⟩,⟨Z2480,(R Z7430 u88 88),Z2480,Z2480⟩,Z3519⟩,⟨⟨Z774,Z5215,Z774,Z774⟩,⟨(R u45 Z1905 45),Z6677,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R Z7776 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4168 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u87 Z1194 87),Z5790,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7021 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u72 Z335 72),Z4646,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1516,(R Z6232 u64 64),Z1516,Z1516⟩,⟨(R u45 Z2311 45),(R (R Z7337 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3337⟩,⟨⟨Z568,(R Z5062 u78 78),Z568,Z568⟩,⟨Z1774,(R (R Z6492 u64 64) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R (R Z7534 u30 30) u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1966,(R Z6766 u16 16),Z1966,Z1966⟩,⟨(R u126 Z2769 126),(R (R Z7796 u30 30) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z5468,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1992,(R Z6852 u30 30),Z1992,Z1992⟩,(R u56 Z2846 56)⟩,⟨⟨(R u1 Z200 1),Z4329,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1338 90),(R Z5994 u30 30),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2221 43),(R Z7166 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u126 Z3196 126)⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4916 u78 78),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u91 Z1604 91),(R Z6284 u16 16),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2334 45),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3418⟩,⟨⟨(R u45 Z628 45),(R Z5142 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1844,(R Z6574 u30 30),Z1844,Z1844⟩,⟨(R u113 Z2551 113),(R (R Z7634 u30 30) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),Z5719,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2047,(R Z6928 u16 16),Z2047,Z2047⟩,Z2946⟩,⟨⟨Z264,Z4534,Z264,Z264⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u92 92),(R Z6068 u30 30),(R (R u91 (R Z1408 u83 83) 91) u92 92),(R (R u91 (R Z1408 u83 83) 91) u92 92)⟩,⟨(R u107 Z2239 107),(R Z7291 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z477,Z4960,Z477,Z477⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6346 u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7390 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩,⟨⟨Z741,(R Z5167 u78 78),Z741,Z741⟩,⟨Z1882,(R Z6628 u64 64),Z1882,Z1882⟩,⟨(R Z2626 u83 83),(R Z7675 u88 88),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5760,Z1128,Z1128⟩,⟨(R u72 Z2079 72),(R Z6979 u88 88),(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R u107 Z3042 107)⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨Z1497,(R Z6172 u16 16),Z1497,Z1497⟩,⟨(R u107 Z2272 107),(R (R Z7322 u16 16) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u43 Z530 43),Z5021,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6416 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2484,(R Z7449 u92 92),Z2484,Z2484⟩,Z3545⟩,⟨⟨Z810,Z5258,Z810,Z810⟩,⟨(R u109 Z1925 109),Z6694,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R Z7782 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4188 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5797,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2173,(R Z7033 u64 64),Z2173,Z2173⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z344,Z4656,Z344,Z344⟩,⟨(R u90 Z1550 90),(R Z6242 u16 16),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 Z2315 109),(R (R Z7341 u16 16) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨(R Z587 u16 16),(R Z5066 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,Z6510,Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R (R Z7569 u30 30) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3613⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z5287,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1972,(R Z6773 u16 16),Z1972,Z1972⟩,⟨Z2779,Z7825,Z2779,Z2779⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4052 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),Z5487,(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨Z1996,Z6863,Z1996,Z1996⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z221 65),Z4352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1342 90),Z6014,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3200 126)⟩,⟨⟨Z429,Z4927,Z429,Z429⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6300,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2357 109),(R Z7373 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3436⟩,⟨⟨(R u109 Z659 109),(R Z5149 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,(R Z6582 u30 30),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,Z5727,Z1096,Z1096⟩,⟨Z2051,(R Z6937 u30 30),Z2051,Z2051⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z269 u8 8),Z4552,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u91 (R Z1412 u83 83) 91),(R Z6100 u64 64),(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u43 Z2243 43),(R (R Z7297 u16 16) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3238⟩,⟨⟨(R u90 Z488 90),Z5003,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1655,(R Z6358 u83 83),Z1655,Z1655⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7397 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3495⟩,⟨⟨(R Z749 u16 16),(R Z5177 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1887,(R Z6650 u64 64),Z1887,Z1887⟩,⟨(R u84 Z2664 84),(R Z7701 u30 30),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4150 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z5767,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2086,(R (R Z7000 u64 64) u92 92),Z2086,Z2086⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4596,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1504,Z6190,Z1504,Z1504⟩,⟨(R Z2294 u124 124),(R Z7327 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3320⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z5029,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1746,Z6442,Z1746,Z1746⟩,⟨(R u49 Z2495 49),(R Z7457 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3553⟩,⟨⟨(R u72 Z820 72),Z5262,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1943,(R Z6706 u64 64),Z1943,Z1943⟩,⟨Z2731,(R Z7787 u30 30),Z2731,Z2731⟩,Z3767⟩⟩,⟨⟨⟨Z176,Z4210,Z176,Z176⟩,⟨Z1254,Z5822,Z1254,Z1254⟩,⟨Z2178,(R (R Z7059 u16 16) u30 30),Z2178,Z2178⟩,(R u109 Z3143 109)⟩,⟨⟨(R u72 Z383 72),Z4705,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u126 Z1560 126),(R Z6250 u16 16),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2321 109),(R (R Z7354 u16 16) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3372⟩,⟨⟨Z593,(R Z5091 u78 78),Z593,Z593⟩,⟨(R u43 Z1792 43),Z6526,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),(R Z7593 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3617⟩,⟨⟨(R Z908 u26 26),Z5298,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1979,(R Z6800 u83 83),Z1979,Z1979⟩,⟨(R u56 Z2789 56),(R Z7836 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z5502,Z1042,Z1042⟩,⟨Z2018,Z6872,Z2018,Z2018⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u65 Z231 65),Z4516,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1353 90),Z6032,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R Z7218 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z443 65),Z4931,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u87 Z1613 87),(R Z6314 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7379 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3454⟩,⟨⟨(R Z665 u78 78),(R Z5156 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1861,(R Z6590 u30 30),Z1861,Z1861⟩,⟨Z2575,(R (R Z7655 u30 30) u88 88),Z2575,Z2575⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z5737,Z1102,Z1102⟩,⟨(R u56 Z2057 56),(R (R Z6950 u30 30) u83 83),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨(R Z273 u8 8),Z4560,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1477,(R Z6124 u88 88),Z1477,Z1477⟩,⟨(R u43 Z2247 43),(R Z7303 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3260⟩,⟨⟨(R u90 Z501 90),Z5007,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z6380 u83 83),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2476,(R Z7414 u30 30),Z2476,Z2476⟩,Z3501⟩,⟨⟨Z753,Z5211,Z753,Z753⟩,⟨(R u45 Z1892 45),Z6662,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R Z7755 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3735⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4158 u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1147 u88 88),Z5774,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2096 u120 120),(R Z7005 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u72 Z331 72),Z4626,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1510,Z6216,Z1510,Z1510⟩,⟨(R u45 Z2306 45),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z5042,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1768,(R Z6464 u88 88),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z7474,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3560⟩,⟨⟨(R Z826 u78 78),Z5269,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1959,(R Z6722 u30 30),Z1959,Z1959⟩,⟨(R u56 Z2747 56),(R Z7792 u30 30),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4220,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1279 u26 26),Z5856,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2204,(R (R Z7109 u30 30) u88 88),Z2204,Z2204⟩,(R u109 Z3151 109)⟩,⟨⟨(R u72 Z390 72),(R Z4904 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1576,(R Z6261 u16 16),Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3380⟩,⟨⟨Z613,(R Z5095 u78 78),Z613,Z613⟩,⟨(R u107 Z1818 107),(R Z6546 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z7601 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z5455,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1984,(R Z6823 u88 88),Z1984,Z1984⟩,(R u87 Z2828 87),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z5465,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1989,(R Z6849 u30 30),Z1989,Z1989⟩,(R u56 Z2841 56)⟩,⟨⟨(R u84 Z187 84),Z4234,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1287 90),Z5978,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2214 43),(R Z7143 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3191 126)⟩,⟨⟨(R u72 Z401 72),(R Z4913 u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u87 Z1600 87),(R Z6276 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R (R Z7366 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3403⟩,⟨⟨Z618,(R Z5139 u78 78),Z618,Z618⟩,⟨Z1837,(R (R Z6566 u64 64) u92 92),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7626 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3652⟩⟩,⟨⟨⟨Z35,Z4079,Z35,Z35⟩,⟨(R u87 Z1071 87),Z5712,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2043,(R Z6919 u16 16),Z2043,Z2043⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4528,Z247,Z247⟩,⟨(R u90 Z1358 90),(R Z6056 u88 88),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2236 107),Z7278,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3210 126)⟩,⟨⟨Z466,Z4957,Z466,Z466⟩,⟨Z1625,Z6330,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7387 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3463⟩,⟨⟨(R Z696 u30 30),(R Z5164 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1876,Z6614,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7661 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5754,Z1114,Z1114⟩,⟨(R Z2071 u8 8),(R Z6970 u64 64),(R Z2071 u8 8),(R Z2071 u8 8)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u72 Z289 72),Z4569,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1491 u30 30),Z6156,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7319 u16 16) u64 64) u83 83),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u43 Z519 43),Z5015,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6400 u64 64) u83 83),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,(R Z7431 u88 88),Z2481,Z2481⟩,Z3521⟩,⟨⟨Z775,Z5216,Z775,Z775⟩,⟨Z1913,Z6678,Z1913,Z1913⟩,⟨(R u113 Z2713 113),(R Z7777 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4170 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),Z5791,(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7022,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4647,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1517,(R Z6234 u16 16),Z1517,Z1517⟩,⟨(R u45 Z2312 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨Z573,(R Z5063 u78 78),Z573,Z573⟩,⟨Z1778,(R Z6494 u92 92),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R (R Z7535 u30 30) u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5279,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1967,(R (R Z6767 u16 16) u88 88),Z1967,Z1967⟩,⟨Z2770,Z7803,Z2770,Z2770⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4049 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),Z5472,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1993,(R Z6853 u30 30),Z1993,Z1993⟩,(R u56 Z2847 56)⟩,⟨⟨(R u1 Z201 1),Z4330,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1339 90),(R Z5996 u30 30),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2222 43),(R Z7169 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4920 u78 78),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u91 Z1605 91),(R (R Z6289 u16 16) u64 64),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2336 45),(R Z7370 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3432⟩,⟨⟨(R u45 Z631 45),(R Z5143 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1847,(R Z6576 u30 30),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z7637 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1083 87),Z5720,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2048,Z6933,Z2048,Z2048⟩,(R u60 Z2949 60)⟩,⟨⟨Z265,Z4536,Z265,Z265⟩,⟨(R (R u91 Z1409 91) u92 92),Z6072,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u107 Z2240 107),(R (R Z7293 u16 16) u83 83),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z480 u26 26),Z4961,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6348 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R (R Z7391 u16 16) u64 64),Z2435,Z2435⟩,Z3488⟩,⟨⟨(R Z746 u16 16),(R Z5171 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1884,Z6634,Z1884,Z1884⟩,⟨Z2628,(R (R Z7677 u64 64) u88 88),Z2628,Z2628⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,Z5761,Z1130,Z1130⟩,⟨Z2080,(R (R Z6981 u64 64) u88 88),Z2080,Z2080⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z315,Z4586,Z315,Z315⟩,⟨Z1500,Z6174,Z1500,Z1500⟩,⟨(R u107 Z2273 107),(R (R Z7323 u16 16) u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3317⟩,⟨⟨(R u107 Z542 107),Z5022,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1731,Z6428,Z1731,Z1731⟩,⟨Z2485,(R Z7454 u30 30),Z2485,Z2485⟩,Z3546⟩,⟨⟨(R u72 Z811 72),Z5259,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u109 Z1930 109),Z6696,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7783 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z4193,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),Z5802,(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨Z2175,(R Z7035 u64 64),Z2175,Z2175⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u87 Z346 87),Z4672,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u126 (R u90 Z1552 90) 126),(R Z6244 u16 16),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u109 Z2316 109),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3355⟩,⟨⟨(R Z588 u16 16),(R Z5067 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1782,Z6514,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z7574 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3614⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z5291,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1973,(R Z6775 u16 16),Z1973,Z1973⟩,⟨(R u126 Z2780 126),(R Z7826 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),Z5488,(R (R u84 (R Z1039 u83 83) 84) u92 92),(R (R u84 (R Z1039 u83 83) 84) u92 92)⟩,⟨Z2000,Z6869,Z2000,Z2000⟩,(R u56 Z2856 56)⟩,⟨⟨(R u65 Z225 65),Z4367,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1350 90),Z6016,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2226 107),(R Z7182 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z434 65),Z4928,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1610 91),(R Z6304 u88 88),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7375 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3439⟩,⟨⟨(R u109 Z660 109),(R Z5150 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1856,(R Z6584 u30 30),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1098,Z5731,Z1098,Z1098⟩,⟨(R u56 Z2052 56),Z6940,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨(R Z270 u8 8),Z4554,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u60 Z1432 60),(R Z6108 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2244 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3242⟩,⟨⟨Z489,Z5004,Z489,Z489⟩,⟨Z1661,(R (R Z6362 u83 83) u92 92),Z1661,Z1661⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7405 u83 83),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3496⟩,⟨⟨Z750,(R Z5178 u78 78),Z750,Z750⟩,⟨Z1888,Z6654,Z1888,Z1888⟩,⟨(R u84 Z2670 84),(R (R Z7737 u30 30) u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4152 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),Z5768,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2088 72),(R Z7002 u30 30),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u72 Z328 72),Z4600,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1506,(R Z6198 u30 30),Z1506,Z1506⟩,⟨(R u45 Z2299 45),(R Z7328 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3321⟩,⟨⟨(R u107 Z551 107),Z5030,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1748,(R (R Z6456 u88 88) u92 92),Z1748,Z1748⟩,⟨(R u49 Z2496 49),(R Z7459 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3555⟩,⟨⟨(R u72 Z821 72),Z5263,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1950,(R Z6708 u64 64),Z1950,Z1950⟩,⟨Z2734,(R Z7788 u30 30),Z2734,Z2734⟩,Z3773⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4212,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1275 u26 26) u27 27),Z5823,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2201,Z7076,Z2201,Z2201⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z384 72),Z4706,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u126 (R u90 Z1563 90) 126),(R (R Z6256 u16 16) u92 92),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨(R u109 Z2322 109),(R (R Z7356 u16 16) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩,⟨⟨Z602,(R Z5092 u78 78),Z602,Z602⟩,⟨(R u43 Z1793 43),(R Z6530 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,(R Z7598 u30 30),Z2522,Z2522⟩,Z3618⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5302,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1981,(R Z6809 u30 30),Z1981,Z1981⟩,⟨(R u56 Z2790 56),(R Z7841 u64 64),(R u56 Z2790 56),(R u56 Z2790 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),Z5708,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2020,(R Z6892 u30 30),Z2020,Z2020⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u65 Z232 65),Z4517,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z6040 u16 16),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z7229 u30 30) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z449 65),Z4932,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6316 u30 30),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7382 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3455⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5157 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1862,(R Z6592 u30 30),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z7656 u30 30) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z5738,Z1105,Z1105⟩,⟨Z2060,(R Z6959 u88 88),Z2060,Z2060⟩,(R u90 Z2992 90)⟩,⟨⟨(R u72 Z276 72),Z4562,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1487 u30 30),Z6126,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7307 u16 16) u83 83),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3261⟩,⟨⟨(R u90 Z505 90),Z5011,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1674 u92 92),(R Z6384 u83 83),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨Z2477,Z7419,Z2477,Z2477⟩,Z3503⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨(R u45 Z1898 45),Z6666,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),(R Z7759 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3739⟩⟩,⟨⟨⟨Z141,(R Z4160 u78 78),Z141,Z141⟩,⟨(R u87 Z1188 87),Z5778,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7006 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4628,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1513,Z6218,Z1513,Z1513⟩,⟨(R u45 Z2307 45),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3326⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5046,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1770,(R Z6478 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z7478 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5270,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1962,Z6725,Z1962,Z1962⟩,⟨(R u56 Z2750 56),(R (R Z7793 u30 30) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4224,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u91 (R u90 Z1281 90) 91),Z5962,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨Z2205,(R (R Z7128 u30 30) u92 92),Z2205,Z2205⟩,(R u126 Z3185 126)⟩,⟨⟨(R u72 Z392 72),(R Z4906 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1582,(R Z6262 u16 16),Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨(R Z614 u92 92),(R Z5096 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1819 107),(R Z6554 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z7602 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5458,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1985,(R Z6826 u88 88),Z1985,Z1985⟩,(R u87 Z2831 87),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30882 ok30882)
