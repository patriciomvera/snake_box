import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s15286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228062292) (lf 57349) (lf 57349)) (lf 97318390243469) (lf 6241820749) (lf 3359103)) (node (node (lf 13624254603) (lf 1099000914021089292) (lf 13624254603) (lf 13624254603)) (lf 1126004372998078634) (lf 7449976939) (lf 12080930880)) (node (node (lf 3422740499) (lf 792723705108496420) (lf 3422740499) (lf 3422740499)) (lf 99135754527527676485877768) (lf 135805928259766) (lf 7822257240352062128152)) (node (lf 10551960982613777399830) (lf 1728659) (lf 3162419) (lf 837756400163045406))) (node (node (node (lf 4630585349) (lf 7527109351664846848054) (lf 4630585349) (lf 4630585349)) (lf 1466419) (lf 843877) (lf 107212585287704)) (node (node (lf 1171471) (lf 130856850292846) (lf 1171471) (lf 1171471)) (lf 69823216672799) (lf 15906676941) (lf 109964250038344)) (node (node (lf 1237015) (lf 114359947362360) (lf 1237015) (lf 1237015)) (lf 15772278987) (lf 2007261) (lf 1409052)) (node (lf 1351843) (lf 1777875) (lf 3424585) (lf 102266124894266))) (node (node (node (lf 2617319431) (lf 918844280247222336) (lf 2617319431) (lf 2617319431)) (lf 134702322573477) (lf 7852597349) (lf 1409059)) (node (node (lf 927828394254614662) (lf 122607358115888) (lf 927828394254614662) (lf 927828394254614662)) (lf 1613893) (lf 16040960209) (lf 9664659472)) (node (node (lf 12282159239) (lf 936853181466918968) (lf 12282159239) (lf 12282159239)) (lf 8707854109071898083468) (lf 3326217) (lf 102266661453852)) (node (lf 1324114368157466630) (lf 5973385241) (lf 3490145) (lf 109963377180726))) (node (node (node (lf 10268778631) (lf 1004399483054063624) (lf 10268778631) (lf 10268778631)) (lf 1107989974220161190) (lf 7047274535) (lf 13087752250)) (node (node (lf 97316511015053) (lf 720652915320127496) (lf 97316511015053) (lf 97316511015053)) (lf 5302198343) (lf 2007157) (lf 12080840728)) (node (lf 2080612379) (lf 53331750395977) (lf 3178789) (lf 954875276826345500)) (node (lf 1044931881714614408) (lf 1007643) (lf 3342701) (lf 13690830912)))) (node (node (node (node (lf 1138821) (lf 1032312) (lf 1138821) (lf 1138821)) (lf 1062946280693907620) (lf 1810645) (lf 3506559)) (node (node (lf 15944059559941) (lf 122605076414478) (lf 15944059559941) (lf 15944059559941)) (lf 4362559517) (lf 16040960235) (lf 107214598045750)) (node (node (lf 1220629) (lf 936839992696242214) (lf 1220629) (lf 1220629)) (lf 8560262142083443769540) (lf 13872496543862660726840) (lf 918817891968090136)) (node (lf 8191210140627843104918) (lf 134704470204565) (lf 3424567) (lf 1474732))) (node (node (node (lf 4630814725) (lf 900819985864589366) (lf 4630814725) (lf 4630814725)) (lf 11289920815357025861650) (lf 1892581) (lf 13087703068)) (node (node (lf 43432789794823) (lf 122606552809508) (lf 43432789794823) (lf 43432789794823)) (lf 12819316894) (lf 15906480301) (lf 116561319559252)) (node (node (lf 3691175955) (lf 936856485370658884) (lf 3691175955) (lf 3691175955)) (lf 42336231399437) (lf 14093884496544365527102) (lf 1474588)) (node (lf 160531180961796) (lf 1777815) (lf 3375445) (lf 12215287862))) (node (node (node (lf 9597689991) (lf 109959216431168) (lf 9597689991) (lf 9597689991)) (lf 134152566751380) (lf 7315693605) (lf 107214598930486)) (node (node (lf 44531361898509) (lf 1004410480854859824) (lf 44531361898509) (lf 44531361898509)) (lf 55531042054213) (lf 1941737) (lf 927820693310537744)) (node (lf 10330573028832560988180) (lf 100948774286038799349235726) (lf 3375385) (lf 12080627740)) (node (lf 15503515783) (lf 8120901705) (lf 3195235) (lf 12214599734))) (node (node (node (lf 10268778629) (lf 122606285062156) (lf 10268778629) (lf 10268778629)) (lf 35737953558553) (lf 16577798375) (lf 1597504)) (node (node (lf 88520417976457) (lf 936836692550746120) (lf 88520417976457) (lf 88520417976457)) (lf 15503794375) (lf 16443662549) (lf 109961363914776)) (node (lf 10671579283) (lf 14027448521) (lf 3326245) (lf 8456503324)) (node (lf 1342130966965346338) (lf 1810587) (lf 3482023) (lf 983104)))) (node (node (node (node (lf 1204359) (lf 109963242963008) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 1040479) (lf 107212584484888)) (node (node (lf 95117487743109) (lf 1062972117538930708) (lf 95117487743109) (lf 95117487743109)) (lf 35738356244511) (lf 9224444023324234301610) (lf 112161125400640)) (node (node (lf 46731190509573) (lf 96767761121328) (lf 46731190509573) (lf 46731190509573)) (lf 8560262142083443769480) (lf 8523833403) (lf 900803494800850968)) (node (lf 88521357598865) (lf 9003002017000365523092) (lf 3277117) (lf 13423181896))) (node (node (node (lf 10000375941) (lf 954865381221597242) (lf 10000375941) (lf 10000375941)) (lf 102816485367955) (lf 1990887) (lf 116561319460892)) (node (node (lf 113809185431687) (lf 1062972118612672548) (lf 113809185431687) (lf 113809185431687)) (lf 4362543153) (lf 69826438324303) (lf 810734804009205776)) (node (node (lf 10268893331) (lf 1062977066146562152) (lf 10268893331) (lf 10268893331)) (lf 100344237589254090412032012) (lf 3252619) (lf 13422362652)) (node (lf 11611185285) (lf 1826967) (lf 3359067) (lf 13691682892))) (node (node (node (lf 1122313) (lf 113256140750912) (lf 1122313) (lf 1122313)) (lf 34638441930775) (lf 15638241477) (lf 1474595)) (node (node (lf 26939175837705) (lf 1071979318672736304) (lf 26939175837705) (lf 26939175837705)) (lf 117111747322053) (lf 1908945) (lf 900803493189877784)) (node (lf 119307817394313) (lf 8781650092566125265038) (lf 3522841) (lf 954863182198259740)) (node (lf 15637733541) (lf 14564270233) (lf 3342691) (lf 109963645616186))) (node (node (node (lf 13490069641) (lf 122604942196748) (lf 13490069641) (lf 13490069641)) (lf 1531963) (lf 15503777959) (lf 14228676692)) (node (node (lf 114909770817673) (lf 87970325921804) (lf 114909770817673) (lf 114909770817673)) (lf 1646665) (lf 16443416757) (lf 10201530392)) (node (lf 12550627467) (lf 114912724066449) (lf 3326247) (lf 102265185058846)) (node (lf 1053944578930204834) (lf 2056395) (lf 3408249) (lf 13422559304)))) (node (node (node (node (lf 1597579) (lf 109963243159624) (lf 1597579) (lf 1597579)) (lf 11879686289) (lf 12986944728738600517712) (lf 98966986489880)) (node (node (lf 918813498284261508) (lf 14966587448) (lf 918813498284261508) (lf 918813498284261508)) (lf 69823350956063) (lf 200118431989836) (lf 10939777088)) (node (node (lf 99516071190661) (lf 97867272749106) (lf 99516071190661) (lf 99516071190661)) (lf 7181279307) (lf 16846315707) (lf 954846692342661144)) (node (lf 303139) (lf 778263) (lf 3522881) (lf 1409120))) (node (node (node (lf 13221666949) (lf 954865384040333370) (lf 13221666949) (lf 13221666949)) (lf 8929043885775664726162) (lf 1990851) (lf 13087260700)) (node (node (lf 711647915559436422) (lf 1004407181917274154) (lf 711647915559436422) (lf 711647915559436422)) (lf 581699) (lf 16040911055) (lf 102264245534736)) (node (node (lf 10671546515) (lf 1062942977796014122) (lf 10671546515) (lf 10671546515)) (lf 130305886822541) (lf 3547567) (lf 786460)) (node (lf 99517413499013) (lf 9076798002143725928598) (lf 3375457) (lf 1474680))) (node (node (node (lf 9740205143287027277830) (lf 116556286394452) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 93696104703966975552176150) (lf 16443547813) (lf 13087719478)) (node (node (lf 10035389090457605750796) (lf 1071979319612260414) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8412634141899923931268) (lf 7986896947) (lf 86871619387416)) (node (lf 972861642219094152) (lf 53331750412365) (lf 3440927) (lf 102261024309276)) (node (lf 15637717129) (lf 1007699) (lf 3178861) (lf 12483035194))) (node (node (node (lf 80396297311661228071944203) (lf 1004417075508805644) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8254873651) (lf 1908967) (lf 983107)) (node (node (lf 7674638256168252850312) (lf 936836692953399310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 57729259970569) (lf 8523800691) (lf 819738699360550936)) (node (lf 1946329101) (lf 696403) (lf 3178801) (lf 10604183582)) (node (lf 130304007577771) (lf 1810525) (lf 3539321) (lf 116562057658446))))) (node (node (node (node (node (lf 90117) (lf 14228111444) (lf 90117) (lf 90117)) (lf 130304007577741) (lf 6241820701) (lf 3383707)) (node (node (lf 11476787339) (lf 122606285078542) (lf 11476787339) (lf 11476787339)) (lf 1126004372998078618) (lf 8255299691) (lf 13087703104)) (node (node (lf 3422773267) (lf 90170691354660) (lf 3422773267) (lf 3422773267)) (lf 128107132035269) (lf 66528306077753) (lf 837753100017549336)) (node (lf 10551960982613777399822) (lf 102762974726248130400632900) (lf 3195187) (lf 954849988058808350))) (node (node (node (lf 2483134469) (lf 7822257256844736544822) (lf 2483134469) (lf 2483134469)) (lf 63225878470707) (lf 876645) (lf 286748)) (node (node (lf 43431850270731) (lf 1004393987374891044) (lf 43431850270731) (lf 43431850270731)) (lf 105015911309471) (lf 15906676909) (lf 927853686511222860)) (node (node (lf 2080579607) (lf 127554087092280) (lf 2080579607) (lf 2080579607)) (lf 13893197963) (lf 137455329968348) (lf 100067101294620)) (node (lf 1368227) (lf 1827033) (lf 3391821) (lf 109962706288712))) (node (node (node (lf 2617368583) (lf 927851479636181056) (lf 2617368583) (lf 2617368583)) (lf 134702322458773) (lf 7047258181) (lf 1409187)) (node (node (lf 1187857) (lf 950363986791481392) (lf 1187857) (lf 1187857)) (lf 46734412161093) (lf 1958121) (lf 9664708624)) (node (node (lf 1253401) (lf 1062953972912341048) (lf 1253401) (lf 1253401)) (lf 61028331806735) (lf 3358987) (lf 112162266251292)) (node (lf 10847144912192639614982) (lf 6510288969) (lf 3514795) (lf 112162400469046))) (node (node (node (lf 110511187370119) (lf 1062972116733624328) (lf 110511187370119) (lf 110511187370119)) (lf 1107989974220161174) (lf 7449927719) (lf 524323)) (node (node (lf 88520417992841) (lf 720654014831771656) (lf 88520417992841) (lf 88520417992841)) (lf 5302181895) (lf 66528306159701) (lf 100065759117336)) (node (lf 3959660571) (lf 53331750395921) (lf 3195173) (lf 112156629106716)) (node (lf 127555161342088) (lf 104576584825608356753915930) (lf 3162479) (lf 13825065024)))) (node (node (node (node (lf 1335429) (lf 837769598329110582) (lf 1335429) (lf 1335429)) (lf 8707655931444491223180) (lf 1810637) (lf 13087260707)) (node (node (lf 42333143965709) (lf 1004407180038225934) (lf 42333143965709) (lf 42333143965709)) (lf 21206925370) (lf 15906726059) (lf 107214598553654)) (node (node (lf 15944596496403) (lf 801734202898137130) (lf 15944596496403) (lf 15944596496403)) (lf 7969930299079227113608) (lf 2056315) (lf 954846689523925016)) (node (lf 8191210140627843104910) (lf 9003002018649834406084) (lf 3506487) (lf 12215222326))) (node (node (node (lf 9463472261) (lf 918834384642506806) (lf 9463472261) (lf 9463472261)) (lf 102816619602099) (lf 1925349) (lf 107214597963804)) (node (node (lf 87420906365067) (lf 1004407181514620964) (lf 87420906365067) (lf 87420906365067)) (lf 12819284126) (lf 15906676909) (lf 116561319805012)) (node (node (lf 2080563207) (lf 1044949473497514064) (lf 2080563207) (lf 2080563207)) (lf 59928820162629) (lf 14093884494345342271550) (lf 12214255644)) (node (lf 160535408844834) (lf 1728711) (lf 3391829) (lf 12483723322))) (node (node (node (lf 11208302727) (lf 109959619084352) (lf 11208302727) (lf 11208302727)) (lf 1098977826827436180) (lf 7852564549) (lf 109964250415176)) (node (node (lf 26939175854089) (lf 1004417077924724784) (lf 26939175854089) (lf 26939175854089)) (lf 55531042086981) (lf 15906709713) (lf 79172890787856)) (node (lf 10330573028832560988168) (lf 8781650092566125297862) (lf 3408153) (lf 837769590141796380)) (node (lf 127005875298439) (lf 8120901657) (lf 3228003) (lf 12214796342))) (node (node (node (lf 110511187370117) (lf 1004392886252634124) (lf 110511187370117) (lf 110511187370117)) (lf 66524816023607) (lf 15638257831) (lf 13423370312)) (node (node (lf 114908697043081) (lf 855758700152291336) (lf 114908697043081) (lf 114908697043081)) (lf 13490512007) (lf 16443662517) (lf 113259898847256)) (node (lf 10671579275) (lf 114912858284177) (lf 3162407) (lf 11544018974)) (node (lf 1342130965958639626) (lf 1827019) (lf 3178869) (lf 1032256)))) (node (node (node (node (lf 1597575) (lf 112162266251328) (lf 1597575) (lf 1597575)) (lf 167130062790672) (lf 778271) (lf 10200834072)) (node (node (lf 112711552868493) (lf 122606553661476) (lf 112711552868493) (lf 112711552868493)) (lf 69823350956091) (lf 1941613) (lf 112163272884288)) (node (node (lf 10182728842672787832836) (lf 855780696961564720) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8560262142083443753096) (lf 2056435) (lf 900803496814116888)) (node (lf 10805821592) (lf 729159) (lf 3350935) (lf 13691617356))) (node (node (node (lf 11074117765) (lf 900822186498523194) (lf 11074117765) (lf 11074117765)) (lf 133603213615283) (lf 1892547) (lf 6442737692)) (node (node (lf 113810124972175) (lf 1071979317867429924) (lf 113810124972175) (lf 113810124972175)) (lf 1441187619047669808) (lf 69826438291535) (lf 11543904272)) (node (node (lf 10671562903) (lf 1099008062188847212) (lf 10671562903) (lf 10671562903)) (lf 100344827939109294114947084) (lf 3285391) (lf 13690830876)) (node (lf 15369347237) (lf 2023623) (lf 3391835) (lf 13825900622))) (node (node (node (lf 40133852274697) (lf 116556688949312) (lf 40133852274697) (lf 40133852274697)) (lf 93694038668630720082395158) (lf 15906676933) (lf 1474723)) (node (node (lf 44533509398541) (lf 1099000916437008432) (lf 44533509398541) (lf 44533509398541)) (lf 125907840344261) (lf 1712305) (lf 918817891967795224)) (node (lf 720660063086346376) (lf 8781650092016033906830) (lf 3391773) (lf 100062001020956)) (node (lf 11879637129) (lf 761931) (lf 3211625) (lf 112162668904506))) (node (node (node (lf 13490135177) (lf 950363984375562252) (lf 13490135177) (lf 13490135177)) (lf 4228341811) (lf 1908841) (lf 1597536)) (node (node (lf 6493974569610265067656) (lf 936836692819181580) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 57729259987013) (lf 2023543) (lf 10201579544)) (node (lf 837756402512576650) (lf 14027432081) (lf 3162411) (lf 10603724830)) (node (lf 1053936882281627786) (lf 1663131) (lf 3424633) (lf 113263388508236)))) (node (node (node (node (lf 1597587) (lf 109963243405384) (lf 1597587) (lf 1597587)) (lf 1450157) (lf 1585320401457348696) (lf 837753097467224088)) (node (node (lf 918828891648401546) (lf 122608298491966) (lf 918828891648401546) (lf 918828891648401546)) (lf 34638576148511) (lf 1941739) (lf 13087260736)) (node (node (lf 117108257235077) (lf 855781796473192498) (lf 117108257235077) (lf 117108257235077)) (lf 13893214411) (lf 16846250171) (lf 83570937561112)) (node (lf 319523) (lf 581655) (lf 3547567) (lf 1409144))) (node (node (node (lf 13221798021) (lf 102262635233338) (lf 13221798021) (lf 13221798021)) (lf 8929061900174174208146) (lf 8929278100447367282850) (lf 13087522846)) (node (node (lf 7600770206283894702214) (lf 1004410480452206634) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1614019) (lf 131407344877774) (lf 9664200720)) (node (node (lf 12282159251) (lf 8560145030894435418160) (lf 12282159251) (lf 12282159251)) (lf 8707854109071898132676) (lf 3178761) (lf 983068)) (node (lf 125906229502117) (lf 6510288981) (lf 3408225) (lf 1474686))) (node (node (node (lf 9740205143287027277828) (lf 116556689047636) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 93696104730989123407757334) (lf 15369543845) (lf 12482723875)) (node (node (lf 10035389090457605750792) (lf 1062972120760156228) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8412670170696942895236) (lf 8255332403) (lf 11543969816)) (node (lf 972865490711134344) (lf 44535523155985) (lf 3473695) (lf 102263037575196)) (node (lf 15637815433) (lf 679963) (lf 3195245) (lf 12483231802))) (node (node (node (lf 9597722763) (lf 1044957718492545036) (lf 9597722763) (lf 9597722763)) (lf 105015911276715) (lf 1908965) (lf 1597560)) (node (node (lf 7674638256168252833928) (lf 855761998687174670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 57729796874249) (lf 8523800631) (lf 7379517368183718068248)) (node (lf 10478164980977407000588) (lf 1745107) (lf 3211569) (lf 10604232734)) (node (lf 95119232770189) (lf 6510321749) (lf 3187075) (lf 13825212494))))) (node (node (node (node (node (lf 90119) (lf 983136) (lf 90119) (lf 90119)) (lf 130303739076749) (lf 6241755165) (lf 3441023)) (node (node (lf 13624500363) (lf 1004392886386851854) (lf 13624500363) (lf 13624500363)) (lf 1126004372998013082) (lf 7449960523) (lf 12080930936)) (node (node (lf 10403094675) (lf 936838893184614436) (lf 10403094675) (lf 10403094675)) (lf 114912455598217) (lf 13872496543863466164312) (lf 837753101628162072)) (node (lf 10551960982613777367054) (lf 102762089264516544363790356) (lf 3277107) (lf 954849990474891294))) (node (node (node (lf 4630618117) (lf 837769592691966006) (lf 4630618117) (lf 4630618117)) (lf 11289668611578869858322) (lf 876647) (lf 548892)) (node (node (lf 43432789811215) (lf 1004396186398179364) (lf 43432789811215) (lf 43432789811215)) (lf 12819316918) (lf 1941709) (lf 112163273048140)) (node (node (lf 3691192343) (lf 129753110380600) (lf 3691192343) (lf 3691192343)) (lf 8634004080183119200394) (lf 14093884496544902529118) (lf 116559775957020)) (node (lf 1400995) (lf 1777863) (lf 3359055) (lf 116559776055380))) (node (node (node (lf 2617434119) (lf 954873077803057216) (lf 2617434119) (lf 2617434119)) (lf 99517749035156) (lf 7047258149) (lf 1409091)) (node (node (lf 9346855575561) (lf 1004407182319927344) (lf 9346855575561) (lf 9346855575561)) (lf 55530505183301) (lf 1958097) (lf 98965710700560)) (node (lf 10330428896601853558792) (lf 61028197556239) (lf 3522833) (lf 116560312827932)) (node (lf 12282290311) (lf 8120967257) (lf 3539297) (lf 113261912113206))) (node (node (node (lf 84122371432581) (lf 1004380791624548364) (lf 84122371432581) (lf 84122371432581)) (lf 1107986125593821334) (lf 6912794663) (lf 1335360)) (node (node (lf 97317584773263) (lf 792721504474628104) (lf 97317584773263) (lf 97317584773263)) (lf 98531217785703672605851654) (lf 66528306045013) (lf 102264782405656)) (node (lf 2080595987) (lf 53331750363153) (lf 3227941) (lf 112158642372636)) (node (lf 127555161325704) (lf 1827037) (lf 3244399) (lf 14227767360)))) (node (node (node (node (lf 1597573) (lf 100067638247478) (lf 1597573) (lf 1597573)) (lf 1062946280693907596) (lf 794719) (lf 107212047613968)) (node (node (lf 95117487743115) (lf 1004396185324437524) (lf 95117487743115) (lf 95117487743115)) (lf 21206876188) (lf 16040943787) (lf 900822184887795747)) (node (node (lf 46731190509587) (lf 855777398426681386) (lf 46731190509587) (lf 46731190509587)) (lf 8560226109437932765320) (lf 8523833459) (lf 83570937298968)) (node (lf 8191210140627843072142) (lf 8117540287063797563540) (lf 3195197) (lf 12483657786))) (node (node (node (lf 10000343173) (lf 100063611715638) (lf 10000343173) (lf 10000343173)) (lf 100617462112403) (lf 1876131) (lf 13086752796)) (node (node (lf 113809185431691) (lf 1004417077119418404) (lf 113809185431691) (lf 113809185431691)) (lf 4362592313) (lf 15906480301) (lf 13087260768)) (node (node (lf 3691241495) (lf 1062963872007028816) (lf 3691241495) (lf 3691241495)) (lf 59928820162573) (lf 115457101795695841518534718) (lf 12482723868)) (node (lf 1315106069256880132) (lf 1827015) (lf 3359063) (lf 1474624))) (node (node (node (lf 11208351879) (lf 112158239719488) (lf 11208351879) (lf 11208351879)) (lf 134152566636692) (lf 7852564517) (lf 116561320181844)) (node (node (lf 44531361898505) (lf 1044957720908464176) (lf 44531361898505) (lf 44531361898505)) (lf 46734412128261) (lf 1941713) (lf 79173293441040)) (node (lf 10330573028832560971784) (lf 8191291231262545068174) (lf 3424537) (lf 900819985864507420)) (node (lf 1035927981061849222) (lf 14564368585) (lf 3260771) (lf 12214845494))) (node (node (node (lf 10268844169) (lf 1004393985764278284) (lf 10268844169) (lf 10268844169)) (lf 66524279136281) (lf 16040911015) (lf 13691805772)) (node (node (lf 97317584773261) (lf 720654015100207116) (lf 97317584773261) (lf 97317584773261)) (lf 15503843527) (lf 16443547861) (lf 116558433779736)) (node (lf 12550660251) (lf 14027448465) (lf 3211559) (lf 12080889886)) (node (lf 102815948431499) (lf 2056415) (lf 3252619) (lf 113263120072776)))) (node (node (node (node (lf 1204363) (lf 113261777895488) (lf 1204363) (lf 1204363)) (lf 20401618993) (lf 1827023) (lf 10201096216)) (node (node (lf 112711552835717) (lf 122607358967856) (lf 112711552835717) (lf 112711552835717)) (lf 35738356211743) (lf 200118431989860) (lf 116559171977280)) (node (node (lf 99516071190675) (lf 936845490254381104) (lf 99516071190675) (lf 99516071190675)) (lf 1663051) (lf 2056427) (lf 954846690329395224)) (node (lf 10805821584) (lf 974937) (lf 3375425) (lf 13825835086))) (node (node (node (lf 13221601413) (lf 954865382027067450) (lf 13221601413) (lf 13221601413)) (lf 102816619585683) (lf 1990891) (lf 6442999836)) (node (node (lf 113810124955787) (lf 1004399485067329574) (lf 113810124955787) (lf 113810124955787)) (lf 1597507) (lf 1648378493627318350) (lf 12080775184)) (node (node (lf 10268893319) (lf 7010555471708161441828) (lf 10268893319) (lf 10268893319)) (lf 121510062301325) (lf 3293443) (lf 13825064988)) (node (lf 12148056197) (lf 1630359) (lf 3440987) (lf 14228553812))) (node (node (node (lf 9739988966106397196292) (lf 8456699968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 93696104730989123407855654) (lf 15906676901) (lf 1474627)) (node (node (lf 10035244958226898321416) (lf 116011227922488) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 125908377215173) (lf 1071986469257216176) (lf 954846689523630104)) (node (lf 7969714099905612644488) (lf 1712209) (lf 3359007) (lf 918836583665713180)) (node (lf 15637733513) (lf 1007709) (lf 3228009) (lf 113262180548666))) (node (node (node (lf 7379382255801213173892) (lf 1004407179904008204) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228341803) (lf 66527500755017) (lf 983075)) (node (node (lf 7674638247921714299016) (lf 936825693676175372) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 57729259986953) (lf 8523817079) (lf 837768496938434584)) (node (lf 1946378261) (lf 14027399313) (lf 3195179) (lf 116558836432926)) (node (lf 1053944578863022218) (lf 2056347) (lf 3449251) (lf 116561923440716)))) (node (node (node (node (lf 7158066364012550996100) (lf 12080578656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879686289) (lf 1585320401457348688) (lf 837753098071392280)) (node (node (lf 918828891447050372) (lf 122609506451536) (lf 918828891447050372) (lf 918828891447050372)) (lf 69823216705591) (lf 15906726061) (lf 918844288233209928)) (node (node (lf 117110136316053) (lf 104464342564920) (lf 117110136316053) (lf 117110136316053)) (lf 15772262603) (lf 2056437) (lf 10603446300)) (node (lf 352291) (lf 974871) (lf 3342661) (lf 1409150))) (node (node (node (lf 1105927) (lf 102263037886522) (lf 1105927) (lf 1105927)) (lf 8929061901273685835922) (lf 1876069) (lf 954852741804097566)) (node (node (lf 927828394321764490) (lf 1099000916034355242) (lf 927828394321764490) (lf 927828394321764490)) (lf 1630403) (lf 16040960233) (lf 113259361976336)) (node (node (lf 10671546503) (lf 8707718983484380266544) (lf 10671546503) (lf 10671546503)) (lf 8707854109071898132620) (lf 3211529) (lf 1032220)) (node (lf 8412526040113556504708) (lf 5973385289) (lf 3440993) (lf 102266795671606))) (node (node (node (lf 84122371432583) (lf 1004379691844468744) (lf 84122371432583) (lf 84122371432583)) (lf 105015642841255) (lf 1892455) (lf 12483584058)) (node (node (lf 79724190736521) (lf 1062977070374420584) (lf 79724190736521) (lf 79724190736521)) (lf 8412670172895966150788) (lf 16443662515) (lf 837764098891923480)) (node (lf 972865490711117960) (lf 53331750412361) (lf 3490079) (lf 109957605818396)) (node (lf 96768164659336) (lf 1007691) (lf 3244397) (lf 12483280954))) (node (node (node (lf 10403029131) (lf 1062972117002059788) (lf 10403029131) (lf 10403029131)) (lf 105015911211163) (lf 1908937) (lf 1597566)) (node (node (lf 1204243) (lf 936836693356052500) (lf 1204243) (lf 1204243)) (lf 99135754527527676485877828) (lf 16577880247) (lf 7822239225953552613400)) (node (lf 1302559) (lf 1728707) (lf 3244337) (lf 98966650683422)) (node (lf 130303739125925) (lf 6510321741) (lf 3219847) (lf 13825458254))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1032288) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 792728653582860428) (lf 14832804045) (lf 3473791)) (node (node (lf 1155085) (lf 1004399483456716814) (lf 1155085) (lf 1155085)) (lf 1126002723126591642) (lf 7449960491) (lf 13087703166)) (node (node (lf 7748434236364146507923) (lf 1062939682751217700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128106595131529) (lf 13872496543863466033208) (lf 837753102030815256)) (node (lf 8191075032088930599054) (lf 102762974726248130400632852) (lf 3359031) (lf 954849990877544478))) (node (node (node (lf 2483200005) (lf 837769594302578742) (lf 2483200005) (lf 2483200005)) (lf 11289920815357227327522) (lf 106994141370981130044981282) (lf 1597468)) (node (node (lf 43432789794827) (lf 1004399484933111844) (lf 43432789794827) (lf 43432789794827)) (lf 105015844192414) (lf 1941677) (lf 112163273293900)) (node (node (lf 2080563219) (lf 130852622024760) (lf 2080563219) (lf 2080563219)) (lf 1679437) (lf 14093884496544902398014) (lf 11543511068)) (node (lf 1466531) (lf 2023641) (lf 3457359) (lf 11543707744))) (node (node (node (lf 4765048839) (lf 109957605818432) (lf 4765048839) (lf 4765048839)) (lf 134152566751396) (lf 7315693637) (lf 12081004707)) (node (node (lf 26939175854093) (lf 950367285326413872) (lf 26939175854093) (lf 26939175854093)) (lf 42336097181701) (lf 1958065) (lf 900799095143661584)) (node (lf 10330573011789929414664) (lf 100949364644900102929465414) (lf 3277077) (lf 12080381980)) (node (lf 15503646887) (lf 6510288921) (lf 3162467) (lf 116560447045686))) (node (node (node (lf 9731907717) (lf 1004384090159480844) (lf 9731907717) (lf 9731907717)) (lf 1107989974220062870) (lf 16040927463) (lf 548928)) (node (node (lf 114909770817679) (lf 87970057486344) (lf 114909770817679) (lf 114909770817679)) (lf 13893181639) (lf 1675405039932162148) (lf 10201071640)) (node (lf 3959676955) (lf 14027448525) (lf 3260709) (lf 116554675683356)) (node (lf 1400875) (lf 1810635) (lf 3285391) (lf 786496)))) (node (node (node (node (lf 1138823) (lf 102266661765178) (lf 1138823) (lf 1138823)) (lf 1062946280693858444) (lf 778319) (lf 13087408144)) (node (node (lf 112711552835723) (lf 1004399483859370004) (lf 112711552835723) (lf 112711552835723)) (lf 1564735) (lf 15772246187) (lf 109962102112320)) (node (node (lf 46731190542357) (lf 801737501433020464) (lf 46731190542357) (lf 46731190542357)) (lf 8560262138234951729288) (lf 8523833451) (lf 83571339952152)) (node (lf 8191210140077751713934) (lf 9003002018649834406036) (lf 3244349) (lf 1409088))) (node (node (node (lf 13221568645) (lf 918836583665762362) (lf 13221568645) (lf 13221568645)) (lf 133602945179827) (lf 1925351) (lf 112163272884252)) (node (node (lf 87420906365063) (lf 1044957720103157796) (lf 87420906365063) (lf 87420906365063)) (lf 4362592305) (lf 1957999) (lf 9663905808)) (node (node (lf 3691175943) (lf 1071971071261786192) (lf 3691175943) (lf 3691175943)) (lf 100344827939109294114947140) (lf 3227907) (lf 524316)) (node (lf 12148121765) (lf 2023647) (lf 3424599) (lf 13423247432))) (node (node (node (lf 7305658333200028598407) (lf 112158642372672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1499191) (lf 6778560549) (lf 13087637600)) (node (node (lf 44533509398543) (lf 1062972119417978928) (lf 44533509398543) (lf 44533509398543)) (lf 97926681079912863791333380) (lf 1941681) (lf 10200776728)) (node (lf 88520954912905) (lf 8781650092566125297806) (lf 3490073) (lf 918834384642424860)) (node (lf 11879637157) (lf 14564368537) (lf 3309923) (lf 12482773050))) (node (node (node (lf 110511187435657) (lf 1004399483322499084) (lf 110511187435657) (lf 110511187435657)) (lf 66524816023577) (lf 16577781927) (lf 13826023502)) (node (node (lf 114909770817677) (lf 792721504743063564) (lf 114909770817677) (lf 114909770817677)) (lf 13893165191) (lf 16443547829) (lf 10201333784)) (node (lf 12550627475) (lf 14027432137) (lf 3227943) (lf 100066161770526)) (node (lf 129205167038635) (lf 1826971) (lf 3375481) (lf 116561655005256)))) (node (node (node (node (lf 1335435) (lf 12080627776) (lf 1335435) (lf 1335435)) (lf 20401496080) (lf 1826975) (lf 13087473688)) (node (node (lf 774698310208405636) (lf 14161281080) (lf 774698310208405636) (lf 774698310208405636)) (lf 69823350956087) (lf 1639370194860933196) (lf 116561319460928)) (node (node (lf 117108257235091) (lf 1062946279820984368) (lf 117108257235091) (lf 117108257235091)) (lf 5302231115) (lf 2056379) (lf 954846691940007960)) (node (lf 10805772432) (lf 729111) (lf 3506497) (lf 14228488276))) (node (node (node (lf 11074183301) (lf 954865383637680186) (lf 11074183301) (lf 11074183301)) (lf 133603213631667) (lf 1925315) (lf 13087014940)) (node (node (lf 113810124955783) (lf 1004399485335765034) (lf 113810124955783) (lf 113810124955783)) (lf 565315) (lf 16040943823) (lf 100065222246416)) (node (node (lf 12282175639) (lf 855774093315080228) (lf 12282175639) (lf 12282175639)) (lf 130306155323533) (lf 3350935) (lf 14227767324)) (node (lf 15369412773) (lf 2023575) (lf 3318163) (lf 1474656))) (node (node (node (lf 79791760533807327459983364) (lf 954873078608461896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 93696104730989123407855638) (lf 16443547845) (lf 1597620)) (node (node (lf 10035389073414974177288) (lf 122608297689144) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 117111747289221) (lf 7852679219) (lf 83571339657240)) (node (lf 972865490711134356) (lf 44535523156041) (lf 3408159) (lf 954865381221548060)) (node (lf 11879620745) (lf 761883) (lf 3342697) (lf 116560715481146))) (node (node (node (lf 2885804043) (lf 1004410478438940684) (lf 2885804043) (lf 2885804043)) (lf 3959840811) (lf 1621353597059760200) (lf 1335416)) (node (node (lf 7674638256168252850316) (lf 792721504877281294) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 44535120437257) (lf 8121147447) (lf 900818891721736216)) (node (lf 1946378253) (lf 941365585509941392) (lf 3244331) (lf 10603986974)) (node (lf 97318390292621) (lf 9224371956932425629850) (lf 3506553) (lf 13691240524)))) (node (node (node (node (lf 2483101701) (lf 12080627808) (lf 2483101701) (lf 2483101701)) (lf 1450129) (lf 1585320401457315920) (lf 107212584779800)) (node (node (lf 918828891648401540) (lf 129757338665068) (lf 918828891648401540) (lf 918828891648401540)) (lf 69823216705567) (lf 1941733) (lf 927851487487967304)) (node (node (lf 954846693886673028) (lf 107762877497400) (lf 954846693886673028) (lf 954846693886673028)) (lf 13758980235) (lf 2007277) (lf 954849988058529820)) (node (lf 417827) (lf 103367511432038938879508502) (lf 3293511) (lf 100067101638710))) (node (node (node (lf 1006706695) (lf 102263038083130) (lf 1006706695) (lf 1006706695)) (lf 99517816152213) (lf 7315726437) (lf 954870333990141982)) (node (node (lf 927828394321764486) (lf 1004400585250062384) (lf 927828394321764486) (lf 927828394321764486)) (lf 1663171) (lf 1958125) (lf 116557896908816)) (node (node (lf 12282224791) (lf 882809985133166648) (lf 12282224791) (lf 12282224791)) (lf 8707854107422429315212) (lf 3227913) (lf 100067638165532)) (node (lf 1368103) (lf 8120901717) (lf 3473761) (lf 12214337590))) (node (node (node (lf 9731907719) (lf 1004392885984198664) (lf 9731907719) (lf 9731907719)) (lf 855784546461073558) (lf 7449944167) (lf 12482797626)) (node (node (lf 88520417992845) (lf 1099008066416705644) (lf 88520417992845) (lf 88520417992845)) (lf 1630279) (lf 9224480056519836713138) (lf 900814493675225112)) (node (lf 1269787) (lf 53331750412305) (lf 3522847) (lf 109959619084316)) (node (lf 127555161342116) (lf 614427) (lf 3260781) (lf 13422362688))) (node (node (node (lf 11476770955) (lf 1071979316256817164) (lf 11476770955) (lf 11476770955)) (lf 855786745484361882) (lf 1925227) (lf 100067639058486)) (node (node (lf 3422724115) (lf 855765297222058004) (lf 3422724115) (lf 3422724115)) (lf 99135164195684672269221896) (lf 16577781943) (lf 7379535382582227583000)) (node (lf 10551960965571011592206) (lf 1990867) (lf 3326257) (lf 98966650732574)) (node (lf 130303739125901) (lf 6510321693) (lf 3416479) (lf 14227865684))))))
set_option maxRecDepth 524288 in
private def p15286 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb922d8c5fb0b6116ce2fd85e2884f173421345b18b8e109a2d7c5cf084d167e2e4842687c716d41f145438b620f8a297c5b307c50e7e2d7839e85cb167c17240798a8601e2003c52f000d276627a851102ce27620e1c4610336070a4cdc12d0303104c0c04419881a10624b9c3cd080e266a295c4110a55253627b894c9297104c4a542d588120b520d6c4170359026e0d1809a884b06742124955834a25ca189c1a30625137e0d28954837b06840de42db85760b6a1bfc37f09bd041e1c08106839b068c0e6439186f60e421c6c37b07190c9615f832485b30aec16c434d882a0d320fac1a503e907c60d281f083e706940f9434f882a0d3a1a5c41506950d4620a835086a710541a9423d834e08f211cc1a70471063620b818c830f105c0c34951882e25420c4c4170311062e20b818a93ab0a8c4ea47a1882e1e824fcc13102a9063e20b818e85d30ba41dc49f786360cf24fac9a900390b561bd84ed05a926a620b89a893e704dc0ac4595881a16524f8c0ab015e007220dc40d083527be2098123030127b628a8513087527ae1f483f50a4516862fa85a0828b26ec0a2449b893e126c21d49e985121e324f3c5090bde180630184110c02149a4f2c51108220a7427d852693570ffc2888163053e0e564d58397072a0a024f1c4f70a110e3e1e7838e870b0de41c249e18806277e08789868acf104c2b349dd873a1422180c2e10601274620289d0823f00dc08f4535800e16dc29a49db87fe05842afc4130abd0e3e278838e8aeb048c0a444f3882613cc1ce857504c526de255878a928f104c15089468b370de408483868a8b166c2a245a58c061692245c517135d05360d2848a828b05341cb814493370dec4db454f86f6153a1c5c40d13350b5616a838a8b030dec20484f10b0127161e089c4871f0dec204838e82af04cc20b8191030e056c0ab80ab022a272a4cdc99b1385276614f828188220a024ebc5f10a0d275620b813f02da063a4e9c4090a452746045817a876f0c6c1fb42618232007212fc25f076e0982140c2810301273e09b83cf02ad266620b89988acf06042b382b2936b02844da49cd80de25922f8c9610be1272e032805d003927261bc82c30705161e3018586934f0b842d6c6030b5a0e7a4cdc9a7056517a61f0899a8b33166c2cc45a78bd2169a4e3c10909c209224e2c10f0291270e1e283ff0835270620684f70a220a7429389a3083526c612a825b020208a21c7c11d071d265e11582488b870dfc1fb45c186da0d422cbc3c306ca10622cac3ff132d15562ca85970c06170c2aa85c1136206024dfc1150039157e4cb81230b8a06042cd855e8b1317d42c449bd87fe0f1c4cb8149137716f42a6c5f50a99179e30185e6935b26b42aa49b986f60e3a4dbc2d10715244e48e82b1122526d604380f29367170c2e0495392a605224d8c397083526be1158282935710444d549ad8c0616e22f3c4110bcd26ae20d85b90c06179e2aa86010bcd26a60b580ab030d261e1e08379130d269e2e085c30b2d26960848244934716e44d0c6030c01267e20884fb052e149a4cec5b91291266e20884fb0542149a4ccc2a3027e25424cbc3c708352656209829102ce06024c9c40313230de41dd838712c625224c3c387029216ae2d585ff0a95179e0c0839d0a4d15762e1855c8aeb0a3c0c045538bfe154a2b5c5c10b8617da2b3c5550c0616520d6c13312a100a601481ac8a9f101c168838c88e309bc1e5814a88df11c423783b8813f17dc2e1854e813711ac4c340098136002404f4425890e159a210c043033215ac0e08421084a06ac4c885668ad706642b5856d0bf617f42b085750356108c2b345918bce16422b3c07703d5151e2a385e70acd15962b285ed0bba12524c8c5730ac110c62b7856085d70bac00e4011834e10bc21a81cd002208f200ac1a7001e00540e684310479263e0cc844d0355263601181a893170f341dc41a9833206a24b4c03912d117562f685d4931305c40b7801c930f01340e64985856208522c0c3cd071d15462fd85808a7314e42a845d98902117c24a84270bb217ec2e342dd85760b722f0c4270ada17f42e445378a6e17822b7c5fb0ad514c6298856e8ba3109c29b85d0930715ac2fd8578847700540f6823a8b0b17f42ba448b891607ca299c5330b09260615d803b08b60b624bfc2bb0076116c16d45738bf615ca4bec56d0b0717f42c1434188160d024bdc5dd12f317b42b245778aee121c2e5c5310b96109a4bbc6030aa902fe1cf85590bea16ba05ec0bd001e02fa4bac04108c207024b9c083091607d24b8c46d091212ea464c07f03ee025a463c8c9118e0ee2439c87310ea0ee24b7c2ab1155146e28d8519087525b63d0818f12d705ac00e431385d20bac0e6430d86260e94186496985760e2422b82dc92cf0f440ac496587a2056a4b1c5bb12c317fc2d5495f87fe05ec20c895d8aa617fc2dd495b862e0cc21ccc39d0732149a4acc5170a45255e18d833a92ab12340fa49538aaa180c2a442818a4e05762ae85c30c11054e0ae83a902a509fe14083f504fd1e8609c8169031d1c9e39382890f4112ae20981611295127624e84ab087525460b68188929f01cc187494d879609b4283494b852a251a4a4c40d07760fec20d4947825a0602040c3fd06c60cc203ec07d01020fda4a2c1990359) (q (ReplayFast.packedGroup 6 0x1f5623181c08bab105420b80bd0baa221235eca850551175620a84170ef61ff405286c28b6f06bc43584171126065407685b6853b0fbc1f684170b820aac1428417053916de07481e48b67105420b87710faa029435c4343835e0d0c435443f808611840e0434383ee229c03f8415082e10fc23388b30686228c23185b3110a02f406080c3007a260a2d9c0431306033c2db434388ce22cc0fb88a704aa221420a81d510be032c2d986bd068616de26888ac8b67119c459841501262a3c45683430fe61fec1b0847d0fd910fe0fb88a703fe22c44578a9104aa221454188b30902117c21f80c3042e15e42d984b5068622b407581e4887f22bc459845f114e22c4240843f082a175410b857d0af616dc26a45d5887e105406788ad11520ac410a857d0af616de2ea85b708ee125c178832706ed2a0e20a8a82952307dc0ef4a83891a2a0a233c415091a119c25d4a8f81de224a546c08309bd2a2e0b083ff02f52a261218a8782b2064a542c3ef07da2a122c5c3bb0b152a161158286950711b425d40bb809202ea2c2c5850425095620a841701060134060425384aa0e74129497b88922a0c4bd849694cf117c2228a671507008c4a245858b0a06724c1c217130607022fac0a506be17d40c144dd85c20d741a4423989ba08e253ac02b01ba29d2540c4b905da0d2a183c30708a200bc16d4a7f878608a22ecc43f0bb105561b6821d09a901961e78065023605520f8c1f103ea01fc1074a7d805e114418382d892db0d844b641b7836e13bc12345fb877617ea53dc5450b89292e525850894f3018400e446988d2140253bc3c50835291623e8a44816f0ff420c40b5816e02d400e4a7580f60262539c4e112e505060a084769493068c0d081e0946b04b427b83c50542292451a841a84b3066c0cf825882930f2c0a4415d854205744a34a7186ea11f418847a18f4204f40c785cf07e60bbc1a6413d876a04f41a68a6f864600722a7c3cd0a9d27c652e89f112d729740c6818b027a25aa536c06700be00720dec033037929ae1e3841a94d301c407c4a6788ee29962c9856892db0b0c1fd895b0b4625b2531c16d031529861d483b5061d15ae4a6856b0b29297e17780b1069910c622289450862070252dc07114b529760b48139031126061fd89808b5f05a42d749a7824a175a4afc13d12bd06c60d8801c881f103c4d349df880604944ef4a5b88fa0dd41864a59894e083a14ec29d0ede0a7c3de429d853a0a843b84715878a1c524a9c4a704110b76091895313dd00e601c82dc94af0f5420d4a558a56268c20c4715877e0f2c38a4a5388020e1a42cc3fb070d180638b83c710b1115627d82058c0210620dec455040a06f2528c1250291293e1618384949b141c525c56b083105360ff814c94930f5c1ea8280948f07bc21d45858b0a15ea471c8ed11c6034447b4a4585ce0da41884a4380e6290609b8964947f12944ab46018c0216e251ec40b1477129419d45cd86c6022c2e64a39821e175a51bc46b039928d650285b893370d9c1a745e9857e0fda2c5c3fb083105760ae852a8537252414d81670b7225dc4cd455d8b1616242ae82498c0a17a208fc16d09150416115848b0492091c082811e946700cc0de4a3189ea141a4a3c161128d28be1c185f18be21412516c39f0c09285650a817e8b1f172c2c7495d92ba106a515c5f71366106a514c13702b5289e173834a944b0f741994a239366107222bc03508ae0b6a2f9c2e10be525be1fd83bb06c20b0c4b7498193020e1a510c50312492836506852292af0d9c4ab4a1f80da054a50ec06d02b50dfe11b837e94370e941da8158943311f41ba821f061a079401c8a1788b60b722dfc5a70b7d28561cd834894270a6c0b3899a94230c2c1608384941f049413689c493af275c1c34a0d87e20cfa2adc5a70ab5166e270859a94170e742834a09806a0b6a18ec31d067508be27e822f06fd281e1f08526940b25dc4d085e98bd2251a501c43b14030c8425b834a938712dc21d409f9386027c4f149ff82da063a4fec51113f713d429349e384da278a4e1c12504da052a2e9c2e1069105062cf85d28277050409d49c1824605840bf496392c60e0a4dec3ff083605842dc897702fd26464d1841a930325842dd841a92df0e144b0896d8b7610624afc1390039180e0c3816d054917fe17c891e8bfb0c5c1a443df87be0d222fdc41912c60e1a2d7c139020d0e461c88981049914d629a85ae85cb0b942d745f592ee16e411445f3862e0d1a2f6c23f03a209922f1c16513dd176e18f801c86130b9c184413b827600722ebc40d1379155620685548b9f105c4b645cd881a257a2e4c3fb1321171e1e289c08b83105c4b74597882a170220fc40d0b2d00a62278028847710344e14017802e08ea0c1c413030508a6206841e844f067c1134225833e08a20f5c19f044907060cd81c0833b06740f541e9833a07a2167c2b7059d06ae0cc81aa8693103c1a4438786f20e1a1c1c37907051076206841c8a4f1044293417f882605fa0c2c413030914a620885288a4b1044292452d882214b21a3c40f068d001e2f680068a7f17b429f459f8bfa167a2c6c5fd0b19158e2fe85628b6f17f42ed439f8bea0e7a2dac5f50be514be2ff852e8b4717fc2d145438c06150a03cc60300f1164e2c985d68b3b164c2ce42e58b6e) (ReplayFast.packedGroup 6 0xec61e5826f0a110ebe0d781dc875b0af41be83b887130234048801c84630f3c08b89f8826308c4083c131020d07a626481bd03c904760d381a304c9016e09b81e902b5016608e8a1e80030164000805a867304dc50e432d86ea29a2191c411134216b41ec89fa86130fcc0c342fb8802293a04fc3cb013d0b561fd85fa85771c5430041998796278a08fc2a3023d00a60cc8028854f0f3416a42558a220a4c4fd424386a20d3c1778a6e84830dec4c5421582da105c28b840b07ed080e0b6818683ff0644099815b1352272a0fcc31709b907ce48982ad055e24420f4c3a704c907561ba8100813b0e740c04097801a006404b809d03870dcc0a441a983e208220cec47d129d05961b38148829b05341ac83610d3d0536351835d0d39052615d82bf1479040615d82bd00de0f4418540e38d4e1a8416186aa817b09bc0a440bb835e091a056c0ad06460d3203dc369061101363ca80a50d6501061ea83e10abd0016275843a8007105c00280bb000602f402081a9043e0aac026822b048a00c44644041800602f402084cf0385010600180bd039e02ec120807a8007040402084370176000c1f783ed01c607cc14340e381c607fc05d84170685040607181ff000a01fc02640418082038c0ff80bb029a00141d884170746040407480df02ca00740188a8682cb0eb41d88417009e0714155404181760fbc1d8841704620104083414d87de0fb4076c1a7034a0a1a072c07f0299038e00280ed020103760cd89748177105c15481a9000a105c0ff80ed0329001606e80e50176220c44d83af0762105c00282ab0456099412a804c8177039406e82fb033a038c0ea816507de0fb420b80bb047e00141438255042a0aaa05dc0bb0099067644482b1110d039606e819d03f2040407282ad1111074624381e881c30f244b640dd81c20bec19c80a101ba040420b832d03a204020eac3b1082e0e8c54341d1899a03d206ec1d5020203740e884d103b203d20e8c101075e0ec420b83a3038609041218265054e064c1f5820281bb04041d884170746037412e81d1071213540788a8903850e2620b83eb0551075620b838903a90f9626181de83ab04041f280f1082e0aa41f584d503aa01ea1f5c3ed07de0a1c541807a87cb03d426881e4871300141a1c22b05550ce617d81f905f60592196c06d0325044e089854713190bee10f810083870fb41f2852281c302f4434841711320ab444d804d03860aa403d81cf1506224c12388a10a3e038214fc08f0039038e0718100853b129c2914215875e0ec4133826503860132101c4d501e2056205dc083082a105c12a81dd01c602ea0ffc16503f30abc15688c08387105c13d82a88353226c0cec2ad1131038644f848101c103061e188448007000c04381af0181059646282b111ad040620b819481c3134c4bd832d1139037620b82aa8183086c52c40bd912a0ac444c407b87de0fb41d783b1082e0a0c13282aa80ef072c1324041822a064a01ec7cf0ee60a7c3f5403980821f52002c4170551000e002803d00ee000c01c8005007a01dc0018215007a105c1588195113100e60618216804f117c23b401f81860262001c1990afa15e44bc8573005206a40d58003003e009c21e8423088a1134224807b03fe067445d888d117a0ce41c4803880f70d0c46e4077807a001403d857d12f206a403b81aa80f70854158887080ef1134440844510f6113c43b801f004e217414e8866807b00140d783ad075e0ec420b83a3099600f407085610ad215bc29b807703f207dc43e8873089201ec4368a8310fe1204155825d048a091c43e83eb07ca134c24b8879067a0cac4b4887680f707dc20b807b10ca010c05e887f08ce21ec0b281c2817b010c3ea407b882a105c10e80bc80ef001401e80e10ac215cc2658415082e013443a88b9098e236421280771115013620b86bd055500f600281af082a105c4378101041222dc10185610ad215bc2b9859301ba2344212888700f60304026803d0faa22d206ec415082e12f424489710976233426088b508ba111423b88cb08420bec443886101ba02f2080c4cb10de00140d781ff118a105c0808165849e0aaa080c8cf089206ac2b485370ac21544462841702021dbc31d816503e211fc24a4101919e11240d585610aa2231420b81010f9a19f4154816580fe06941d783b104e209ec45f8265048a07ac0e2803101fa0072080c8cf089206ac2b08551118a105c154827104f622fc11381eb09b2136c08081650501132e1f783ed051e132c141822b082e16142d9877b052e1dca2d9c2a1052a1faa2c2c4170f9a14c63b782990f7d132e26587dd0a62132c14c87ce8a63132c20b87708997105c265853105261dca298c4cb082e1dea265c29f05221faa101c199075a0ebc1d883a3005206a44c788c7004e234c19c8969111d03860cc8029035206ac00f8027088a113422480e10686080c43b885d10ce0a74440434390c6224446f88db053b0e24183421380860702070c8dd040621ea03bc0e1017900160d7886b068616dc20b8077114e001415788ab0d7a170203bc219114a105420b80bd0baa221414e8a85055216cc13a88aa800b229420a8417114e082425e88b3090e001405e888500ee161406784cb115900162438415082e030c04685850426001403b857d110a14c4060804d1146))) (q (ReplayFast.packedGroup 6 0xb6c2ff892284c705f424382628633078c2f681dc85eb11c44fd82f514590c4639c873d00821b3a187c4d1098613244908927124a0d842408499051a16442ef430386c20bf2172c5b90b7a25dc2da89dd03010a6e14487dc852313d4148850907aa28aa148c4f513cd09e613781230792104c27a83ed05320a042f7854913de0f6428484710a021562131c2a91239088e25289588263045409840018002108411187b714860f4435e879882cf0a6439e40018842088c000823b0b7225dc2558161148627340908181051e07cc10c878a800310840b382231486180403782710286030c47380010a7a163414642238fe210840368222844f26844d987ec8447089c111874d146a1d7a113c7af084204dc0b38a2904560e9c0a9826302120a3c3988161047616e42dd89770aa6060c54580a1010e087c0794223847616e44bb84ab0f81059e21084ed044e0a6c14483d100de28a4148816700de104c31986350ea604b427b826b1426159c2ab85590e8e084439385b50b120e3c2ea825704b61d9c3b1827904460de41df84010a5e0e7c0cc8319062e119402382e485370f440378a290eb205841e8806f0826209409684f704d612ac2b387270ab2084440785b50baa0e3c41a8379077e0e7c28482df08e60c44181830e844f13b4210822706e20a6c1e2853b07f60ffc1fe87450e7e1d0c53985c08a77106c2dc897714260a2439f429b80de0e3c29d829b04d62734090899512ee16e411d89490ea10a6e0b3828905361554509856712ee08442dc85d512921c922aac29102ce1d441fd8555056608442ea872285371d3c14d87608a770f141fe841b0b7225dc4ca812113990dc62ba8420847f0a243944227884215d41e283d100de16141c78227047e0dc429d85b90b7625dc4b086d507f627340a983b50212284229dc23b12921d5a11fc7550b022082113c4210aea0f141fe841b0b7225dc50f822704d627343a5812102c20ab40c042278aea16141c783c507fa106c2dc89770daa16ec4b08109070a0b341608a5309ca138c2de85b500de050c06189cd11ce298400084730a7614f428485510ac613dc1138945123208fc48146d58eae12ac411458590161d042c0c4ab135a08ea2bac06f148113b63e882890e61121e14884ec8843108437784210f6e1084243843904de0f2c138873902c215d42c282dd0f9204244cb45758246138427889e10ffd121e21086ef0842121c3ec437f89d20dfa243c12313b20a243b4442188421b8421084870aea16e4247858112ee0fac0c181610dad1606050832d843e0cb22bac3c50476252420d86d507fa13c44b986d28843010421087ba84ff069c0d2827e8843121c020826f02460f14210873d1472200a210c12309e216044b981090aea175c2a687650b7a10822c2c94b0b0a15622eac3710ba91bde27889d28dbf10241c846d180821d6c27689da890f121c3f886e9129216f42a6812304de27143984487890e206437b80411035121e243885709e210243ae82891066256425387a2890f1fbc2438867081213c42668958890f13c4388821f0da208ec2dc85bd12ee1534255848704de1bec38986ff045602ec36f471393561c4a243c1610dd2048c2434869814203e2388c3c507961c42433c6d105121f42368c6d100821d7a432c109010e2a2a431c3cf06711af60d786bc85ff0b841ab82fe90c308c400e485f835e0864107485d934a05ea3fec0f304321e3a3fdc06d043e03ea3f9c4e101751fb652b89fa826305bc09846bd80da08640ad81e503ba04d451b46a380d21a7e08c81528acf0a5409685668d3b16c42f5460184d61caa2c2c1230b09121e0bf814b0142121a2f9c0dd0ab116de1ab85f280830f1414c84f502460fb402085b90b6e0a022fec3ab07ed17ee13782dc8bab024c07d45c1833217bc2fb89771366252c2dbc3d7083516ce1e28a4c872f0e5c505459385321eea2c2c4f7052a03722c1c3590bf915e6161857886930c5c1a44579877e10041c1457380e62912174c4ff05d115be09b850380e6259a002c4ef00090bf61e4840105860e0c28182fc8ad30efc517455f82120932247c2990de50c96247832486b70d6c4ad4547845602ea1a4c35b06910bae15e82ea8a030bd41cf44c184de0f2c27a8299098113b614c87dc889b129c4ac419989ee09ac28340ff835e086422640dd84de16d42a685890332253405e847104ae096c26b80ff01b9127e0d78a5881bb08944be80dc88730a6440340b181620072219c56d0b0608921a1c28706860a1209dc4ed093e148a058c13b038a017c05882ef009d0eb621984390a020eb204dc1dd01360792293c3bf13ad147e1a984c5069913660fd8286860b26842954303860a0c0c0f2803b8076285a265c55d0542095a260c5070bde25dc4d08a0713dd12ee0d7824c889b017c1d4c1c503b9081e0d081a5040d0e46278839084cb0ea41d38265023a113224bc0a50691012e0ef804b03c90e8e1d183f6890f014407c447783da1132172c4e505c902de1ac80b688cf01c450c445d83da0a12124c5590491090620a82e7048111360e2801c888b06e4107443d86c20b0c4b18418872326e41e683908097012c0e6442583420912211c0410a4d10861fe8a6a87db25dc4d083ec8497138412543ef87aa28921f6c29913f60f844f743eb92ee26840c183e113f5) (q (ReplayFast.packedGroup 6 0x15d422583da807700ec0f04447813a26721c9c12d0aba096a17bc133054a06220a0c4e509c6050216ec08b11e9015e137805684ef09a44ef4173881628fa066c06d0329015e0b083c10725006e00c801b02e60e9a01fc16105b9008601f8021088e0bdc13b80cd00ad16064998a21126101d6178807489bb021c10743d58d46007204ec29901390f4e0cb8195026627fa1aec3c506ba0f4c26e85a50b4e16e4303841907aa27ea1e9c3c509ea0f741e98204845f144c1174575821e0e122b4c29913b50c16182859485cb100c17245678806043c0bd4565880a022c1ad455b88120fda2acc16d026606440c445578266064410140d5814203522aac40b095a283212fc1a70346097a2a0c4f50a550cee20382d10675051e0398964828b051420d40c5818a051a29ec8ef018a239202bc59d0a82015a0b5c16b030d117600e898908b914ee25b8a268a5f102c25689588a530a3c4fd432b878a264412a42cf85121e3a13bc32b05ee0b3a139c27304ee24321a0c4a90681140630182aa8193032447742eb84d22942031c3d105d60074031830a89db27c44e5869e82d305a40c344d1826a06440578186899713ec26544a187f60ff41ff8760893306840d181dc83eb082429189590a2a07d224bc3c5149503662128a7b01b1123e04181f4890f121c4d18254890f0f14114445b879609bc283425b89f6096a212c3fd06c6107206dc36501b510861da8186879316e44d082550b7a13d4092829701b9055e0ab816903fd0e4e08782dc865b0ffc2e34185853226844bb8184814b0a641af83c90b7202920b7c3bb10b1041e0b7810685f70eec1964015877a0bea008c25d04f6005400881f4827b04e409e4281825a0a02052c0a506be0fb411483d707a60e4c0c1855b092d0e6614c85e6830b060c0c283e10731104e1b28a7e87db0d7c20e83c90b7102764bb89a10a5214ac1f0809c87bf26ec0a343db8d3a139a140c4fb05010f665118608879316944bb80a5030a060c1cd83de844f0f1411343b9814e12cc29a43b7835e09121d3c37d0bd10c1618285b8872f1b1c1af884287230d941ae86c8820f08d40834387834e10921b8c06312cd0d4e2568522865b0fec1c14319863617f41a9431186360d9c19e430f8636266a176c415076d0b5e1af80a50b4a25dc1f083dd14290b4e16b838c81b7014c06d426386ce0c6c540841505ce280413184a105a6255a131c43b0a36170a01bc2ed0b2d00060008263006d093e1ff895d151505fe2f88386820b0bb41dc4037806e000600087ac812f1f5423185e0806f0c4401b8097071e000450f81090fca25bc3f04037806e000408287e7012e01bc0b08001078a0ffc20d85b90b7625dc2a9830f025a05fc050824f143d0c3e04b806f07a228a4187431180021f9a187c0010f7d0bd6160810907090b960878386812f00043d6809704c700043c781eb895a024c42f410580021f7a04bc0010dce00dc00082e503d61f9c1e5803700020ffc2ca89db012e16ec2de828f12c215343f2810f070e283c17d84e11056041440941eb80021f9c01b82e50246058400085950b7225dc0bf80a1012e0cb4131409782c2048c2ca85b912ee05fc05085bd0a9a16ec2a983cb000207ac087809685cb00043f38161024616542dc897702fe02842de854d0b76154c1e5800103d60b943d641eb8246051c02881ea85cb1024084839084c716542de854d0b7625844ed828f079621044228811021e294c50784e1020a20a2127c10903d72a2c04387fc812f214c4ec8830806f1cbc000c001012e00dc0368a1f03d6042410f824f0f6d0006000821f02fa059a000c21f012e0ce41d38137006e07ac50f8109071e01b4000817d03e60c64154825d0a2e098c12786ad0d52193c27a8403035e02ec52c81e509c2024c239856905861a92127c161047616e42dd89770aa6060c4da8a8a83d70a3c10f81f2812f05f4187809704de1bbc04b826f0dc200dc04b826f091e0b941448161047616e44bb8181024e093c11582b1043e243c0f585510ac21b6c25381af122e24040d5c44903550b96144826f0dea09bc1ff81610e0e0e5410f850f05621b7425381af122e240422482798aca06aa04bc037000209e421c86ef02c20f2404b828905ba20f4084810f103e216c278899684f305841e4823b051216e42de8977134216d413c89db05ca06041ce839709c20bd4370822b01761b6a17ac7070dba186c30e89fb0a56129c28685d9124909e6144848f0532048c51c85d702121b443dd899709e2200a132c26f0dc5025e09183c9082613d414c83ed04f217bc2a483db07c20bd42844037806e0c4450f810900da09ac10f8001012e1cfc3a3874906720a641e78745129225bc2dc874307d60dcc4344097806e09ac188821f02fa0dc428b80970c6e098c3a94097843e00dc1b882ad0a2e0c441c7800104d6287c084817d012e098c3a8896f0b921d3c27082238816088a04bc6390c6209944b78097012618ba1b8c21f02fa0aa40f9426580da087c3fd80f306aa028453f83eb0b71098e09886a300da0ce4115826502e20d0c041807f01e500de39c8263062200040be8037061d089e2f782270bed0c3e10f8167855607ca01bc06d043e0f241788339143e0f3c473830f0e92059c148847305f2079448f803708b60b6a187c27105e21a8c11581b7061e) (ReplayFast.packedGroup 6 0x1f92058c0b10e6d04760c8899881631f5c3fa80b10239025604a844480d301a40ee411d823a1ed408f8774823b1f9420584a512b213843e388031002047411383c50331047614b87c6816302c43fa811d0fca1ed4115840b026e05841ff84a512b2138440083c5047616e42de89770b6a13cc282847310060a641ca809d07d612bc050830f0ff20b5c35f8373043e135208ec7e50f8e12ac4bb85b904762002058c7370fae02c408586ed0fea102c252895909c216542de85b5027a04742b48802823b1e1408e8786827b214c3f285690ee9042e08f87b481631fd439b80b102161f1a08ec4f508b5042e2ca810b106220e41e48836821720042b584e10a5e1e5a01cc99f060a052c12d810b04ae1434219803881631bf4380870b081612944ac82bb0e2e1c64270826b052e0e8a04fc2890be500ce1b680b3057a00cc10f809f034206f453680f4813f087c01980b3057a027c09f80b103be077425e8a6d0b2e0ecc08e40b18166087c01982bd06da068c53681e901e9027e10f80b3006e00cc0c682bd013e068c53681e5097a165c17781cc813f087c0ef81dd08e60144536867f0d0a027c30c4037897200da019c033027a02cc15e821f0162076419c40b1843e02c40d081a50412191a058c03301660af410f836d01ea1e2404884c3048500ce09e80b3057a0db410f84d5097200cc058833903c900ce1b6821f027a02cc15e803304720ce60748a6d041e191a11cc36d01660af410f81e5006702cc0d08a6d006603d2058c0b3034202c422c8a6d13aa05b428d80f5047213641a94033816200cc4ac801d07ce297a058c0b3034229b407a80330f4202c4152430986c229fa09ec0b306da0c2409e84c7069d04f61b680b3057a04f418481a10346087c1f2418d816606440998187031a0fcc1bf83a5067214021a7c0f9005603da0a2c3c702890c26059836d069e165c1f98420827b02cc00e813d0612297a1d3c00d082a0e9a15fc4f7092d006e00682bd082a02cc00d42878a2e0a1a15ec2bf05790ee623c843a8133100404c42bd857a0dfc00643a3844e28c21d0c37b0ab50dfe1b6834c86a71164519427588160d4a139c58904e609d4485437d881225621b8c13506e10dde2218534869716f42da85bb12c20f0c17d82f90a090cf614b8454865f170c2c540d1922a23a406888f2864b102c19e42bb85761c541dd83c10e35099e0e38266864713444fa40db81b60ffc20f431984e225520c2c3fb0b6505261d083a2817306ec1234099877a272200cc67d001a02641b3866d06da183c313808b06d219ac339867b0cd2104c2dd85a30b72268400c8355090e198405e86710586195c040811f07ba267c32c4019801a02641b682bf057a006400980b90a3d026633d80990cd219f415f800d057a0d3433981490cda0d8c1b0860f0ba202cc020863a813319f43398669001a0af415f834b095e0d3405081490cda0ff433d83c5083216e44d081850a82095431d829701321982148c3c5052103861dd80e085bb0f042ba42d387fa163215ac3210a7505ee28c817a810b0214192416582ca0032114c4b1077108561e585fa82ff0efc0bf41e9899e07a20fcc4f50645075620a8318838704b4265417d80e229c20bdc4fd06fd04ee204813a81b30d8c06c4101826601944f840e3880e0b4a044c09309520dcc1a084d5060e03d2012c403011204440bd4015849e00941c2400d8cd2161428b800d0cf619bc15f837d0ce60f1432b80030cfa13d414c8041002a057c1eb83e102c20fdc1f682050c2218342058100802b19ec337800d0ce619f414c83c50bea183c2c2866f0cf6003433986570cfa28d414c83c50bea070c0718649045605f40008193071e075408082290b762584336864b0c9a00544e3857881c719ec006866f0cfa0a641e285f503860104071867b078a161411586270c1e185c33683ff0ba20e3c33887f30879070e0e1860e81c7196451a867c801b003433940e1821e2602006c63b0b0a003405ec409029900360a68669057e0df410a80bd07f219ec33780e30cda003404cc5d70cb10036313866f0cf60f1405b826b06b20afc1be8215001a00641e4861707a219ac0fc80e101321afc1bb82dc81c325bc0bc80e081c70afc1be8215078a0ad430586ab0d4e18e418b8359016e16e42dd85bd0b4a168c2da854d0d0e047c34584f704d60664507850909c618841e880e30d420cbc2ec85b6817b19ec1e284170cde169c05e86ab0d4e02dc2de854d0c721a1c08f83ad0d1604cc5078620817b169c33d866f078a105c2ea80bd0c5e02dc2ef83ad0c5604cc1e486108bbf047c31440bd8ce208ec2de854d017a175e08f8656817b105c1d68121026602f430b45d5878a105c349862d0d2e02dc2de854d0d06047c1d68121026602f430f43d387a6298a05ec10f141e02f4344418382c2060a0fcc3c306b20ff420c85b90b4a07e405085570c2d174630b81d50cd5172602884730601170e2e2854501ad16162c286608b830ab451c42eb821e0baa2d3c2bf06fa08522cec191026627322c8c2c30ac916162c2866886830dcc04983408b1b0eec21e458984e6246a1ecc3d913c916161448626829b145c20b816d074d04061aa81010299036e53d80da8abb031c47043db8a2227ec4d18a768337066c23185d085cb077451b81e4845f13ac11741e185ca)))) (q (q (ReplayFast.packedGroup 6 0x8b42d74069835e01a412e81c504c209120bac1c102e906b6144811f0fb105d6012815d0f320a243ec87b7060e00640b6851701da04c40d78133082e086c113895303da07bc1a9823304f610ec0d689ff11aa11e404d824702e90196032886081ab035414d4069835e01a41d740d581aa047c3dd41cd8a5e1f0a0e1c21b075d05d60d781de81ab201c096816d0266145c3dd813101da03540c8830509a226a400683d481ab1b0c3dd838f05a216f42da85bb12c2154c01283ff078a105c3ce84a701aa084415782b1035e1f344018079041213dc11281750a1209ec47f8473035a053e0a781e481ab145c0b680ed071e04c416885c50a8a16ec4b0855307fe00941e28133082e129c0d7821b00f208240f681ef01aa09ec1a981e10d5503564ff80d500a2026a0e0c1bd02da0a8c24587b682bb09ac3e4406980d229e2096c6db025a057401286f307fe0cac372415d839a04b637782d10b7625841ff8025078a04b40ae8517094e1b8437b822b044a027a0aec6f30dde0b442dc86d9140a1b8a096c16d025a0a8c24586e082ab129c1be412d82ba1bbc16885bd0b6a16e44d08587004a0f1413886f309ea04b44fd85410a1e143425786e30c261854253821d04d60664284847308be110426a8155084e167c1ba86eb0a6615b4374835d087e26c20aec6ef05a216f42da85b9134200941e286f309ea065c4cc812d13f61504287850d0dc21b8c3098615094e09ac0cc850908be11042ec81af0b62241c2b0898e817f0de414c802502c209ac0ae81c30502120c26d80be8337100c20287f4824b08cc05d40dd804a13d415d81250a9207a42c382b704b2037205fc15d0542118c12485b509ea0efc28380bf09ca0ae4023819b0ae2070206ec025021e09bc201834305120efc27a8297141e049406e85490a7207e40f486050bf2267c2a085090a1e117c179814080af015c0124343930e0e74293417793da05da19dc2970f5104060c8810085430a841c9431f8716009216ec40305b9038e1e780e285a308ec01240dd824a0372114c0a90451022610e808884cb09ac13240cb91c614f4065855c853b13fc12b42958b261db212bc3b309fa280a121c0a10691045e13587a8820f045c083423986ca0f620bec4a506de05f419d415b896e07bc0ad4105882a13fc082417d863e153c168836f022e018a012c0250f71052e18b814a804b05f41c78025100105f6378823902fa202412185690529090e12b823982fa202411c82430ad21df2121c81d047308e4404817d0ad21de211cc025013e102411c417d85121f6c0be811f0f7105f61218257051205f212bc2891075090e3dc8025013e10242788959094e1e6a11cc4f112b2129c3d3420b88f60ee20f3c4f1097505f64138705007220fa0bbc49d0ded057e05d8275034e27b20a5c3570ba5038e08d80e2815b0b041ad40398b2a16f42a685b91342161c1e384fb052e09a40928039029500ce056803282a30a4c3eb414b84d2269a06ac15f02ee03540c7403b80da087c0be8a5b08fa00ea081c169006500963dc8289004a1f6a03bc3e907ea0a72012c0250456201440489490b7625841dd84030f3619dc33d822f0a2e047c253820b0ef204dc09884470172078425781b906820d0c1f98989092201dc21d4025851200943ed4079894e04cc098851702da03b40d7821b0486082452c81ad031e07b404d8151005601241d6801c804b040c3cd8809100a25242dd89610aa616e44d0858712ee0eec00184030f9608e433b86750cf219ec27d8297133e14ac1f083dd0a1e14340a584a70d8200940d782250436090c110834f12a629641e982b103ce021c050825304ae250c49b807908c604a409784490a69040e40487cb02061bc2121c1af0436090a15ac369056a2a040024353835e086c05d8245000a046423c801d00c207921a7c233026605b40d7821b044e254c0f7827b08762544461818f08f2026c0ef824782a211ba0f0c1e1048d0d060f781ed0876007403bc4ff00ed02e627780b881ff087407f81af07122962081c28902050ce61e88572829704c410e819102da04cc4d484d10712052c00e40cd819a27ca190c11903720912189c19503e50c1e14b87c884ef0a5c35b425b80320072081c41107820de413b8125057609a427d829703d215242a5854d0b5a0adc22585871342258412d82590206095a182c0b30aad0bbe14b853082bb13ec0ae42eb85121eaa081c465020508960d780bb03c3166c122410389ae0f04208840306f20784273850f0bd614b42a88485044a040c1f142d7854a27c2096c2970dc502fe27d8411128e04b405f42bb87820baa14ac2890f01090e1078209010e09ec42e42398f9612ac3bc4227885211ec02542158322287a105c6f10ef2068c40241e9880627142d582dc80770c4c01d41dd936e1daa0e6c2890e0506f614487d88347048c2e089da82170a243b8409f90021bb43f2810b1006068c3ba84c10532058410a809f09c21ed408489970f8d042e40086ed0fca06f440187ff04760f24085404f815e013a04fc16109ee04944a58295013d042e08587c6837b1f940d1c2890fad056e1908490826b04d40ad40d9811603620c6c1af09b9052e0dc8a58827b12a409983730682024c0c8814a816304f4058414b843a27340a580fb01ee0c1c54684d4829725fc105413d8512) (q (ReplayFast.packedGroup 6 0x13c40aa401180061edc3dd80390f51002604f84e102a9001e0d982268007001c4f4800700060b442dc897700420094004839d09ea26543ee400980220082003c02100fa05840018007025a04dc16885b912ee08ac2798011036e08bc1c785bb12c2154c01283ff078a011c3ce86450c82190c3cb8299073202741f581e10302143c28680a100b60e6c093812b001201b401b8795014e12cc03c84e109ca265c00a8228801300840b08003000e04b409b82d10b7225dc11584f300220e3c3cb8643036e00642de85a10b7625840238025032a1acc0268a4300261e443c9800901160c0c478407d80060b442dc8977004212ac3e68003004a0b442dc802109ea25dc023801103b90056084801480f30b442de85b50b76258401283c51326141417d811106ed00de15e8037138602ea008c007025a000c16885bd0b6a16ec2a98025078a011c0d7821b093e254c0438a8b021212ec12284e10a0a11cc0ef81e5002201b418940218512011c3b88021000e000c16885bb12c200941ff83c5008e04b403c876a80b7087c0e781d7032a016a03cc22b036e08bc1c78137026206bc10d82250642254c31f863d06810086010800700060b442e285990b7a16d42dc8587004a0f1402382ef0ede09ac0cc829105661384239821100f21daa010c0470ef5001e1758789017e008400182d10b7225dc03e8593030604b42dd855301421eec04e84af0136087c03680bb0f66029c3288655057a030c0b081810256049c1ce80b9042e1ed404480d50afa1ec43d78007022225ba05fc00305a216e44bb802100fa164c0c180a101360af4096806d043e00943dd809d095e05840c0839d073617142cc85bd0b4216ec4b082b30f1202e43da808901aa1ec418187ae81770db42cb80f510ca286a05cc4a7025a126400182d10b7a16d401283c5008e041c20480b9089a042408d84e1049e14140438473041a11dc0f1409b8006009401082d10b721eec04e84af00fa04b409b89770b26060c050816103020e6c28b85bd0b4216ec4b08047032a051c32980190d6a1ebc052824706ca1ecc3c4830f094e1ec40ad82fd01361ed205cc3cf019a273a03ec00305a216e44bb802109561ea2010c0470ed9000e0de80030f31004e20584a5063605cc1888959056a2822001c7b7002608ac096880700060e3c036802509ea06bc10c854703d60edc0f2849909c2066c0848473004205fc35440138f6e04b440380bb00060e3c01280b905320574009806989d60492001c047032a000c39382a9043607ca001c047032a04b43db80030f32151c0d785170262086c0f989530a42069413e83a703d1000e012800304d6011c0ca879f0436059a001c047032a201c05d8299123a0aa409687b7100e02ec02381950532247444b800305561e6428b8131035e086c2a38a5912a6148403e81a504fa0e9c03440b98f3e02fc3d2409b826e145c1bd83cf02f604ec082843a804304c407f401380da08640d783af09320794172809b08d6004c24e8209041e07bc21d80b908a2004449f891d11d623ec4a1802101de250206ac4670add02ee3bb8047825a0354023817480f306bc05d81df044206fc129404781b20ab403c802501b209ac02383ff06561ef43c681c1056206bc253821b045a254c0d481a5086e07a203cc0d9055a009406c826b008e0b442dd85530b7226841ff841713f60f8408f80790f150366023802507fe0cac099811701b20474147829700321ae432e87bd032226a40e084ec823b036408b802505a216f42da83c51462138427a850908e616e44d083ff065615044fd850d0d72196c32f878d03221764253858081b3045c01282d10b7a16d41e28a31008e04cc08e838f02a2138c157802507fe0cac16885b913420f1427a85bd0b6a142432f865b051e28c427084410f1a01dc0c780a101b21f4c25682750a161454292848f08be176449c857703a1047601282d10b7a16d41e28a3109c213d428484730b8a16642dc89a107fe0cac159854113f60844286878d094e196c32f85d9097606bc0a78924822f045c157802505a216f42da83c5146213d42848441008e16ec2a985b91342161c1ff832b0a8227ec22f83e10a1e143408f838f023a1904322878b0f2e172c213859f02821794299856d096a26c4109835c823b047c20b8078822f009416885bd0b6a0f1451884e1008e04cc18f828f052e15644ff80a1023e09dc06c8065839a1e2a023c02507fe0cac3d581170562019408b82a304be05b415686510caa006416885b9134200942a089fb0a1614343c48283050a07bc11b821b008e1764105893a808f086c253893c808b011c02281f8822f00941ff832b0f5601944ea811d01421ad408b82af048d045e01282d10b7a16d41e28a3109c21e2429780d90f61019601283ff06561eac01281170492009416885bd0b6a0f1451884f50a1205b42dc89a1026606444d483050ab2155c11984d100da0a3c050854113f6142c28780ed00ca1ecc22f835d0caa19440a087b484931ad419d8247804a0b442de85b5078a28c427084f50a1211cc2e285990b76168c2dc89a1056615044fd8211095e142c28686550ca21e2425382750bb213543d8835501160fba0bac0d502ea04b2119c00d01660af2116c4a7043624f449a81a9089211fc13c41e9835e129c10d820f12a601fc03441c1822a) (ReplayFast.packedGroup 6 0x155c2ac80a1051e1fa4070835d1021002e00180010012002c004800d000604c40b68001001e046435d813303220c8a007c003042a016a005c3050d75002600087cf0002003c340800f002a0f1400483ff000201da004c0090016005400784170006037401082a7081208ec2dd85a30aa60dec1e8816302660ffc00082e9003a022c4e88669021200941c680ad102900760008812801f00dc004c015078a0ffc0008009034e068434a823b0b761a044b081e08013005c00a803b002a0f14001800b07a200240b1813307fe00040e0806b0d7608ec2dd85c50aa625842a2878f001e1f84045836313a204244f9837100a2035c0508669003a173a007c3ff064e0dbc0b280b1009e003c1b882f500c5013e0b284a7053e0dbc0b285db0649002e00b800b006f0e3c001400b806e008400080c10f1e058c00585cd02121f7c16984e10975002e000800b0fc1008600080090d75002e0048021001600ee00087eb065a1efa010c00101820ffc20d85bb12c20c9c058801500420c6c1b384a502e60c94160897f08ae157c1c240218012000400d83ff0cd2000c20d85b91342058c09986bb0f1e1fac28889fb051e12942dc89a106f209c4206851109ea150c29287df0fc60d140d7821b0042083c07f808702be0cbc270834a803b0a3c1ed87ea80370e441cb400b87fe0004365884910aa08e4416400980021994001800b0322006c004800d020209c4152819110c5006e001819100b2002e001800b07a2041c01d400b802e000c000801d0036069c216800b03421a5434782db009e040c348810904960b4a027c37304e2014c1f483f31475006e00e8003032209c402983e907ea006c06c811905ad007600086650006027c0848037023208cc0e08133032226a4138800103fe27c400e89cb074a0a3c05784d1009e0fa41f983f503960dfc083822f0936148c270816f0b5225844d085bb017601942c54107800609c409e82ce82071a3c4b7869081c3000440a40db80021f7a06cc2150005027e0998191135207041198153070e272a03bc81701b22032029c19105ed013e0a981190466055c1d281331352054c02789be807312c429a812f05c60e7a019c44d0f1d00261b68009076a04e40194009816626a40814003802e0024082811f000616542de854d0026041c04f400980021f3c0048105054a00e4253811b032e038452e809f09e21bdc03b85130a2a062c11e848f04e500e600483ff00021c3437c85c70e1d002601c8105094e04fc20b8001000616542e285450236065c070809f09e201dc0c48187051e028408586990d361b34004884b06ca014c06d80d704220632085c3ff00020472070c5950b7625842a985b902c60ffc206800106f20384087856705ba138404382c10aaa045c08587f68237000c08284a7043a046c04f86f70a2a06bc0d4411d87b61fa208dc21d0b2a16ec2a984a702c606342b341178a22150c19487e082172744366410780021efc50787e8820b00043c740ff885606ec25181a881cf06d412640e389c2157a06ec16501b903560d283408077035401d40dd81c605f2004c37b045e0022035c3d100d503664c889e481830eec06040cd86ca0d8c420406b826e04640358158817f00043f040bb909e21344fe882e8173000439640ab8f06000438f404180020102053c0010e650276000873a81370a6438e408980021cc203ec123078e26f2032c06506c20d644214079827205a2032c84706ae214202dc6bb00021aba02bc7e700021ce2025c1df08da012a026c2f105b1009e5328026808f1cbc020c72d05261cf201fc0010fc500e600087ce806f00043f2402586d2095c120401780021eb200ac0010fd1004600087ea80071b9c000c0030002004400a85690f39004600880010ed5004600880170029008627f8266802f005c00089e8802f09c400080030f3a00e408f878a802b00043cc401180021e22004c2a7079a0ba40bb40018006050c00b80090346027c14485690002004c3ee4009802a042c00080170022151c0044017802e10e400b80250006050c00083cb04de00fc02b810903ce027a00bc0150eed00060128003028600540c9801700021db200bc0250f6e0054001826f052a276c35882470efd00562538009027e000c0128015023e005c16885bd002216d44f5802109ea0ec42398037043a01041478189031e039c05580df09aa137c10640418006009416885bd0b6a13d41d8847304de0f2c51882890b7625842dc89a107fe050c4fd85410a16143c257845f0dee135404f8375021e0b740a282b705f21a340a040378006009400b82d100420054253801113d616ec2a985b91342002409f826f0286065c0c4828f063e27ec10883e10a161bdc04f8567010e127a010c289002a002408f87dc802f00240d680158012000c0a182eb0a2e0a8c0b689d5133209fc1418285032e08dc11a8017043a08cc06f80af03622962004c28900110046001814309c213c4070809e8013004400a80090f7a0094001826f05a216f42da83cb0f9a28c4270806509ea0ec423980410ede145c2dd89610b7216941ff8143094e1bdc04f8a39021e0b744b781210736051416087c100a20c341ba8369032e1adc3e2895104861402004c2d10b7a15340018143004a00e42b582bb00121f7200ac003004a09bc0a188070fb21f2406e809f0027))) (q (q (ReplayFast.packedGroup 6 0x22c04780d2801301940494003810201da000c0010fce03343b980030fca004c04489ab0fd5000e00087e7019a1dcc00186e70fd225242dc87eb140a0082001c0570286000c0c980010ee6276c00487e5002600f2004c1610b2a16ec2a9810f0012159c085808707fe01f400580a101fd008e081802300f600d2011c043004601ec05e4023804601ec48a4023804e008a014c10300ed009e0218103042212fc03b402380860844068892f004e241403b802f125200a42b1857b042e084402180d1004e00b449780490045009e04681d909a9008e021821101a201dc011802f004d00b610880d111e600b447e817901ce1cba021c08b122a02440728905125a06ac2b1857b130a2482011c8f3120a008c03a804d010602f447c81d303b62424495804301c501360a1890511e6069412d80fd009a23f408a8016809b008c0bc8112805f034448288f308a600bc0318a7d009a299c49540d181a2016a013c9051252132425f8029089e24ac013892e804300843df410781ba041c1a840fb89f208a2061c06f01f101d6061807480b703ec02d40f781ee016a07cc0f900b5041e083805a81c3038402d407180e2016a037c06f00b5016602c805a82230db402d40ef81de016a06fc0df00b503c6078805a81d703ac02d406780ce016a02fc05f00b502ce059805a80d701ac02d406580ca016a074c0e900b5017602e805a821b064402d410b843e016a004c3c10011042617882da80830c2c020410786d60102082c47d008101c60388040815f20ac000874e80db198c000862280a7199c00086248027004c00b402580da016a010c0170e5e26ac3e7822f026e0f14098822b036e02bc0298021006e0424127808700f6009207ac0f500b5040e0408016820306840d280d281ff014406540c180f6020406040f387a20102073c2b1124100fe01f8734817b03dc05e805a819703cc065805a81c7118421840e186ea010200ec07900390376173804081b71b4c0008708814f029c3f040d984e20302037c06f008102e603d808103be071c00c80b880e701cc020409d813a1fa206bc16d054626ba06ac08103c902e603d8081009e00aa049c09300ed022605c87ce808302243ef403d808200f2069c06300f600aa067c5bf061103363f380030e5d03260d081a50055031e27a8184818b030424684890055001e03d8006818307c4015406180f6020403083a8817b02f406088ed01a623da060c0cf0191026e000809b0e7902fe1158020817b245447980c711f102ee1468001051500861db80208037006c010401980320082003c0070041025604a8020816b070c010400d801a0082058c44d004102be190802080d301a4010401380260082029c053004102b62a38020814707d4010409f875e008204cca590041024e0dc8020812307ec010408f84020082046c1fd0041022e0fb8020810b023c0104081835e008203dc21b004101de107802080d70234010406581220082031c4ad004101660498020803b05ac12d401980320072006c0190019014e00c80d4809f006424d40058032001201dc01912bd00e600c896a806f129c010403592a60082019c207004100ae1048020802f005c3944025841a00860828720803b0694523401b82e207b4143401589ea13dc3e640118132038c4b7400f87fa0f6a006c27f08b9002e1e3812307be29aa004c5bd0a9a16ec2a985b912ee05840878123138203142b340038022000c099841707fe0004004816d002a0f44006800b0a2e02f420482a707420c5400d801d084a0d8c04585b90b76003c2a985a309d20cc4160838d021227441f080ed004209041b4807b053a11a2010c9a1010a1fa42948284803b000c004816d002a003405f801b8a2e03b406e400d8006005419c80010fca002c4a485bb0b4616e44d085bd07760de400d80150012000c099840d00021f8c3f086630cce1fa42b284f505960b343d6811f0f7e007405080a313fe0a3c4fd852b07c214342e6810d0019007600087e10b76168c3f18565058216e42d2800307a20d2416f819c80370054004801b081605340b680010cca098a00dc009002a002c19380b10036000c099822309c20b540848502803700041af87e2802b00540018001003500560048003001604cc00080c1003a033400a89d513fe0a3c06d83ff083616ec2d180010fca1f843df82c3011613ec04083dd0409005600e8009002a036c00180010cca00643f287e1002e0b4c4b7813109c2042407380b4803b000400580150012000c205814d0a2e05b417683ab0702007419380b107fe0304099802103aa27544ff84af051e295427d87be8043145c0b6840b05da0e0418d8149029a0ffc20d85bb12c2000c09981050a5e12b427082d507060b040768109067e02d40158158803b0c6c205835506ca0d343478173094a02d401a89f6802b000400a800300370e3c3d64015800203041ff800b0186006c20e85bb0b461f9400a803f00021f7c2c887e0802b0de400580c30002006c1ff841d0b7a16d42dd89610b7200243f484f5007e198c33387df0f5a103c08f82230f7e1384097812905aa28c41c1850502220944164847506ba295410280a30962143429a400f88120004019400b80021994005400d896600e2005c0030016002400783050019003e00086c4801b00342ce8002801b000436280030002) (ReplayFast.packedGroup 5 0x1074004835907fa16e42dd85a50b46160c4ad82df05820102006c359062e0ff401080010216006418485b90b7626842d1800d004a256c19982c3003603ac01680290266024c04e8255005d00b60858001003200341ac83090b7216ec2d183fd004a256c18b8333003603ac17085a5068e120416382c50012050c054810b000212542ee85370a7e15fc02a821711c900a60858493019200040558231079e0194035813504b50096000810b010e006e01280ca801b0f0c07b808700190066000810b01c2030a007c0e10045003618485bd0b4216ec2d185b90b4a0d841fe8317001216dc19980a1095e124c07c85c909a90026067814a800f0d64011400180420004085800f021a00dc046801b0556005c05e8009001a017404080b5000e072403480190069006e00b800f021600dc0648001017a020c004801b00c2096a007c02f00ae0274014800f001600b418440298006003c00080570326024405080b3014e0c242dc85a5029600fa007c02f001e015c04e83c50052002c05b802d807a0f2402440298002064c085809101be00dc014400f807e064c0708001011602cc06e810714020d3425c83e707e2033403980b08017000c0534001801e11cc04e80010016015c017800306560a4400b84a107fa09bc1c780da801f042c081800f01d20262007c103001e10d4085803701b1002e001800a801f042c5248021047e003c085802d009e040c015402d885e00b2007c00f091a00b601b80b8801f003c078810b006e1352007c10b001e020401684d501de01da016c10b0632039426680f4801f042c04780d100d6131407a400b8fc21fac0078056800b0994373826d0f7d000e03d80170102018c0148017012a002c042840b014601f400b84f100c6102c080800308f2041400281090639002e00180630052021400b840b0202135404080a3018a13ac03e80890095000e1b380170102000c0058337066a02141aa8059013a028c27084f10a3a0084016803f005e015c05280c7004e09ac24380d3009102e613880c0811302e404440d381ae0222062c271018902fe05f8088816302c404440ad815a022200dc01b0111006600c8088801b0034044400184e20002034c069011103461388a8c819b03b404440bd82620222049c203011102464ea8088811f09c426f408d8a2e0222045c16d0111020e115808880fb13bc00b400380c6005c269800280b3042c02c806300510106079806f008101d64cc808880e7001400b404d82060792023c4a106550006000804680930004395404380021d4201ec0010d9d00be000873c805b000439b402780021c72010c0010e5d004e03980d48017)) (q (ReplayFast.packedGroup 4 0x4c1b183fd005e01240298297067a295428780bb08be163a004c00d0011004e000800b06c6121c017400f80120004006800b06c60ff40178015092e1104000800b084a16e44d0858707fa0d8c1e2804900a601b414b833d04a60114295850f0a1a025a006c00309c2000401780a706c6121c056801680130f14518802e800f01ec08280128003015c00180a70002042c0038111001203e4011836100e1002600381110002042c011836100e2002402d4007800e00fa004c00314ea042c082804c800f0084000810b001a00240508007006603dc06580e100a20c242de854d001e00f4033805f003a0484238809c801f0024050810b0002001c07b80e1019601441e183090b7a168417f82c7056e0d64180844305c20c5c2dc85a5068e26844bb800d00320082003c009001a0d6418b83fd00420004043800701c20c2417085b90b7625dc2d289a10b460d1c4ad82b7058a0b1c0078019813600bc01e802700da108c2f180fa801f042c18b83fd06b2021c0008021001a0024050800701c20c242dd85a30666124c064895b0b7a1534075803d001e01d40498049024209a404e847105f20afa007c10b0002008403c806500d600e401d825b0a02071404f823e80130d640008009001d00361ac83fd0002042c00680a100120384037805b010e) (ReplayFast.packedGroup 2 0x2100ae02740178003000a005c000803700f6020403b802b00fe007c01886df008e02fa002c0030012005c1358001000a02bc21285bb12c202040038011071e010a004c001001217dc4d98425001500261e28009002a141c2848441001e135c0cf80010016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15286 : (runProg 6 (evenMask 217) (s15286,get4 s15286 0) p15286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  intro h16 h22 h23 h26 h30 h64 h78 h84 h87 h92 h120 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s15286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5574 u23 23) u87 87) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1133,(R u45 Z2334 45),Z3880⟩,⟨⟨(R u65 Z227 65),Z6096,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1514 u94 94),(R u49 Z2682 49),(R (R Z4430 u26 26) u96 96)⟩,⟨⟨(R u1 Z420 1),(R Z7295 u16 16),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1862,(R (R Z3047 u124 124) u127 127),Z5006⟩,⟨(R Z747 u16 16),(R u109 (R u107 Z2141 107) 109),Z3553,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5655,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1254,(R u49 Z2490 49),(R Z4120 u127 127)⟩,⟨⟨Z300,(R Z6284 u16 16),Z300,Z300⟩,Z1591,(R u120 Z2772 120),(R Z4620 u127 127)⟩,⟨⟨Z512,(R (R Z7356 u16 16) u92 92),Z512,Z512⟩,(R u109 Z1930 109),(R u128 (R u126 Z3196 126) 128),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2226 107),Z3654,(R (R Z5459 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5753 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1342,(R u49 Z2524 49),(R (R (R Z4313 u22 22) u23 23) u87 87)⟩,⟨⟨(R Z352 u87 87),(R Z6456 u92 92),(R Z352 u87 87),(R Z352 u87 87)⟩,Z1731,(R u120 Z2869 120),(R (R (R Z4823 u23 23) u87 87) u124 124)⟩,⟨⟨(R u107 Z558 107),(R Z7742 u92 92),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1995,Z3359,(R (R Z5116 u26 26) u78 78)⟩,⟨(R (R Z959 u20 20) u23 23),(R u43 Z2246 43),Z3762,(R (R Z5523 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5984,(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1408 u92 92),(R u49 Z2579 49),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨Z382,(R Z6715 u16 16),Z382,Z382⟩,(R u43 Z1789 43),Z2946,(R (R (R Z4966 u23 23) u26 26) u87 87)⟩,⟨(R u45 Z622 45),Z2060,Z3488,(R Z5166 u78 78)⟩,⟨(R u84 Z1038 84),(R u45 Z2311 45),Z3817,(R (R (R Z5543 u23 23) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5585 u23 23) u87 87) u124 124) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1143 u94 94),(R u126 (R u109 Z2361 109) 126),Z3885⟩,⟨⟨Z258,(R Z6132 u92 92),Z258,Z258⟩,(R u30 Z1522 30),(R u113 Z2708 113),(R Z4476 u96 96)⟩,⟨⟨Z459,(R Z7314 u16 16),Z459,Z459⟩,Z1884,(R Z3077 u64 64),(R Z5013 u96 96)⟩,⟨Z773,Z2201,Z3575,(R (R (R (R Z5418 u22 22) u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5663 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1279 u26 26),(R u113 Z2506 113),(R (R Z4140 u26 26) u78 78)⟩,⟨⟨Z318,(R Z6312 u92 92),Z318,Z318⟩,(R (R (R Z1622 u87 87) u96 96) u127 127),(R u120 Z2776 120),(R Z4676 u112 112)⟩,⟨⟨(R u43 Z528 43),(R Z7377 u16 16),(R u43 Z528 43),(R u43 Z528 43)⟩,Z1950,(R Z3235 u64 64),(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R u107 Z2230 107),Z3707,(R (R (R Z5509 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5758 u96 96) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1356 u92 92) u94 94),(R u49 Z2529 49),(R Z4324 u22 22)⟩,⟨⟨Z357,Z6468,Z357,Z357⟩,Z1745,(R u128 (R u120 Z2877 120) 128),(R Z4861 u96 96)⟩,⟨(R Z588 u16 16),Z2018,Z3432,(R (R (R Z5126 u26 26) u78 78) u127 127)⟩,⟨(R u84 Z972 84),(R u43 Z2250 43),Z3767,(R (R (R Z5527 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z6040 u16 16),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1419,(R u113 Z2603 113),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨Z390,(R Z6773 u16 16),Z390,Z390⟩,(R u107 Z1818 107),(R u126 Z2978 126),(R (R Z4970 u23 23) u87 87)⟩,⟨(R u109 Z657 109),(R u120 Z2081 120),Z3496,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩,⟨(R (R Z1064 u22 22) u23 23),(R u109 Z2317 109),Z3830,(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5608 u26 26) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1201,(R u45 (R u43 Z2394 43) 45),(R Z4052 u78 78)⟩,⟨⟨Z285,Z6220,Z285,Z285⟩,Z1575,Z2731,(R Z4558 u96 96)⟩,⟨⟨Z477,(R (R Z7333 u16 16) u92 92),Z477,Z477⟩,Z1888,(R u45 Z3121 45),(R Z5024 u112 112)⟩,⟨Z808,Z2206,Z3602,(R (R (R Z5422 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5711 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1286,(R u113 Z2512 113),(R Z4168 u78 78)⟩,⟨⟨Z333,Z6336,Z333,Z333⟩,(R u30 Z1636 30),Z2801,(R Z4771 u26 26)⟩,⟨⟨(R u107 Z542 107),(R Z7388 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1965,Z3322,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨(R u84 Z921 84),(R u107 Z2237 107),Z3733,(R (R (R Z5513 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5769 u96 96) u112 112),Z141,Z141⟩,Z1366,(R u113 Z2551 113),(R (R (R Z4369 u23 23) u26 26) u87 87)⟩,⟨⟨Z365,Z6484,Z365,Z365⟩,Z1768,(R u128 (R u120 Z2883 120) 128),(R Z4912 u78 78)⟩,⟨Z609,Z2047,Z3439,(R Z5132 u78 78)⟩,⟨(R u84 Z1019 84),(R u107 Z2277 107),Z3774,(R (R Z5533 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z6064 u92 92),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1466,(R u113 Z2617 113),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z397,(R (R Z6922 u16 16) u92 92),Z397,Z397⟩,Z1837,(R u126 Z2991 126),(R (R (R Z4976 u23 23) u87 87) u124 124)⟩,⟨(R u109 Z664 109),Z2088,Z3506,(R (R Z5224 u23 23) u87 87)⟩,⟨(R Z1090 u87 87),(R u109 Z2325 109),Z3859,(R (R (R Z5554 u23 23) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5620 u26 26) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1239 84),(R Z2457 u16 16),(R Z4070 u26 26)⟩,⟨⟨(R Z295 u78 78),(R (R Z6256 u16 16) u92 92),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1582,(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨Z499,(R (R Z7343 u16 16) u92 92),Z499,Z499⟩,(R u45 Z1898 45),(R u109 Z3150 109),(R Z5046 u127 127)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2221 43),Z3619,(R (R (R (R Z5426 u22 22) u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5742 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1304,(R u113 Z2518 113),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R Z347 u87 87),Z6420,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u49 (R u1 Z1694 1) 49),(R u120 Z2819 120),(R (R Z4815 u23 23) u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z7593 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1988,Z3339,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩,⟨Z926,(R u107 Z2241 107),Z3758,(R (R (R (R Z5518 u23 23) u26 26) u87 87) u124 124)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5854 u112 112) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,Z1384,(R u113 Z2557 113),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R Z377 u16 16),Z6620,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1780,(R u49 Z2908 49),(R (R Z4923 u23 23) u87 87)⟩,⟨(R Z615 u92 92),Z2051,Z3463,(R (R Z5143 u78 78) u112 112)⟩,⟨(R u84 Z1031 84),(R u45 Z2307 45),Z3810,(R (R (R Z5537 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨Z218,Z6080,Z218,Z218⟩,(R u30 Z1473 30),(R u120 (R u84 Z2661 84) 120),(R (R (R Z4411 u23 23) u87 87) u124 124)⟩,⟨⟨Z404,(R Z7062 u16 16),Z404,Z404⟩,Z1853,(R u43 Z3011 43),(R Z4992 u96 96)⟩,⟨(R u30 Z688 30),(R u45 (R u43 Z2103 43) 45),Z3545,(R (R (R Z5232 u23 23) u87 87) u124 124)⟩,⟨Z1125,Z2329,Z3864,(R (R Z5566 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1137,(R u45 Z2336 45),Z3881⟩,⟨⟨(R u65 Z232 65),(R Z6108 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1515 u94 94),(R u49 Z2692 49),(R (R Z4432 u26 26) u96 96)⟩,⟨⟨(R u1 Z423 1),(R (R Z7297 u16 16) u92 92),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1875,Z3067,(R Z5007 u112 112)⟩,⟨(R Z748 u16 16),Z2176,Z3555,(R Z5271 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5657,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1267,(R u49 Z2491 49),(R (R (R Z4133 u23 23) u78 78) u87 87)⟩,⟨⟨Z304,Z6296,Z304,Z304⟩,Z1610,(R u120 Z2773 120),Z4624⟩,⟨⟨(R u43 Z519 43),(R (R Z7357 u16 16) u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u109 Z1931 109),(R u126 (R Z3209 u94 94) 126),(R (R Z5090 u22 22) u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2227 107),Z3672,(R (R Z5476 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5754 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1353,(R u49 Z2525 49),(R (R (R Z4314 u22 22) u23 23) u87 87)⟩,⟨⟨Z353,Z6462,Z353,Z353⟩,Z1742,(R u128 (R u120 Z2871 120) 128),(R (R (R Z4825 u23 23) u87 87) u127 127)⟩,⟨⟨Z565,(R Z7744 u92 92),Z565,Z565⟩,Z2006,Z3361,(R (R Z5119 u26 26) u78 78)⟩,⟨(R Z960 u20 20),(R u43 Z2247 43),Z3763,(R (R Z5524 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,Z6016,Z176,Z176⟩,(R Z1409 u92 92),(R u49 Z2588 49),(R (R (R Z4381 u23 23) u87 87) u96 96)⟩,⟨⟨Z384,(R Z6732 u16 16),Z384,Z384⟩,(R u43 Z1802 43),Z2949,(R (R Z4967 u23 23) u87 87)⟩,⟨(R u45 Z628 45),Z2064,Z3489,(R (R Z5167 u78 78) u112 112)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u45 Z2312 45),Z3818,(R (R (R Z5544 u23 23) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5587 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1144,(R u126 (R u109 Z2363 109) 126),(R Z3970 u127 127)⟩,⟨⟨Z262,Z6140,Z262,Z262⟩,(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62),(R u113 Z2714 113),(R Z4512 u127 127)⟩,⟨⟨Z460,(R Z7321 u16 16),Z460,Z460⟩,Z1885,Z3105,(R Z5015 u96 96)⟩,⟨Z774,Z2202,Z3578,(R (R (R Z5419 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5664 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1281,(R u113 Z2507 113),(R Z4144 u78 78)⟩,⟨⟨Z328,Z6320,Z328,Z328⟩,(R (R (R Z1623 u87 87) u96 96) u127 127),(R u126 Z2778 126),(R Z4692 u127 127)⟩,⟨⟨(R u43 Z530 43),(R Z7383 u16 16),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1955,(R Z3236 u64 64),(R (R (R Z5103 u23 23) u78 78) u87 87)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R u107 Z2232 107),Z3708,(R (R (R Z5510 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5760 u96 96) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1358 u94 94),(R u49 Z2530 49),(R Z4336 u22 22)⟩,⟨⟨Z359,Z6472,Z359,Z359⟩,Z1748,(R u120 Z2878 120),(R (R Z4865 u96 96) u124 124)⟩,⟨(R Z590 u16 16),Z2043,Z3433,(R Z5127 u78 78)⟩,⟨Z982,(R u43 Z2252 43),Z3769,(R (R (R Z5529 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨Z182,Z6044,Z182,Z182⟩,Z1420,(R u113 Z2605 113),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨Z392,(R Z6840 u92 92),Z392,Z392⟩,(R u107 Z1819 107),(R u126 Z2979 126),(R (R Z4972 u23 23) u87 87)⟩,⟨(R u109 Z659 109),Z2082,Z3498,(R (R (R Z5208 u22 22) u23 23) u87 87)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u109 Z2319 109),Z3842,(R (R (R (R Z5550 u23 23) u87 87) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5609 u26 26) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1222 u20 20) u22 22) u23 23),(R u45 (R u43 Z2395 43) 45),(R (R Z4065 u23 23) u87 87)⟩,⟨⟨Z289,(R Z6236 u16 16),Z289,Z289⟩,Z1576,Z2734,(R Z4560 u96 96)⟩,⟨⟨(R Z480 u26 26),(R Z7335 u16 16),(R Z480 u26 26),(R Z480 u26 26)⟩,Z1889,(R u126 (R u109 Z3137 109) 126),(R Z5028 u127 127)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u43 Z2212 43),Z3613,(R (R (R Z5423 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5720 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1287,(R u113 Z2513 113),(R (R Z4169 u78 78) u112 112)⟩,⟨⟨Z335,Z6340,Z335,Z335⟩,(R (R Z1650 u16 16) u64 64),Z2804,(R (R (R Z4799 u22 22) u23 23) u87 87)⟩,⟨⟨(R u107 Z545 107),(R Z7393 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1967,Z3324,(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨(R u84 Z922 84),(R u107 Z2238 107),Z3735,(R (R (R Z5514 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z5778 u96 96) u127 127),Z159,Z159⟩,Z1381,(R u113 Z2554 113),(R (R (R Z4370 u23 23) u26 26) u87 87)⟩,⟨⟨Z369,Z6488,Z369,Z369⟩,Z1769,(R u128 (R u120 Z2886 120) 128),(R Z4913 u78 78)⟩,⟨(R Z612 u92 92),Z2048,Z3452,(R (R Z5133 u78 78) u112 112)⟩,⟨(R u84 Z1021 84),(R u45 Z2299 45),Z3794,(R (R Z5534 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6070,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u30 Z1467 30),Z2628,(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨Z400,(R Z6926 u16 16),Z400,Z400⟩,Z1840,Z2999,(R (R (R Z4978 u23 23) u87 87) u127 127)⟩,⟨(R Z665 u78 78),(R u120 Z2091 120),Z3517,(R (R (R Z5225 u23 23) u87 87) u96 96)⟩,⟨(R Z1091 u87 87),(R u109 Z2326 109),Z3860,(R (R Z5559 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5624 u26 26) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 (R u84 Z1240 84) 120),(R (R Z2458 u16 16) u64 64),Z4077⟩,⟨⟨(R Z297 u78 78),(R Z6264 u16 16),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1584,(R u126 (R u120 Z2762 120) 126),(R (R Z4588 u96 96) u127 127)⟩,⟨⟨Z500,(R Z7345 u16 16),Z500,Z500⟩,(R u109 Z1918 109),(R u109 Z3151 109),(R (R Z5048 u112 112) u124 124)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2223 43),Z3620,(R (R (R (R Z5428 u22 22) u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5744 u112 112) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1305,(R u113 Z2521 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z348,Z6424,Z348,Z348⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z2839 u87 87) u127 127),(R (R (R Z4816 u23 23) u87 87) u96 96)⟩,⟨⟨(R u107 Z554 107),Z7662,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1990,Z3351,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124)⟩,⟨Z927,(R u43 Z2243 43),Z3759,(R (R (R (R Z5520 u23 23) u26 26) u87 87) u127 127)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5856 u112 112) u127 127),(R Z167 u20 20),(R Z167 u20 20)⟩,Z1385,(R u113 Z2558 113),(R (R Z4377 u23 23) u87 87)⟩,⟨⟨(R Z378 u16 16),Z6640,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1781,(R u49 Z2911 49),(R (R (R Z4952 u22 22) u23 23) u87 87)⟩,⟨(R Z616 u92 92),Z2053,Z3464,(R (R Z5147 u78 78) u127 127)⟩,⟨(R u84 Z1034 84),(R u45 Z2308 45),Z3811,(R (R (R Z5539 u23 23) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6084,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1503,(R u120 (R u84 Z2667 84) 120),(R (R (R Z4412 u23 23) u87 87) u124 124)⟩,⟨⟨Z405,(R Z7129 u92 92),Z405,Z405⟩,Z1856,(R u43 Z3018 43),Z4993⟩,⟨(R Z693 u16 16),(R u109 (R u107 Z2129 107) 109),Z3546,(R (R (R Z5234 u23 23) u87 87) u127 127)⟩,⟨Z1127,(R u45 Z2330 45),Z3866,(R (R (R Z5567 u23 23) u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5578 u23 23) u87 87) u112 112) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1140,(R u45 Z2338 45),Z3883⟩,⟨⟨(R u65 Z239 65),Z6112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1516 u94 94),(R u49 Z2693 49),(R (R Z4458 u26 26) u124 124)⟩,⟨⟨(R u65 Z437 65),(R Z7301 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1876,(R Z3073 u64 64),(R Z5009 u124 124)⟩,⟨(R Z749 u16 16),Z2177,Z3559,(R Z5300 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5658 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1275 u26 26),(R u49 Z2495 49),(R (R (R Z4135 u23 23) u78 78) u87 87)⟩,⟨⟨Z309,Z6300,Z309,Z309⟩,(R (R (R Z1620 u87 87) u96 96) u127 127),(R u126 (R u120 Z2774 120) 126),(R Z4632 u112 112)⟩,⟨⟨(R u43 Z522 43),(R (R Z7358 u16 16) u92 92),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1939,(R Z3232 u64 64),(R (R Z5096 u22 22) u78 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2228 107),Z3680,(R (R Z5494 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5755 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1354 u92 92) u94 94),(R u49 Z2526 49),(R (R (R Z4315 u22 22) u23 23) u87 87)⟩,⟨⟨Z354,Z6464,Z354,Z354⟩,Z1743,(R u128 (R u120 Z2874 120) 128),(R (R Z4828 u26 26) u96 96)⟩,⟨(R Z586 u16 16),Z2012,Z3399,(R (R Z5121 u26 26) u78 78)⟩,⟨(R u84 Z970 84),(R u43 Z2248 43),Z3764,(R (R Z5525 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,Z6032,Z178,Z178⟩,(R Z1410 u92 92),(R u49 Z2591 49),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨Z387,(R Z6767 u16 16),Z387,Z387⟩,Z1807,Z2960,(R (R Z4968 u23 23) u87 87)⟩,⟨(R u45 Z631 45),Z2067,Z3491,(R (R Z5171 u78 78) u127 127)⟩,⟨(R (R u84 Z1041 84) u92 92),(R u109 Z2313 109),Z3821,(R (R (R Z5545 u23 23) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5588 u26 26) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1145 u94 94),(R u45 (R u43 Z2383 43) 45),(R Z3980 u78 78)⟩,⟨⟨Z276,Z6184,Z276,Z276⟩,(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62),(R u113 Z2720 113),Z4517⟩,⟨⟨Z466,(R Z7324 u16 16),Z466,Z466⟩,Z1886,(R u45 Z3117 45),(R (R Z5018 u96 96) u124 124)⟩,⟨Z775,Z2203,Z3599,(R (R (R Z5420 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5669 u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1283,(R u113 Z2510 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z330,Z6328,Z330,Z330⟩,(R u30 Z1626 30),(R u126 Z2780 126),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u43 Z531 43),(R Z7384 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1959,Z3237,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨(R (R Z906 u20 20) u22 22),(R u107 Z2235 107),Z3716,(R (R (R (R Z5511 u23 23) u26 26) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5765 u96 96) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1359 u92 92) u94 94),(R u49 Z2531 49),(R Z4348 u22 22)⟩,⟨⟨Z360,Z6476,Z360,Z360⟩,Z1749,(R u128 (R u120 Z2880 120) 128),(R (R Z4867 u96 96) u127 127)⟩,⟨(R Z591 u16 16),Z2044,Z3434,(R Z5129 u78 78)⟩,⟨(R Z988 u87 87),(R u107 Z2270 107),Z3771,(R (R (R Z5531 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z6048,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1423,(R u113 Z2614 113),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z393,(R Z6885 u16 16),Z393,Z393⟩,(R u107 Z1827 107),(R u126 Z2989 126),(R (R Z4973 u23 23) u87 87)⟩,⟨(R u109 Z660 109),(R u120 Z2085 120),Z3500,(R (R (R Z5222 u23 23) u26 26) u87 87)⟩,⟨Z1076,(R u109 Z2320 109),Z3854,(R (R Z5552 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5610 u26 26) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R (R Z1223 u20 20) u22 22) u23 23) u56 56),(R u109 (R u107 Z2419 107) 109),(R (R Z4067 u23 23) u87 87)⟩,⟨⟨Z292,(R Z6248 u16 16),Z292,Z292⟩,Z1578,(R (R (R Z2756 u22 22) u56 56) u62 62),(R Z4566 u96 96)⟩,⟨⟨Z488,(R Z7337 u16 16),Z488,Z488⟩,Z1890,(R u126 (R u109 Z3139 109) 126),(R Z5042 u112 112)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u43 Z2213 43),Z3614,(R (R (R Z5424 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5738 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1292,(R u113 Z2515 113),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z341,Z6356,Z341,Z341⟩,Z1678,(R (R Z2810 u23 23) u56 56),(R (R (R Z4813 u23 23) u26 26) u87 87)⟩,⟨⟨(R u107 Z547 107),Z7426,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1984,Z3325,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨(R u84 Z923 84),(R u107 Z2239 107),Z3737,(R (R (R Z5515 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5787 u96 96) u124 124) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1382,(R u113 Z2555 113),(R (R (R Z4371 u23 23) u26 26) u87 87)⟩,⟨⟨(R Z374 u16 16),(R Z6538 u92 92),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1771,(R u120 Z2889 120),(R Z4915 u78 78)⟩,⟨Z613,Z2049,Z3460,(R Z5140 u78 78)⟩,⟨(R u84 Z1025 84),(R u45 Z2300 45),Z3795,(R (R Z5535 u23 23) u87 87)⟩⟩,⟨⟨⟨Z189,Z6072,Z189,Z189⟩,(R u30 Z1468 30),Z2636,(R (R (R Z4409 u23 23) u87 87) u124 124)⟩,⟨⟨Z402,(R Z6995 u92 92),Z402,Z402⟩,Z1847,(R u43 Z3005 43),(R Z4980 u26 26)⟩,⟨(R u30 Z677 30),(R u120 Z2094 120),Z3519,(R (R Z5229 u23 23) u87 87)⟩,⟨(R Z1094 u87 87),(R u109 Z2327 109),Z3861,(R (R Z5560 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5644 u26 26) u112 112) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u120 Z1243 120),(R (R Z2459 u16 16) u64 64),Z4079⟩,⟨⟨(R Z298 u78 78),(R Z6272 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1585,(R u126 Z2769 126),Z4592⟩,⟨⟨Z501,(R (R Z7354 u16 16) u92 92),Z501,Z501⟩,(R u109 Z1924 109),(R u128 (R u126 Z3185 126) 128),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2224 43),Z3641,(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5746 u112 112) u127 127),Z88,Z88⟩,Z1306,Z2522,Z4230⟩,⟨⟨(R Z350 u87 87),Z6444,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u113 (R u65 Z1720 65) 113),(R u120 Z2867 120),(R (R Z4819 u23 23) u87 87)⟩,⟨⟨(R u107 Z556 107),Z7663,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1993,Z3352,(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127)⟩,⟨Z934,(R u43 Z2244 43),Z3760,(R (R Z5521 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,Z5956,Z172,Z172⟩,Z1397,Z2575,(R (R Z4378 u23 23) u87 87)⟩,⟨⟨Z380,Z6676,Z380,Z380⟩,Z1782,(R u113 Z2928 113),(R Z4955 u22 22)⟩,⟨(R Z617 u92 92),Z2054,Z3465,(R (R Z5160 u78 78) u112 112)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u45 Z2309 45),Z3813,(R (R (R Z5541 u23 23) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6088,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1506,(R u120 (R u84 Z2673 84) 120),(R (R (R Z4420 u23 23) u87 87) u127 127)⟩,⟨⟨Z406,(R Z7182 u16 16),Z406,Z406⟩,Z1858,(R u107 Z3041 107),Z4996⟩,⟨Z724,(R u109 (R u107 Z2139 107) 109),Z3547,(R (R Z5244 u26 26) u124 124)⟩,⟨Z1128,(R u45 Z2331 45),Z3868,(R (R (R Z5571 u23 23) u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1142 u94 94),(R u109 Z2360 109),Z3884⟩,⟨⟨Z247,Z6124,Z247,Z247⟩,(R Z1517 u94 94),(R u49 Z2694 49),(R (R Z4468 u26 26) u127 127)⟩,⟨⟨Z455,(R Z7303 u16 16),Z455,Z455⟩,Z1879,(R Z3075 u64 64),(R Z5011 u127 127)⟩,⟨Z772,Z2178,Z3572,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5660 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1276 u26 26),(R u49 Z2505 49),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z315,Z6304,Z315,Z315⟩,(R (R Z1621 u96 96) u127 127),(R u126 (R u120 Z2775 120) 126),(R Z4648 u127 127)⟩,⟨⟨(R u43 Z525 43),(R (R Z7359 u16 16) u92 92),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1943,(R Z3234 u64 64),(R (R (R Z5097 u22 22) u78 78) u112 112)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2229 107),Z3684,(R (R (R Z5500 u22 22) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5756 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1355 u92 92) u94 94),(R u49 Z2528 49),(R (R Z4318 u22 22) u26 26)⟩,⟨⟨Z356,Z6466,Z356,Z356⟩,Z1744,(R u128 (R u120 Z2875 120) 128),(R Z4859 u96 96)⟩,⟨(R Z587 u16 16),Z2017,Z3417,(R (R (R Z5122 u26 26) u78 78) u112 112)⟩,⟨(R u84 Z971 84),(R u43 Z2249 43),Z3765,(R (R Z5526 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6036,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1411 u92 92),(R u113 Z2602 113),(R (R (R Z4383 u23 23) u87 87) u96 96)⟩,⟨⟨Z388,(R (R Z6769 u16 16) u92 92),Z388,Z388⟩,(R u107 Z1815 107),(R (R Z2968 u26 26) u62 62),(R (R (R Z4969 u23 23) u87 87) u96 96)⟩,⟨(R u45 Z634 45),(R u120 Z2078 120),Z3493,(R (R Z5178 u78 78) u112 112)⟩,⟨Z1042,(R u109 Z2315 109),Z3823,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5603 u26 26) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1147 u94 94),(R u45 (R u43 Z2393 43) 45),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z283,Z6188,Z283,Z283⟩,Z1572,(R u113 Z2726 113),(R Z4554 u96 96)⟩,⟨⟨Z472,(R Z7332 u16 16),Z472,Z472⟩,Z1887,(R u45 Z3119 45),(R (R Z5020 u96 96) u127 127)⟩,⟨Z776,Z2204,Z3601,(R (R (R (R Z5421 u22 22) u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5709 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1284,(R u113 Z2511 113),(R Z4160 u78 78)⟩,⟨⟨Z331,Z6332,Z331,Z331⟩,(R u30 Z1627 30),Z2787,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨(R u43 Z532 43),(R Z7385 u16 16),(R u43 Z532 43),(R u43 Z532 43)⟩,Z1964,Z3321,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96)⟩,⟨(R u84 Z920 84),(R u107 Z2236 107),Z3719,(R (R (R Z5512 u23 23) u26 26) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R Z5767 u96 96) u127 127),Z139,Z139⟩,Z1360,(R u49 Z2532 49),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨Z363,Z6480,Z363,Z363⟩,Z1754,(R u128 (R u120 Z2881 120) 128),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩,⟨Z602,Z2046,Z3437,(R Z5130 u78 78)⟩,⟨(R u84 Z1016 84),(R u107 Z2272 107),Z3773,(R (R (R Z5532 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨Z185,Z6056,Z185,Z185⟩,Z1432,(R u113 Z2616 113),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z394,(R Z6920 u16 16),Z394,Z394⟩,(R u107 Z1828 107),(R u126 Z2990 126),(R (R (R Z4974 u23 23) u87 87) u112 112)⟩,⟨(R u109 Z663 109),(R u120 Z2087 120),Z3501,(R (R Z5223 u23 23) u87 87)⟩,⟨Z1077,(R u109 Z2321 109),Z3858,(R (R Z5553 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5616 u26 26) u96 96) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R (R Z1224 u20 20) u22 22) u23 23) u56 56),(R u109 (R u107 Z2421 107) 109),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R Z294 u78 78),(R (R Z6254 u16 16) u92 92),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1579,(R (R Z2757 u22 22) u56 56),(R Z4568 u96 96)⟩,⟨⟨Z489,(R Z7339 u16 16),Z489,Z489⟩,(R u45 Z1892 45),(R u126 (R u109 Z3141 109) 126),(R Z5044 u124 124)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u43 Z2214 43),Z3618,(R (R (R Z5425 u22 22) u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5740 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1293,(R u113 Z2516 113),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z344,Z6404,Z344,Z344⟩,(R u49 (R u1 Z1688 1) 49),(R u120 Z2816 120),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨(R u107 Z548 107),(R Z7445 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1985,Z3328,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨(R u84 Z924 84),(R u107 Z2240 107),Z3756,(R (R (R (R Z5516 u23 23) u26 26) u87 87) u112 112)⟩⟩,⟨⟨⟨Z163,(R Z5802 u112 112),Z163,Z163⟩,Z1383,(R u113 Z2556 113),(R (R (R Z4372 u23 23) u26 26) u87 87)⟩,⟨⟨(R Z375 u16 16),(R Z6540 u92 92),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1775,(R u49 Z2902 49),(R (R Z4920 u78 78) u127 127)⟩,⟨(R Z614 u92 92),Z2050,Z3462,(R Z5142 u78 78)⟩,⟨(R u84 Z1027 84),(R u45 Z2301 45),Z3800,(R (R Z5536 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6076,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u30 Z1471 30),(R (R Z2651 u20 20) u56 56),(R (R (R Z4410 u23 23) u87 87) u124 124)⟩,⟨⟨Z403,(R Z7056 u16 16),Z403,Z403⟩,Z1850,(R u43 Z3009 43),(R Z4982 u26 26)⟩,⟨(R u30 Z679 30),(R Z2097 u112 112),Z3521,(R (R (R Z5230 u23 23) u87 87) u112 112)⟩,⟨Z1124,(R u109 Z2328 109),Z3863,(R (R (R Z5565 u23 23) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5646 u26 26) u112 112) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u120 (R u84 Z1246 84) 120),(R (R Z2460 u16 16) u64 64),(R Z4084 u96 96)⟩,⟨⟨(R Z299 u78 78),(R Z6280 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1588,(R u126 (R u120 Z2771 120) 126),Z4596⟩,⟨⟨(R Z507 u78 78),(R (R Z7355 u16 16) u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u109 Z1925 109),(R u128 (R u126 Z3195 126) 128),(R Z5067 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2225 43),Z3649,(R (R Z5449 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5751 u124 124) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1341,(R u49 Z2523 49),Z4232⟩,⟨⟨(R Z351 u87 87),Z6452,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u113 (R u65 Z1723 65) 113),(R u128 (R u120 Z2868 120) 128),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨(R u107 Z557 107),(R Z7741 u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1994,Z3353,(R (R Z5115 u26 26) u78 78)⟩,⟨Z936,(R u43 Z2245 43),Z3761,(R (R (R Z5522 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5972,(R u84 Z173 84),(R u84 Z173 84)⟩,(R Z1407 u92 92),(R u49 Z2576 49),(R (R Z4379 u23 23) u87 87)⟩,⟨⟨Z381,Z6696,Z381,Z381⟩,Z1784,Z2942,(R Z4957 u22 22)⟩,⟨Z618,Z2058,Z3467,(R (R Z5164 u78 78) u127 127)⟩,⟨(R (R u84 Z1037 84) u92 92),(R u45 Z2310 45),Z3814,(R (R (R Z5542 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6092,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1513 u94 94),Z2681,(R Z4422 u26 26)⟩,⟨⟨(R u1 Z414 1),(R Z7249 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1859,(R u107 Z3045 107),Z5003⟩,⟨(R Z746 u16 16),(R u109 (R u107 Z2140 107) 109),Z3551,(R (R Z5246 u26 26) u127 127)⟩,⟨Z1131,(R u45 Z2333 45),Z3875,(R (R (R Z5572 u23 23) u87 87) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15286 ok15286)
