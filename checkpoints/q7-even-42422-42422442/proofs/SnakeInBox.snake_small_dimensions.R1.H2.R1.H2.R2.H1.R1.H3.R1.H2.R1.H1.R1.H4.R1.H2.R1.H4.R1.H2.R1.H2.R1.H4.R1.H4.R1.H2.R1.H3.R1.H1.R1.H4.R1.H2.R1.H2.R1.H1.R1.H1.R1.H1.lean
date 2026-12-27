import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 1044936279962468488) (lf 9371765731446508404766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527527676485877828) (lf 1044909887320260616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 855775192826560548) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111941) (lf 878296495538143256) (lf 110512261111941) (lf 110512261111941)) (node (lf 92487031319406406267060242) (lf 123156845821996) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125265038) (lf 855777391849848844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 1153014974235623462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704458261) (lf 1144024269602144328) (lf 5704458261) (lf 5704458261)) (node (lf 4362543129) (lf 112163608428616) (lf 4362543129) (lf 4362543129)) (node (lf 1827033) (lf 81367081975828) (lf 1827033) (lf 1827033)) (node (lf 17249001705) (lf 1062963868517138480) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960965571011592206) (lf 1080969473349779520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325087) (lf 14160363556) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 134151559610406) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 1153055658985029712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 8265069173412979130398) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560226109437932765320) (lf 1153024867827154952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 103358119936036) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 7852154917) (lf 131953610063926) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573325) (lf 855785088431357964) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 9002947947960004640806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550600218) (lf 139651667968076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 936830091722620948) (lf 5973385289) (lf 5973385289)) (node (lf 1108019664322756792) (lf 9002857882564526833714) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1368227) (lf 1080987065535823968) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 134155384815652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942040) (lf 101167015591986) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 7379535391378320605224) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 294924) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 846777889042399268) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365067) (lf 11543085091) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930791) (lf 113262180548666) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353681) (lf 1098992666072973324) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837160) (lf 8781505956480817807402) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094446217) (lf 10201727000) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 1004403881100640264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 1153022669609173012) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 1153029269094957112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503646887) (lf 7600815246673852039192) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 1099000916571226162) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 17181376568) (lf 1925315) (lf 1925315)) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 8265069178910537269288) (lf 16040386703) (lf 16040386703)) (node (lf 61028331806735) (lf 103358119837708) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218401956012) (lf 140750239547428) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7600770206283894702214) (lf 1144021520219095098) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100617327796375) (lf 8855355995265201438784) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 1062927584633159694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1098979471933243440) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 11275468840) (lf 1269899) (lf 1269899)) (node (lf 69823350956063) (lf 1004417076045676564) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 11945787428) (lf 2056403) (lf 2056403)) (node (lf 17249067201) (lf 9002947961154144174142) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727649128485) (lf 123155503644696) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 140753864646772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 129756331606096) (lf 6778560549) (lf 6778560549)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 10994736873683535806474) (lf 102265185058846) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147973) (lf 7010510420318724866056) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 140748628738084) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 1008913529116033048) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089973376620322978) (lf 7822257256844736544822) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412365) (lf 97859890708492) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1044926379994775590) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295441557) (lf 13691805772) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 116561655005256) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 855765297221894164) (lf 1728711) (lf 1728711)) (node (lf 17248985305) (lf 1071986461069115440) (lf 17248985305) (lf 17248985305))) (node (node (lf 86441664369572064459407374) (lf 1008916277358231624) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 116010825220132) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 17181261866) (lf 1843423) (lf 1843423)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 116558836432926) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 78067741605900) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 127550328537124) (lf 15638012073) (lf 15638012073))) (node (node (lf 909820593553129611) (lf 878304193193394216) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852236857) (lf 7822284280641524072506) (lf 7852236857) (lf 7852236857)) (node (lf 132505178595529) (lf 882808885621522444) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 828755793683021866) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 131955220676686) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 6789203541226405904404) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 1153025970157371442) (lf 8523833403) (lf 8523833403))) (node (node (lf 3020201989) (lf 17046831230) (lf 3020201989) (lf 3020201989)) (node (lf 141300197744829) (lf 122607894986800) (lf 141300197744829) (lf 141300197744829)) (node (lf 876647) (lf 114361155321906) (lf 876647) (lf 876647)) (lf 3490079))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 15839109290) (lf 9371783751342576058408) (lf 15839109290) (lf 15839109290)) (node (lf 130306155323595) (lf 12616957964) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429734148749317144652) (lf 1062950674377408548) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956871) (lf 878304194132918326) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 123157785346106) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906966672) (lf 140753326931980) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1153054011597586640) (lf 1153035865225297962) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 828746454143238280) (lf 900806796556959774) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 1728524) (lf 4362575917) (lf 4362575917)) (node (lf 614427) (lf 7674701299961603538964) (lf 614427) (lf 614427)) (node (lf 141304358953199) (lf 8707908139066776682552) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1384489) (lf 7084369463003828371480) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1004417078461595704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 127555966140476) (lf 1597603) (lf 1597603)) (lf 3277107))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 130853293572238) (lf 116559507521576) (lf 130853293572238) (lf 130853293572238)) (node (lf 100948774286038799349235726) (lf 129749620129804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574799) (lf 1044949469739221028) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114358941237384) (lf 1008913531800387648) (lf 114358941237384) (lf 114358941237384)) (node (lf 9076653869361651925158) (lf 8855365002464456196160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 1153024868229808142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023667) (lf 936852081955274800) (lf 2023667) (lf 2023667))) (node (node (lf 12550660251) (lf 864791193677463606) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 14966636582) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 13153894436) (lf 2056347) (lf 2056347)) (node (lf 17248821441) (lf 1153051259730493502) (lf 17248821441) (lf 17248821441))) (node (node (lf 31339370061833) (lf 6862945487022662680606) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 9127100424) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 129757942218856) (lf 16443613413) (lf 16443613413)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 129204227498123) (lf 9371810767442782191646) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 855758700152225800) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 846770192460890148) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793297612932) (lf 1144021517937393688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094107699) (lf 7822284278442500816950) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192783) (lf 114354578391052) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 6936777503711955402790) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 139651399532616) (lf 12953526441) (lf 12953526441)) (node (lf 2023647) (lf 1062930883167944724) (lf 2023647) (lf 2023647)) (node (lf 16443449529) (lf 140753863868464) (lf 16443449529) (lf 16443449529))) (node (node (lf 999903581552459926) (lf 927853683088670796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 122608297689124) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 12751192112) (lf 1843297) (lf 1843297)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 9372026940224896368670) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 81366276538380) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 17180262436) (lf 7449960491) (lf 7449960491))) (node (node (lf 1207006484530044938) (lf 954870334661230632) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4093943829) (lf 7600959380553625829434) (lf 4093943829) (lf 4093943829)) (node (lf 123709085556937) (lf 140750105313292) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363561) (lf 140748897255466) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001394393259) (lf 131955623329876) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368537) (lf 9002812830075578630164) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 9003074055346641010738) (lf 16846315707) (lf 16846315707))) (node (node (lf 10846928731713944436742) (lf 7526983234382605828120) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1153027620231151800) (lf 127558314950704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 17181327410) (lf 1990885) (lf 1990885)) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 12819194023) (lf 105564391079976) (lf 12819194023) (lf 12819194023)) (node (lf 130306960629957) (lf 15972810764) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1044938474622779428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892722831) (lf 12215148598) (lf 13892722831) (lf 13892722831)) (node (lf 105015777091751) (lf 7527172407557188288576) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 9529851918) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 1098976173398310960) (lf 16846348531) (lf 16846348531))) (node (node (lf 972878684850667656) (lf 1080950781652107294) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 14160363532) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 8707800032884510294036) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 1153025970828460092) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57727112241189) (lf 102264782405656) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 140752455139384) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 114361960628286) (lf 7852597349) (lf 7852597349)) (lf 3359031))) (node (node (node (lf 110510650499207) (lf 107212988088350) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695672361) (lf 139649252048936) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967751) (lf 91262686642188) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503521126143666995278) (lf 140751447654436) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403094675) (lf 1144021520621748288) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 97866467393556) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 936853181466918960) (lf 17114783987) (lf 17114783987))) (node (node (lf 14832607381) (lf 864793392700719162) (lf 14832607381) (lf 14832607381)) (node (lf 106115691372703) (lf 14966784056) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 15972810788) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 9002947964452679057476) (lf 3227907) (lf 3227907))) (node (node (lf 89464347826477860678582280) (lf 8855193846986918133790) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165191) (lf 114358336749576) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 130857722298476) (lf 1892455) (lf 1892455)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 109961766567966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 1153022668803866632) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175145191) (lf 1098971775351734308) (lf 16175145191) (lf 16175145191))) (node (node (lf 1006739467) (lf 878307491057238046) (lf 1006739467) (lf 1006739467)) (node (lf 4094058533) (lf 112162400469046) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192777) (lf 17180262412) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1153024869840420902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 1080987068958376032) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 7674593213570546450452) (lf 2023575) (lf 2023575)) (node (lf 15638143161) (lf 8707691962986127622194) (lf 15638143161) (lf 15638143161))) (node (node (lf 303139) (lf 1008919575893114958) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 127558314950692) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348688) (lf 15838576688) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 59927477755949) (lf 7600878305864728363048) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 936830091722391564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 936846584397053988) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 1144021519011135528) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363716799950966112292) (lf 109963645616186) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132505178579089) (lf 1098986069003108364) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 9002839863767970807850) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573028832560971784) (lf 918817896531591192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150620029098) (lf 139654083887216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777865) (lf 7674674278363839266836) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902529118) (lf 9002857885863061717048) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11342766215) (lf 86871619387416) (lf 11342766215) (lf 11342766215)) (node (lf 1597507) (lf 950363986925699122) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 114361557975096) (lf 1990887) (lf 1990887)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 16040583339) (lf 8265060171711282511912) (lf 16040583339) (lf 16040583339)) (node (lf 1062970472097464516) (lf 93461307228172) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 936853181466918948) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 918841538850160698) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669479) (lf 8855337980866691924032) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 1062927584633061390) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 882806686598234160) (lf 2007157) (lf 2007157))) (node (node (lf 2080595979) (lf 864783497096069160) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 122608163454988) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1153055654958497812) (lf 1827019) (lf 1827019)) (node (lf 9445881518900173848766) (lf 8560226102284798001212) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57728185999399) (lf 112160387203096) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 1099000918584492112) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 134153170223166) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 92918464454789) (lf 1335440) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124835161333661736) (lf 109962706092076) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 131405532684431) (lf 93461709930508) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 140753326932004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 1008916280780783688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 139650862661696) (lf 3825655833) (lf 3825655833)) (node (lf 581655) (lf 114359142055956) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 1062957271447273520) (lf 16577781943) (lf 16577781943))) (node (node (lf 14765490330) (lf 1144016569598197818) (lf 14765490330) (lf 14765490330)) (node (lf 140200686117023) (lf 15571083368) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843421) (lf 97867675353126) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 1153049061915164752) (lf 3293443) (lf 3293443))) (node (node (lf 128105521160329) (lf 6863008537417445982238) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 74770012209160) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 17181868148) (lf 7449927719) (lf 7449927719)) (lf 3408201))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 127555698237576) (lf 7084387480700872769566) (lf 127555698237576) (lf 127555698237576)) (node (lf 99135164195684672269221896) (lf 140746615455752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 936839987327189028) (lf 16577847527) (lf 16577847527))) (node (node (lf 92919001391241) (lf 878304192119652376) (lf 92919001391241) (lf 92919001391241)) (node (lf 133603213631667) (lf 131952938975276) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 936842186350477324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 828753594659766310) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268876947) (lf 927853686511222860) (lf 10268876947) (lf 10268876947)) (node (lf 3825541145) (lf 8265069196502723313736) (lf 3825541145) (lf 3825541145)) (node (lf 1777863) (lf 801722100888141844) (lf 1777863) (lf 1777863)) (node (lf 17249001657) (lf 1098992666072973360) (lf 17249001657) (lf 17249001657))) (node (node (lf 10551960982613777399830) (lf 12886081600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 14965669924) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 17181229094) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1153051262549065832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 8855364983772758523934) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262138234951729288) (lf 8560145008904202862600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 104457765781540) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 7852154901) (lf 139650191573046) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595533) (lf 1062950674377408524) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 1153035864956862502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 116562057658446) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385241) (lf 1062930883168043028) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760108089528) (lf 1153024870645727282) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1400995) (lf 15033565280) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 17181597732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564909264) (lf 103366038880306) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408159))) (node (node (node (lf 107762072748165) (lf 3195245) (lf 107762072748165) (lf 107762072748165)) (node (lf 59927477723149) (lf 7600896320263237877800) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 11408850956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 855785088431357988) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 11544059948) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 8265096210403906191418) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906966728) (lf 140751447654412) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 1153029268155433002) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 119307280490633) (lf 1143997877900525592) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 1044951121154342920) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 8560136008302017871892) (lf 761883) (lf 761883)) (node (lf 141304358985975) (lf 8781587028970692018232) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15503515783) (lf 92369177608216) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 140751649783858) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 104466221613116) (lf 1925283) (lf 1925283)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 16040583311) (lf 113260972589096) (lf 16040583311) (lf 16040583311)) (node (lf 61028197556239) (lf 104457765683212) (lf 61028197556239) (lf 61028197556239)) (node (lf 1067481769849749676) (lf 936856480001851428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642742935) (lf 112163071557696) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206549) (lf 9002812826777043746830) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800691) (lf 140749836845104) (lf 8523800691) (lf 8523800691))) (node (node (lf 1532059) (lf 1144006673993547816) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 140752454844436) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 12348489764) (lf 1728667) (lf 1728667)) (node (lf 141304358904001) (lf 1153035866567475262) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 31338833158153) (lf 9371954879332323426328) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 140753864745076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 130855843250256) (lf 15906709733) (lf 15906709733)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 9371783745845017919518) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035271) (lf 8560036922513145774088) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 93461709930532) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 1080971123154092056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089971177395601554) (lf 8264979114614571089974) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434573) (lf 101158828245004) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1062940778772693030) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235077) (lf 1144026468625399884) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107875993) (lf 8855446071655795523656) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023635) (lf 882786895388770324) (lf 2023635) (lf 2023635)) (node (lf 17248985273) (lf 1099008059235991600) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421577519247) (lf 1080973871396290632) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551833759) (lf 122607894986788) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 11945787440) (lf 1827023) (lf 1827023)) (lf 3293453))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 123155906297886) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 78068546912268) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 129749620228132) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1206988890263601156) (lf 878307491728326696) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825508373) (lf 8855301948771138011194) (lf 3825508373) (lf 3825508373)) (node (lf 114912858284177) (lf 936852081955274764) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107241) (lf 846770192460939306) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 1144046257687216240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399648923) (lf 139651802185806) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272277) (lf 6936777493816350752788) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 8781587025672157134898) (lf 17114816755) (lf 17114816755))) (node (node (lf 6778363941) (lf 6862900447727854010392) (lf 6778363941) (lf 6778363941)) (node (lf 141300197744825) (lf 116011093688368) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 127555295051826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 129754989961386) (lf 7600923341861002149928) (lf 129754989961386) (lf 129754989961386)) (node (lf 130305886871749) (lf 13959299084) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 1071957873766367268) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113809185431687) (lf 878307492667850806) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015777091763) (lf 131953878499386) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906933904) (lf 140753461166092) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577896691) (lf 1153049059365027882) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 918821195066474526) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115557187757) (lf 1826828) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007643) (lf 1153025968144105492) (lf 1007643) (lf 1007643)) (node (lf 141304358953151) (lf 9003074058645175894072) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 26940786663461) (lf 8264961083723387158552) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115943859833552900) (lf 1044957721445335096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 130854501072956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413))) (node (node (node (lf 9740205152082650513412) (lf 3539327) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130854635782286) (lf 123156577386536) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929465358) (lf 130849265975308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 1062963868517138468) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13959831694) (lf 1080971125838446656) (lf 13959831694) (lf 13959831694)) (node (lf 9076653869361651925142) (lf 113262583201856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 8560226076996030562318) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089207) (lf 1044938474622779440) (lf 2089207) (lf 2089207))) (node (node (lf 12550627475) (lf 1008906381753581622) (lf 12550627475) (lf 12550627475)) (node (lf 12953575611) (lf 1826864) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956932425629850) (lf 13959299108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1157564758318907584) (lf 1153052359242137662) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 57728186064937) (lf 7084306415907579953182) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 9127198728) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 130857453863016) (lf 15906676933) (lf 15906676933)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 7600959365160463040542) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906181) (lf 1044909887320358920) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 855777391849848868) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379454317793767399558) (lf 819744752982736926) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825623077) (lf 105565330604086) (lf 3825623077) (lf 3825623077)) (node (lf 53331750395977) (lf 129749620228108) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 8560118003799113007142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 8265069198701746569292) (lf 12953526425) (lf 12953526425)) (node (lf 1826967) (lf 1071938082556903444) (lf 1826967) (lf 1826967)) (node (lf 17248887001) (lf 6936804531906789441586) (lf 17248887001) (lf 17248887001))) (node (node (lf 999903581552459918) (lf 1008918476381487180) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356260921) (lf 116012436029476) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 13153894448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293455))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 81367081844748) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 828760191729549348) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 1080971124227833896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236837) (lf 7822320309438543102010) (lf 7852236837) (lf 7852236837)) (node (lf 132505178579145) (lf 1071961172301299724) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 6789203553321033809962) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573028832560988180) (lf 837753103238774808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 139652204838996) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1153019371074240532) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 1153051258925187122) (lf 16846250171) (lf 16846250171))) (node (node (lf 10847144912192706764834) (lf 7600770210677578252312) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140750441922748) (lf 129756532932656) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 103366441533496) (lf 1876163) (lf 1876163)) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 9371810772940340330536) (lf 11476983951) (lf 11476983951)) (node (lf 990906280989769924) (lf 16375513100) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057823949) (lf 1062952873400696868) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480971) (lf 13087719478) (lf 10671480971) (lf 10671480971)) (node (lf 105015777091735) (lf 7600959383852160712768) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 130851414065166) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 140749434142768) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850651272) (lf 10604380190) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105565801365676) (lf 14965669900) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810635) (lf 9002947938064399990804) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 7674728343549600366652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377215173) (lf 1098994320306765886) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 127556100358206) (lf 7047258181) (lf 7047258181)) (lf 3408183))) (node (node (node (lf 92919001325703) (lf 107214598701110) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446957) (lf 100067101294636) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858267791) (lf 846767993437601804) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541573198) (lf 140753058463780) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 101165002326036) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 1044939574134423600) (lf 16577880247) (lf 16577880247))) (node (node (lf 12617728148) (lf 900822189719748666) (lf 12617728148) (lf 12617728148)) (node (lf 140200686117047) (lf 14966816828) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 16375513124) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 1153035866970128452) (lf 3252619) (lf 3252619))) (node (node (lf 101716168335497) (lf 92369580261406) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503777927) (lf 127552476479496) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 134156257230956) (lf 7449944167) (lf 7449944167)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7600977379558972555294) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7231970428395444469768) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 140748897206308) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 900827138461597726) (lf 2885787659) (lf 2885787659)) (node (lf 4094058517) (lf 113261912113206) (lf 4094058517) (lf 4094058517)) (node (lf 12396716465226540220488) (lf 828760191729549324) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913457) (lf 8560145025396877279270) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 15033172003) (lf 10671562903) (lf 10671562903)) (node (lf 94902964506261946789871642) (lf 8855446073854818779212) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798002143725928598) (lf 7674611227969055965204) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153056760913527000) (lf 9002839868166017318962) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 319523) (lf 1080977169931173966) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 129756532932644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457315920) (lf 15972810800) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 8264961092519480180776) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1062930883167813644) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1062947375842476068) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789794823) (lf 900827139401121836) (lf 43432789794823) (lf 43432789794823)) (node (lf 11363716799950966112276) (lf 112162668904506) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132506252353737) (lf 140750642249740) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 1153022671085568042) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84122774184073) (lf 927825095786348568) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 116007603830792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 8707691946493453205524) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902398014) (lf 8560145035292481929272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503532199) (lf 6715371531134182948888) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 1004407182454145074) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 127555697705016) (lf 1892547) (lf 1892547)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 16040419471) (lf 8855355982071061905448) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472298815684) (lf 3221520396) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994218402152652) (lf 1044939574134423588) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113810124955783) (lf 1080971125435793466) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841255) (lf 109964048269376) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 140747018108942) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 936849882931986480) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959676955) (lf 900812294115098664) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 129756532932620) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 11140382756) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 1153035866433257532) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241161) (lf 113259898847256) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 140752455336016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 17181425726) (lf 7315693605) (lf 7315693605)) (lf 3391803))) (node (node (node (lf 110510650499205) (lf 1597584) (lf 110510650499205) (lf 110510650499205)) (node (lf 1369155862660481064) (lf 112161729380396) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 8781650092566125297862) (lf 801734195516096524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1099009158747635748) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 1080973874818842696) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 7600977402648716738632) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 134150351650836) (lf 974871) (lf 974871)) (node (lf 17249001717) (lf 1098986069003108400) (lf 17249001717) (lf 17249001717))) (node (node (lf 120958896783508) (lf 900825488254632000) (lf 120958896783508) (lf 120958896783508)) (node (lf 12819325111) (lf 2097363) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 101166210285606) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 9003074071839315427408) (lf 3326211) (lf 3326211))) (node (node (lf 101166412513416) (lf 7084369466302363254814) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535120437257) (lf 828737101985251336) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 91262686642212) (lf 16040927463) (lf 16040927463)) (lf 3424585))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 7527109338470707314718) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 747672308155727880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1044926379994693668) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 878307490654584856) (lf 110511187435657) (lf 110511187435657)) (node (lf 133602945163411) (lf 139649520484396) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 1062942977795899404) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 846767993437683750) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408787) (lf 1080976073842098252) (lf 14295408787) (lf 14295408787)) (node (lf 35737953443865) (lf 8855365006862502707272) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 828743699055018004) (lf 2023641) (lf 2023641)) (node (lf 16577798329) (lf 140751447654448) (lf 16577798329) (lf 16577798329))) (node (node (lf 10551960982613777399822) (lf 1144019868133081152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866527) (lf 116010422517796) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 11408900138) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 1153052362060709992) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 113260301500446) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 8781505937789120135176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 107756703318052) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 4094107685) (lf 7527136375461634375738) (lf 4094107685) (lf 4094107685)) (node (lf 114912858316945) (lf 1098979471933243404) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 1153055656166457382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 16107462768) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559979) (lf 8855446074954330406990) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 1098959680723877908) (lf 6510288969) (lf 6510288969)) (node (lf 1153055660596461752) (lf 7674701316454277955634) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1466531) (lf 1144037460319125600) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 17181696036) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 843877) (lf 104465550524466) (lf 843877) (lf 843877)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884139) (lf 8264979106917989695528) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 393228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 936849882931986468) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 11543273516) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855654) (lf 116560715481146) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8265082710607389065360) (lf 1071986461069115404) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153054011731837136) (lf 8707800044979138199594) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 119309428007061) (lf 756691608480841758) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575931) (lf 1044957718224109576) (lf 4362575931) (lf 4362575931)) (node (lf 679963) (lf 9002857866071852417044) (lf 679963) (lf 679963)) (node (lf 141304358985967) (lf 9002947957855609290808) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 127005875298439) (lf 94568200896536) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 140752455090226) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 107764756545596) (lf 1990851) (lf 1990851)) (lf 3178801))) (node (node (node (lf 22541666164743) (lf 3441023) (lf 22541666164743) (lf 22541666164743)) (node (lf 104465014505614) (lf 8265096200508301541416) (lf 104465014505614) (lf 104465014505614)) (node (lf 61028197523471) (lf 107756703219724) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994217999302828) (lf 1098986069003108388) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731948680) (lf 918841539252813888) (lf 9731948680) (lf 9731948680)) (node (lf 135802505322663) (lf 7822347334334842257472) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 9002839848374808018958) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 855787287454646320) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 11543904300) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 1728548) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 12616957988) (lf 2056395) (lf 2056395)) (node (lf 17248952545) (lf 8781695118660283990078) (lf 17248952545) (lf 17248952545))) (node (node (lf 57728185999397) (lf 131951596797976) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 882780298318807048) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 134154378182736) (lf 16443580645) (lf 16443580645)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 8855301933377975222302) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 1153014972222357512) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 801734195516096548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 10939990040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089973376418857106) (lf 102266795671606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412361) (lf 103358119936012) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 1098969576328527910) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408773) (lf 1008919579315667022) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 123158724870216) (lf 12416639145) (lf 12416639145)) (node (lf 1728663) (lf 936830091722522644) (lf 1728663) (lf 1728663)) (node (lf 16443580633) (lf 140753326932016) (lf 16443580633) (lf 16443580633))) (node (node (lf 105014031999119) (lf 13422952520) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 116011093688356) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 12348489776) (lf 2089183) (lf 2089183)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 9371954882630858309662) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214411) (lf 846754799297871884) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 130849266073636) (lf 1925227) (lf 1925227))) (node (node (lf 1207006482449645572) (lf 900827139132686376) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7852204069) (lf 105565599039546) (lf 7852204069) (lf 7852204069)) (node (lf 123709085573265) (lf 1062952873400696844) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363565) (lf 855777391849898026) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 1144046259834699888) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 123159530176596) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368585) (lf 7010564470111323176980) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 9002947954557074407474) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274378863047984037892) (lf 7084261376612771282968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 122608163455024) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 129754318340146) (lf 1892581) (lf 1892581)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 129754989961386) (lf 8265006128515753967656) (lf 129754989961386) (lf 129754989961386)) (node (lf 130306155323589) (lf 15570108428) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 1098979471933243428) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671497359) (lf 900827140072210486) (lf 10671497359) (lf 10671497359)) (node (lf 101717107957927) (lf 9372026955618059157562) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609772716176) (lf 9002677718788222386190) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16846332147) (lf 1153052357899960362) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667668) (lf 927828394321231902) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559227) (lf 14160265228) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608356753915930) (lf 7674728321559367811092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 9003083065844430651448) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31338833174565) (lf 100065759117336) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747322053) (lf 1062972119954849848) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 134153036005436) (lf 1876069) (lf 1876069)) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 107213658325027) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635749518) (lf 9371954888128416448552) (lf 130854635749518) (lf 130854635749518)) (node (lf 100949364644900102929432590) (lf 134148203511820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 1071971067906097188) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13959831688) (lf 12886237248) (lf 13959831688) (lf 13959831688)) (node (lf 9076626847213796245654) (lf 116561118134336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1153055654555844622) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 1062952873400696880) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 12214992950) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117051) (lf 14966734898) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 15570108452) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 1153055657777070142) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128457) (lf 7600815249972386922526) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 103363220307976) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 134155988795496) (lf 16443547845) (lf 16443547845)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 15772115115) (lf 8265042151815214858270) (lf 15772115115) (lf 15772115115)) (node (lf 128106595131529) (lf 1062924286098276360) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 936842186350477348) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454317793767399556) (lf 878301993499017246) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825623061) (lf 9371810780636921724982) (lf 3825623061) (lf 3825623061)) (node (lf 62127843418185) (lf 130849266073612) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1153022670817132582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691192343) (lf 1080980471888609364) (lf 3691192343) (lf 3691192343)) (node (lf 12416524441) (lf 8855365009061525962828) (lf 12416524441) (lf 12416524441)) (node (lf 2023623) (lf 1098959680723779604) (lf 2023623) (lf 2023623)) (node (lf 17248886969) (lf 7010591508201761865778) (lf 17248886969) (lf 17248886969))) (node (node (lf 999903581552427150) (lf 1080976070419546188) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356260913) (lf 122609505796132) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 13959299120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326223))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 94569274638376) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 828743699054886924) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 846774590507466788) (lf 16846266603) (lf 16846266603))) (node (node (lf 1207006484530044932) (lf 11275624488) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 7852236821) (lf 8265042167208377647162) (lf 7852236821) (lf 7852236821)) (node (lf 114912724066449) (lf 1098982770468175884) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363537) (lf 9002812842170206535722) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84628054252196339615170568) (lf 864774701003046936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 131956428636256) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843417) (lf 6936804515414115024916) (lf 1843417) (lf 1843417)) (node (lf 1144052310303654074) (lf 1153055656971763762) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10847144904496058220550) (lf 7822131139562495524888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140750441922744) (lf 17181696048) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 104465953177656) (lf 1876131) (lf 1876131)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 8265042157312772997160) (lf 16040419495) (lf 16040419495)) (node (lf 1062963875027697860) (lf 2097164) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823917) (lf 1098981670956531748) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955787) (lf 878307492936286266) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505339063) (lf 7822320312737077985344) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 17181032462) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 846777889042399280) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 1144001176435408926) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 122607894986764) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1153035863748902932) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 8560172059089269456956) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663433) (lf 9371810764144247308312) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 140752455188542) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 129755123646526) (lf 7047258149) (lf 7047258149)) (lf 3424567))) (node (node (node (lf 110511187370119) (lf 107215269789760) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446953) (lf 102266124582956) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 1062940778772611084) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541540430) (lf 1071986461069115428) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 131954281152576) (lf 4362543159) (lf 4362543159)) (node (lf 778263) (lf 103364025614356) (lf 778263) (lf 778263)) (node (lf 17114783975) (lf 1062953972912341040) (lf 17114783975) (lf 17114783975))) (node (node (lf 14765211796) (lf 1008908580776837178) (lf 14765211796) (lf 14765211796)) (node (lf 12953575583) (lf 14161526846) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 2097188) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1153052359644790852) (lf 3260675) (lf 3260675))) (node (node (lf 128105521160359) (lf 9371702681051725103134) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 17180983304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 17181802604) (lf 7047274535) (lf 7047274535)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8265060166213724373022) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 7674692286165279014920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257833) (lf 97859890708516) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885804043) (lf 918841536971112478) (lf 2885804043) (lf 2885804043)) (node (lf 7852236851) (lf 116560447045686) (lf 7852236851) (lf 7852236851)) (node (lf 12396716473473078771788) (lf 1098976173398310924) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856716849) (lf 1153025969352065062) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665770) (lf 123158993305676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 801722100888240148) (lf 1777753) (lf 1777753)) (node (lf 1153056760913526968) (lf 1153022671622438962) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 352291) (lf 13825605710) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 129757338239012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9445746397716005191888) (lf 16375513136) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 33538124849165) (lf 100066832859176) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1098959680723648524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1098976173398310948) (lf 16040943819) (lf 16040943819))) (node (node (lf 1216014781350232070) (lf 1008913530458210348) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11363716799950965997588) (lf 8265069188806141919290) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709085524113) (lf 1044949469739221004) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419314385) (lf 8707709972986590625834) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462613) (lf 1008889889079164952) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 122604673597448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777817) (lf 8781478922788425629716) (lf 1777817) (lf 1777817)) (node (lf 14093884496544365527102) (lf 9002866893062316474424) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875314855) (lf 7084306412609045069848) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 1004417078058942514) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 129754720993336) (lf 1892515) (lf 1892515)) (lf 3424553))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 12819161231) (lf 112161460944936) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 97859890610188) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 1071961172301299748) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892706439) (lf 12483584058) (lf 13892706439) (lf 13892706439)) (node (lf 105015642841239) (lf 7600977398250670227520) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 6936723447322287325198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1044936275599491120) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 918826692624613416) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 17181696012) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 11408850980) (lf 1826971) (lf 1826971)) (node (lf 17249067249) (lf 1153049060572987452) (lf 17249067249) (lf 17249067249))) (node (node (lf 31339370061861) (lf 116558433779736) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 140753059438696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 17181474884) (lf 7852564549) (lf 7852564549)) (lf 3506491))) (node (node (node (lf 92919001325701) (lf 878288798956634136) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 828755793682972684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 140753461166116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677893651) (lf 13423108168) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558553) (lf 8265060189303468556360) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 17181081620) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896681) (lf 140750642249776) (lf 16577896681) (lf 16577896681))) (node (node (lf 14765490324) (lf 927847086018904128) (lf 14765490324) (lf 14765490324)) (node (lf 105015911309471) (lf 2097375) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 104464745218086) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 1153051260938453072) (lf 3350935) (lf 3350935))) (node (node (lf 127555698237606) (lf 8264961087021922041886) (lf 127555698237606) (lf 127555698237606)) (node (lf 57729259970569) (lf 855758700152127496) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 828753594659684388) (lf 16577798375) (lf 16577798375)) (lf 3539273))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520700901422022666) (lf 7822257243650597011486) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485861384) (lf 6789149491433807593480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1062940778772611108) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 900827138058944536) (lf 110512261177481) (lf 110512261177481)) (node (lf 837769598262853778) (lf 7084387493895012302902) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535523156041) (lf 140748897206284) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718443) (lf 936839987327270950) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268876933) (lf 13691543628) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719513) (lf 113263120072776) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 846758097832935444) (lf 1777815) (lf 1777815)) (node (lf 17248985321) (lf 140753058463792) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777367054) (lf 918844284810657864) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819292319) (lf 122607492284452) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 129753781469226) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1153052362329145452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 8265096195010743402526) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 1153052355618258952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145129) (lf 114354578391076) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624500363) (lf 1144021518340046878) (lf 13624500363) (lf 13624500363)) (node (lf 4094107669) (lf 7600923351756606799930) (lf 4094107669) (lf 4094107669)) (node (lf 123709085573321) (lf 140749836845068) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 801734195516145706) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282224791) (lf 16107044931) (lf 12282224791) (lf 12282224791)) (node (lf 138001528627387) (lf 123159127523406) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288921) (lf 140747420860436) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 9002866889763781591090) (lf 2056315) (lf 2056315))) (node (node (lf 3020234789) (lf 16107307120) (lf 3020234789) (lf 3020234789)) (node (lf 106115691421881) (lf 140752455024682) (lf 106115691421881) (lf 106115691421881)) (node (lf 876645) (lf 107764085456946) (lf 876645) (lf 876645)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 12617883818) (lf 102265856147496) (lf 12617883818) (lf 12617883818)) (node (lf 114912724082885) (lf 11945787404) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 1044936275599491108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 13087637548) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407855638) (lf 8855446063959214129210) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855378520966094717072) (lf 1099008059235991564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731804368) (lf 9002947950159027896362) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 119309428007049) (lf 837756401773658142) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124077) (lf 140752454746120) (lf 4094124077) (lf 4094124077)) (node (lf 1007691) (lf 1153024868632461332) (lf 1007691) (lf 1007691)) (node (lf 141304358985919) (lf 1153035866164822072) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8486322021408760414342) (lf 6863008534118911098904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55530505183301) (lf 1004407182856798264) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990819) (lf 114361826410556) (lf 1990819) (lf 1990819)) (lf 3211569))) (node (node (node (lf 40133852209157) (lf 3473791) (lf 40133852209157) (lf 40133852209157)) (node (lf 130854635782310) (lf 8855392010868080934952) (lf 130854635782310) (lf 130854635782310)) (node (lf 100949364644900102929465414) (lf 114354578292748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 140750642249764) (lf 1957999) (lf 1957999))) (node (node (lf 114358941237384) (lf 954870336271843392) (lf 114358941237384) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 8265069192104676802624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 1153022669206519822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 882808885621522480) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 837769595913191478) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 1826852) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 12751192100) (lf 1663131) (lf 1663131)) (node (lf 17248952513) (lf 1153049060707205182) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112224777) (lf 139648178307096) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 140746615259144) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 17181573200) (lf 15638241477) (lf 15638241477)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 828737101985349640) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 828755793682972708) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 13087473688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8929061901273685835922) (lf 9371783759039157452854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434569) (lf 104457765781516) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 140748628820006) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954846693886673028) (lf 13825761358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 131954818023496) (lf 12416639129) (lf 12416639129)) (node (lf 1827015) (lf 1044916484390027284) (lf 1827015) (lf 1827015)) (node (lf 16443580601) (lf 140753461166128) (lf 16443580601) (lf 16443580601))) (node (node (lf 999886538786652302) (lf 1144024266179592264) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9371810785588751548574) (lf 122608163455012) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 12616958000) (lf 1826975) (lf 1826975)) (lf 3211535))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 131951999451166) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1062927584632881164) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 134148203610148) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 918841537642201128) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852204053) (lf 9371810782835944980538) (lf 7852204053) (lf 7852204053)) (node (lf 132505178595473) (lf 1071960072789655564) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 1062942977795948586) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330428896601853558792) (lf 17046986878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399583387) (lf 9371954912317672259668) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777877) (lf 7674647256766074994708) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 1153035865762168882) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368103) (lf 7379409281792660979736) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 116011227922480) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 134152364916786) (lf 1925349) (lf 1925349)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 15839232173) (lf 8855301938875533361192) (lf 15839232173) (lf 15839232173)) (node (lf 130306960662733) (lf 15838576652) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873069) (lf 140749836845092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124972175) (lf 1008913531129298998) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107957911) (lf 139650460008506) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 9529753614) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 828760191729549360) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 1008893187614048286) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685107373) (lf 14965571596) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 8560226080294565445652) (lf 1827037) (lf 1827037)) (node (lf 140204578824383) (lf 1153055657374416952) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 22542605918217) (lf 7084387477402337886232) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 1098994319904112696) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 17181409340) (lf 7315726437) (lf 7315726437)) (lf 3506485))) (node (node (node (lf 92918464454791) (lf 107214866432035) (lf 92918464454791) (lf 92918464454791)) (node (lf 35737416605737) (lf 131952670539816) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967755) (lf 17180164108) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584177088541573222) (lf 1098992666072973348) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9371900858127027437632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 9932406804) (lf 729159) (lf 729159)) (node (lf 2023607) (lf 140750105313328) (lf 2023607) (lf 2023607))) (node (node (lf 12684845205) (lf 1144014370574942262) (lf 12684845205) (lf 12684845205)) (node (lf 12953575607) (lf 14161477688) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 15838576676) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 8707800059272789360708) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999369) (lf 8264898036627138740254) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 104462731952136) (lf 15503843527) (lf 15503843527)) (node (lf 1099008067021611204) (lf 17181769832) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 8855337962174994251806) (lf 15771984011) (lf 15771984011)) (node (lf 128107668971721) (lf 140746615554056) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 1062942977795899428) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 864780749256523806) (lf 1138699) (lf 1138699)) (node (lf 7852204083) (lf 109963377180726) (lf 7852204083) (lf 7852204083)) (node (lf 62128917192781) (lf 134148203610124) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 8560136018197622521894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691241495) (lf 14228676692) (lf 3691241495) (lf 3691241495)) (node (lf 864792845495894168) (lf 113263388508236) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1630359) (lf 140747420762132) (lf 1630359) (lf 1630359)) (node (lf 17248755897) (lf 7674674294856513683506) (lf 17248755897) (lf 17248755897))) (node (node (lf 8191210140077751713934) (lf 13691387980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 127557509644324) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 15570108464) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350157) (lf 7084369471799921393704) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772246155) (lf 882786895388639244) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 855781789896425508) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 13087604776) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 8855337977568157040698) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556881) (lf 140750239547404) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347177) (lf 8707691958588081111082) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988168) (lf 900803498022076440) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010609527555859234970) (lf 139653010145376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272217) (lf 7010591491709087449108) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 8560136028093227171896) (lf 2089087) (lf 2089087))) (node (node (lf 12282306727) (lf 8264852997332330070040) (lf 12282306727) (lf 12282306727)) (node (lf 140750441906360) (lf 950360688390766642) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925351) (lf 107764488110136) (lf 1925351) (lf 1925351)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 12819193999) (lf 109962437656616) (lf 12819193999) (lf 12819193999)) (node (lf 1062970472298815690) (lf 91262015537164) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057627309) (lf 140750105313316) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706443) (lf 900827140340645946) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 78068547092494) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 855785088431358000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595987) (lf 837761899331797032) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244535) (lf 116011093688332) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 9003074038853966594068) (lf 1810587) (lf 1810587)) (node (lf 9445881521099197104318) (lf 1153029269363392572) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727649128487) (lf 109961363914776) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 140752455237700) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 130854635290686) (lf 7852630117) (lf 7852630117)) (lf 3506487))) (node (node (node (lf 84122371432581) (lf 123158389719136) (lf 84122371432581) (lf 84122371432581)) (node (lf 1369129474381414440) (lf 105564659515436) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 131405532717199) (lf 140748628738060) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 1099008059235991588) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 954873085252239432) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 9372026958916594040896) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 104463537258516) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 140750239547440) (lf 17114783927) (lf 17114783927))) (node (node (lf 120958896783508) (lf 12483428410) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114341567) (lf 14966833214) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 11140464678) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 9003056057440805912656) (lf 3285391) (lf 3285391))) (node (node (lf 128104447402121) (lf 94568603549726) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 747672307484622856) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 17181818990) (lf 7986864231) (lf 7986864231)) (lf 3375433)))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 33538393350187) (lf 112160789856286) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 8560136001704948105224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 101158828245028) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403045515) (lf 1008913529518686238) (lf 10403045515) (lf 10403045515)) (node (lf 3422855189) (lf 123157516910646) (lf 3422855189) (lf 3422855189)) (node (lf 114912858317001) (lf 140749434142732) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 8560226090190170095654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 131955086458956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 828743699055116308) (lf 6510288981) (lf 6510288981)) (node (lf 1153056760913395896) (lf 8560136024794692288562) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 417827) (lf 14228258900) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 134154579509284) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 2097200) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 7084387486198430908456) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 140747420631052) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 140749434142756) (lf 16040943787) (lf 16040943787))) (node (node (lf 1216014782356905994) (lf 1080971124496269356) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 1499191) (lf 8855364999165921312826) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1062963868517138444) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 1153024870108856362) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101715094462601) (lf 1080947483117223960) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224218816401005428890) (lf 122604673695752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 9002839851673342902292) (lf 761931) (lf 761931)) (node (lf 14093884494345342271550) (lf 1153025970560024632) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12282290311) (lf 7379454317788934766616) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 1098994319501459506) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 134152767569976) (lf 1990891) (lf 1990891)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 16040583335) (lf 7822347321140702724136) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806791) (lf 101158828146700) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855504637150434525356) (lf 1098982770468175908) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892837519) (lf 13087752250) (lf 13892837519) (lf 13892837519)) (node (lf 135802505322675) (lf 8265060184905422045248) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 846754799298150414) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1062950674377408560) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269907) (lf 1008898685172187176) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 950363984912433172) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 393252) (lf 1728715) (lf 1728715)) (node (lf 17249067233) (lf 1153051259596275772) (lf 17249067233) (lf 17249067233))) (node (node (lf 26940786647049) (lf 9371900836136794882072) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 140753462091886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 127557308317776) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 878294296514854936) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959873587) (lf 116559775957036) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297806) (lf 846770192460890124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 140753863868452) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677893637) (lf 13423370312) (lf 1677893637) (lf 1677893637)) (node (lf 4362543145) (lf 8855355999663247949896) (lf 4362543145) (lf 4362543145)) (node (lf 1777875) (lf 765693303332306964) (lf 1777875) (lf 1777875)) (node (lf 16577896633) (lf 1044949469739221040) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302559) (lf 1008911879311720512) (lf 1302559) (lf 1302559)) (node (lf 140200551866551) (lf 5570428964) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 114360350015526) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 1153052360450097232) (lf 3514795) (lf 3514795))) (node (node (lf 127554691580040) (lf 100066161770526) (lf 127554691580040) (lf 127554691580040)) (node (lf 57729796874249) (lf 882780298319003656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 846767993437601828) (lf 15638257863) (lf 15638257863)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p29333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21743ed50dd899e0f1426e47d190c21f4286dc68721b1206e430881b09f9436637886f50b95435e83683a29fcb13447f250d58a96416a3f6c2991ac51fae3f687eaa1a7219c403c851100d3e662c783851f3143462c490c686773ef419d50cf8afe05e21b8c15d06e1164e29284990b2543360678fa6a1970c041cf505989aa15aa19dc37b06760cf41419058a19300f40368fb302f1431e09383871f1943160698024a11312bc240482d8dde1c7a3d0c7e10fd2218441787a1105a42240c15053a0a6044c41881830f571fb43d550c38dde0dec17550c19b6637341568d64a17f15dc25b859ea17b0b1c3eac8570fa942ee41490b990ae1e6a85bc6ed0dd2172a85ac535216715e4851503390c240ca84fc729213e3e6c82d5025a04a060a858c7e10fd2218441787a1105a060c2a18596a09f0d7c8279062a043408442f50af8b1e40761c0901ca15b04541b190aaa0ef41dc3d050ab8a4e16040ad9093030542a6396872b0b95429e26a872b0dad42963d48813074113ae268857b09d5428e26884ea89cf0f3427350a18afe12942168452a13f045c820509d8bc619721cccdb50732364284dc1271f19426626884e6a12f20bc416509581e60a1a849cfa1026542460899040a11f16341c6908d8d061d6204ac3ed0a35024e04980090129422e3978352a05b187c816508989e6165a80fc30f0712407a843c6db0dba421634386890b95420e3418752a1031d841d9507f9b660e5c6c7507d8cee19f42e5507b8a7a053283cc2f9058d41d62c29074a0ef218441250338b0a40ca1b8c58f06e2049c0c850758b2e209443090338f42217c819507380ee3eca815c53d20553f260928fc882cf059c060818e8f330c043cc50378a46133c81b50719f1e41be1cf906d905a204e41787e88f33133c2918113020204cc3cb879910c221743d088130306150c270506b8a721894391503f8b1214d481f5069904a419e430885ea0cb189436450638b0a1b9c1af873aa0c320947c7505f87661c2c1d7505d826e0a9c098505b8b0a1b9c1b4873aa0b308542e5505786fa049c7cc50558c4a1b1a829c5270b2d414639d904f90be2184826c7e1073d412e1c08352a093041c0818024a08f16242bc85a0a08b03ec0ba504387d2109281cc523099e15bc81c50418b0e0d640ad8182a073040481c503f8af21da42d0503d880e204c42e87f8a077133c28f903989c23ebc7c7503789c204cc81ac81310ba1e62819c18309f61cea818c3830ea90db639786eb0b1a1d841b68754a05f046c0a6502d8dd6163430c85cb0e5a19dc3a9502b823e0532814c4d10dba3ee42e55027905e1ea2812c39f20471e84810c8610fc1407e08f86f705d5407608d8f988ccb1624332501b8a5e1c7a0d6c03b03594066296857d09d1405e2bd83cd09d1405630586090a35404e39790118dee1d5202fc1a10c16017a3cec82f0f39403e1228352a01b17a433140a5814a15aa805c1a501e60a34804c5bf0cb9401e29e86eb0e411ede0d287b6813b027410450058dde400e29c86290e4140060878fff8afa05e27fec1a50d9e0a2a3f9c8230fe53fee3da87ac9ff30fb40124ff7813602ca7fac0990155081e0cc821d040d3fce348865a9fe314b428d4fbb8bca18aa41ec4130c55017e02f81c68e4b01047dd471d8e3a1414392416d90aa20f20b5c16d02d600927f7c6ad0cb91e1e42d87868edf1dbc003479f8be61a6c30a445188a2112c2b54781826e1e043cf4fed8aca115a42cc05b0a350f8e1de83e2908f017c28d47b781e63f823bec77d108d1ed642c87b48edb1db43da47738ee61eda41bc5ab0efa20da23cc3bf00b611e430283f49fd7196c7f4c6350c6e15aa41cc1710ad51f163da88590f891db63b688390c291f2604d8221040d1f0642d87c08eef1ddc3e44fe78f7e1e120d9c19b03651efe42c87be8cbf18e432f445b8a0e0bba22ac45b0aa61152422cfb302f51e2e42288230f153f962be84ea9fc71e243f8c8550fe13f86367828c8f6321543d84fdf8c86029c10c4fdd81e61b3c194828c9fb71e1405946658aea14ac2cf46618cc216bc3324fd9833a012c0da4fd790c21e826a1c1a502be058c1464d0f9a86343c15a8e509a870acc15b8d429fab06947d9802501e605d27e9c50109fe3f460b08fcf814e15aa7e6c0a30ad53f2e2c48533097a167a7e4c0c71f853f1e2c484d10a56146a600c1d7039630027e2c5890a6a1d942d04fc382ba063a7e0c58b1f49104e20984090a353efe7dc868e9f7b1ccc39885ca884f059c0124421884e140c2104fbb877a13942f683e29f7318f431d856a9f6f10cc2b5863b09053ed629d814e9f67057c0b080249f6314ec0a84faf904e3eb642e88129f57059c0544fa988561112404c58d0a361d0c2b5477f8efe202227ac4fb09ea1cea7d3c58b07d210b424f847c9f4b0fa4240459d8b1212c42bb859c9f471cbc36a828c9f431e8443087969f3f0c3c29e81509f3b1cec7cdc7a9105e21a219cc6f90b95054e321856a8293054c2838148865f0cbc0528218866f0ce42b483369f3305a40c84f9785ea0d5c13f82c69f2b1454282808908453e4e13f834505753e461ae8f8a9f1f160428f856f0b2d3e360ae81909e4b0d5c13f8f249f17045c0c14f898a4e164a5ffc0f305152f960cc81ac805300a4019802d17c900a6632802917fd) (ReplayFast.packedGroup 6 0x12ec2bc85330b3d46c63469164a35f049c7e151ad808205d28d5c56508b146a63778722a34f14b436e83d32131469605b8196a347056c8b551a1809e02328cfc38d233b1cbc3aa409580ae02528cdc5150e4510be21785caa3330e1c8a451978a8e1ce28cac1832327152c2c251919fae419c86ad0d51f1519e637b83890ea910ce2e584330cf211ea8c7c03d011911de7dc8477087146362188452a3170f9c234481d8c2a207441d5189807e0f728c3c5e90cb94616217856aa30714d43b285a2909704a44254faf8a6a42fa7d0cfaf09b906067d08180a1c315fc8705069a0d2165a40acfad104e165a400c3c509be110c4008814a30306bc0ff517f89be3eb44138594a2fb1dfc429517b8af243828bcc121004945de06680e4a2eb149c14050b1a162108a8b9c5ed07bd45c6216847aa2df14d48b6c5790b3d45ae39483631f3945a609080f88b571de42d551678cce45960db826ca29306dc1775137836e0802897cfd7104a0a02876c42b08cd42c628a8720a11301041ef503b819a43b2816c1b705cd40a6224856a9f6f19a42334f938bce0f6a600c7710f112186377872090bb00f401f84e890b704a442bc0550a3521561eb909890a317a42f5871b0a2a1072425c1230049101e29e840690871b6c81448418b06452241ac58121611e862c087a0906714ec897482f8eba40b2411c56f20751e662c387988f93162c7db473b85ea3e4a2cdc2b5226d06b62c59088833717840d6409d833602721e4c1d5180106760ce87c8830b161c0c241b1833606c2140c5810b35067e0cf8280836b066c0da4209833a08221ddc3bb07910f2e1dd83ca88d3160c23444e1899e138226ec4cf09b916662c085988b0b161439d41898b0e06220c0c5870301061e2c381868e7b161439e47398b0a1ce23a0c5850e8111b62c1846c88cf160c233446b8b0611aa3bdc82f0ef51dc642a8770903b216c40e476f90b61dba3f7c85b0fdd1ebe42d87ae9043216c421480190a220023dec8570f79153642e854c8fff21743ff47cd90ba1f323ecc8610fb11f7e3ef884a903f1f7c420480f8fbe203a3fac7df0fe91e4e41187928f07208c3c145ab906a16aa40ec8330b551536410854c89fb207c27e477b903a13f2003c77b000d1dd63ba80068ee31dc400345938b02164a8b1c1170307161c0c151618a4e16562c08594a2bf006c146515d8d9e03d4167828a89cf14b42bd84e6a2b705748acc11b03211cfe2c2873e9f23161c7c850bf8b1242fa88bc53d222d447e29d911ea23b12a488e502b861e40aa84ac1a5212940662689018a00b0c348024fc98b1e3f227e1c58f1f853f860d28fe09f4706947d143db877a0f6a1f0c3bd07c11b5e26a86d6865f068c19740f989ae03e20e3c1a1038d16862c485a08b3f16242cf44ed89a213b2274c4d109d110e61e0843887bb0ef41ee43df877a0f7a23ec58b08f9168e2c485a287eb0efc1fa42198346086223fc58b08fd11ee2c5847a8903162c24044838b16120a3adc58d0eb51d4e2c687528eaf16343ab428d834a0a32147c1a5051d0a2e0d2828a850f06941434289834a0a225ffc1a517fd3e7e08f8f9e832b163c0ca418f8b1e063a0c8c58f03211d562c687548eb316343ac51338a6644ca876c37d21d9429e37890a69fbf068c7ef459d8a6616728abc025209204640a55155807e114a8a9c5390c4a1c828a8c127070e065e2c78196a11b16341aa908ca18f163c8634f8d8b1e3e328a7c113020204ca8a6c3eb0a35452e2bf8174a29306042a48468a28f0fa42558424a28b00f40489143802a043a7c4c5270b0204dc85d8f88a157044c8555141819a44fe0b483810327163c0c9509b8b1a0e2c84d513d8382183289dc57d021a05d289cc58b07d2146a203c14d0292146403187210c1e101a89bc2af056e3902063c58d0dd6031a0b3c58f02cd44d6207851aa26716242bb84b10b3d44c6375875d20631634063c72f2061030606080c70049165e2c08596a25f12fc042814b0a2e1092896c5870226060a895c48d222544a62068092a24f42e409b51258fc20e823fdc8570ff5448e85d812e902714a409b479b8f36215c3f2839e8f531ea4409839aa24313c4828511f823602140a5511d8d0a3e9242fc8610b0a217c39d50838b1a420a88dc7290b0a0d94373873aa0eb41d488cc4f309e23e7288bc6ef061e1c8a808c58f071640423fbc8030fed3e962c780df1f49137e26784dea22b44141d250e58b0e4392889c3e70809444617d82750745443e375871e8ef3001c4118778a0a7161c829510d8bc6172a885c11302653e2e2c383691f15404e2c69012a213145c0a54817905e205a401c861100504e62fd868e825f04e4279812ea03b162480e51078e36429c81651058266440e85c87e489cf1344273501789a2405a880c8310fd60e9287fc3cf08a9213e428884ea1fb141c87dc5190e3d43e637686190e3543de28d871b0c4a0fd287acddb072a373a879c7d1104943c63f083a2a04b161c81250ef86b2044c811c39f204641027cec5851f3941462c29050a1db163c0938169032d43ae28b851505d543a6216856a85d3103428d42e785ce14641744f9d9f3a060a873c109023e14c40a650578b1e415a809c37f202543960c190230745438e0428fb0a1c33ecc0ba50df80ee01b401247d382b60b1c18f87d30fb7)) (q (ReplayFast.packedGroup 6 0x14409d890ca5f310542f3803f07c142c629c90b0a5ef145c207814aa5eb178c2f4871aa5e714942468594813f03c404f8024a5e3149414052ef892219a4977873909e213dc2ca91cd08cd4bbe4338869100e425c23384ef0b294bb63348fb70dce46fa972c53100ee042c0a5506f82123bb62be81749d7b41bc2cb4e218a4a126442f4e11991a38841208eec9bd7188c3904c85807e179c20a83de98ff37c46cd869f1bd530de08484e8980b213c4154bf7980a07840eb81ed17ed301663f81e703a2301248cc919186e3bba63fd2e517f130de718823d1931246648c8e57046632c248cc231046e31ba486c03d0121241628a850509561072115c22b120a31fc1148c60920b08bc708422b995a394c1138ebc844b0894115823d1c2d0896642822518d123ee0e881d71c4100de01b803b006630da47cc8f9120a23ec24b88f2920b1264249890491f3246447c848f121941de28f90769c23090470852eb98da39dc11d8e2ea5d30a846ac4e799c6231bc11d8e78a5cf0a4c6ba52e583b637ea971cdb50526359a753cea725c638f41578d02a5c70ab41558d309d4f3c6c69482b71c6532267538c5d043a3222753c2270442387263dcc7b1d4e08cc7064939927e125c49c52e18a7e165296fc7570eb21bd485440db8ae2165206ac0db01aa009296ec25303fd4b6e2be9098a5b31a0425786c6a47f48fc2cb527d8afa49f296bc16302f1151e2a38466a5ab0a2436a86d30ea9431694d92bf1f1a05740c9810d024a4312969c5550aae0cf2968c1bb0c194b3e1f484750849405e2969016a59b18dc21c417d8afa04340be52cb80de4b2606480e4a58f05740bc40c1a5360302962c5e303fd3ffe7d98ffe81830304213d29b032a064c0928426a58743643ac52c18186032401252bf8afa4af60ae8174a57705840af92b980f201bc012417382e6155c0be52b7896a03b295ad0a921b71d5486d8756a56713246f352b18a4e165a957c15d22954ab606780eaa557185c954c81f0f654a9e248885ea54b1ca442f52a38a0e145c211522da45a458a950c5d517ca3fec0da527ba54249ec14f829b1ac94a866788da30562358240ac56f10294a7e3fa83baa53b12fc076516982ca45a294dc1211f1905de0ae8176a533082c1254d23846609046915297939a09fc4e847838f0620fa94ac47509914a06215846aa38f4a048e3529384160cda948c5650ead45e609291789f6f125421583e71f6d4a3e0668192a51b0dac1d951b386ea03340ca43798aae15541bc91b306f21d52945c6830d81496e1a5925aa513037c0c9528780c6107a942c15f087215aa941c15f050d4a0681387d6a2d71b9c8b5527f82be05da93ec163069a05da93dccf5053233ba849c1172126458a40bc72d0eb50aee2708817057549e67c08f2f054239c2755c7b10f11382e705927b24f23aac11e8c78a4f70874119823118fd49e611282271919382e93c8e2118b608ac7055279a4f2316411b8e10a4f3088410f8c60a4ef03bc09551438012450a93ac00b0036043a928d251026542ae1b390aaa4e7044c849912ca4e301041f1526f89521b1a936c5410b2d105e23287408817105c205851a8bfb17fc2fe851aa4d715bc2705269892a40f292ec22504623ac26e6d25d1b99497e373885f90be165292ed25d053a497a930c115026537366e692611b5d499e079810ea4cb0f1426f52638d9e2ffa930c2991ae5497e1598d60a4bb368c1508d64a4b70dac92cc20b0679495e1058246902f205c3e7479d8f3a04ca92ac3fd1bb91f063e087c6a4a70d7408b9019906a0e7a1eac3d5021a406242fc85f104941de83b922ea4a342e44148f8ea49f4734236524d8a72189420e5167816e459a925c00b011920b6184882c90031484400524981420092923c6830ead4176098905d026e0a5418f52458202490e17c8132a4833e3c91fd191104948f6251847ea4772ffc0bd5239878215aa91bc6830eb148d61a69230a4671d9c835523186d60ec2917c56f0b2948b683b8f8ea45717ec85452298a32065a913c213037e0092912c7550eb24854391872d0e5617ec2f285caa44742a43a952219f1e0d8c90fc15b104a3f5c8b150378226040417c8133206e1e5c2a18fd71f1548763eb87d5204e435643290d4a0eb056c1b3872920e9486e0db81fca43317a490bc6330b9548563b0910ea42715fc0bd52118c521c8a907c215067946f60ad91bca41b077c77147f58fea1eca905c6270e3948262f583dea40f1c2c0a4520587ea146a8d1c1172345480e2f683daa40310c422c51ffa12e165a8fecb7d0a3547ee397875aa3f3047c0a851f787d211ea8fac07323e704740a551f1862a28d28f7c085029147b637486d6a3d714640a651e987ce43b28f3c53d0c4e0c54391517f8ade147c24983c522fd032e0658024a3cb189c18a871c902b205427051e387c217ac22b51e181a6036401251df8eba1bac39151dd8d0a06b28edc31523b3020c0a451d78236059c7e49048a3ab1bac3a9428385061b5a8e9c6230b9547462168482a39f14640a851cd900e20aa8e5c11b02a1472624490eca38f0d8c0ad9162a2af04748ab51c587d213228e1c05303f9470628a8482a37f201c433873ea07b0f142b9903d09bd46f61b3912ca377045417c8134a37315e47e251b78d0a11ea8dac57902f146ce28c81908977) (ReplayFast.packedGroup 6 0x16129e3c57125614f161b392a4a78742ec95853c18a0a141c9a74a8f84ea2582505c163069e05e2500c35d06b22a3a4fcc9f91402282a821c533094e410a9dfc27504e628d2849c34521dd416e1b090250a9641427bdc1150266424c3cb854b20ce416a7b7c15b06b243926a8cf7b1aa2136c7b753bd851a0bc29ddc105021a00929dcc1a322f54ede1c1872f24b14ed60db884b041a099292cc163069e49629d9c16102f14ec61df84d30a354a1600d84d725094ebe32386a6a75b30dc29891732725455e283915680c303240df8060a3d714148f553ab8aaa15a40ba4c3b82c210d40544c33987630c411a8c32a75306940d082eca74f142c26a828d05d94e9607586b504d54426281910880c30fb40304a0186b228029d1c425083e179c1f153a182be069414785c51f654e7e24b848b13314e7643187db063d153626785730a994b9661b939325ca45ca9cdc11f01060c2c0a8489587121bdc08f830b2291224e449889500494e6645188a500494e5e08e807502954e5603b806d22f54e4e0848fe4a6e314cc253859ea6a319a424586a6a69312b42cf85030a0e11f42b3818ea4cb15cc93245bd8b7a06840d185c30d1e099a500c35706b62802934c52124d111de2a98476a07b148481e48518bc62142990c1a126914c5e1af932095ff2bec57f4afd89222bf2989c2af262d4bde28192f6a60f1634983431d8bda0c728c6c0512625066e2bf918c833306640cd4fdd834a3f727e5c5791f9541f629593508a8f19a42a3873c8fbb0c7c3ee87db204e218c9b847578dea1bc4854907d0ead3fc62688ff0a72312341f3846688ef028c23b4b1588562c52983c4d3077e14f4375851a87330e641c983951b194a3e0ae928ea3b3057498350fb81a2130a489c5270a46244a5fbc3bd186e17142dd85b30dbe14f49c78bf723de476487d814d0c561464390538f869a0dac1d7538b918e24243238928a1f714f43b390faa70b09fc7534bf7877a30dc9c5821b207e4dd45fb5377810618aa5fbd21501f6245c490893126ee2fdc48453758b8216cc9ba938d0cb92fde2b7917f11fe4d9c5fb84ab12524e14488538d877a0f042bf84b908a54e2e9c58351118d4e2e2e28023051a37329c4c52f25b54dd62bf9374a70f15fc22c538588564bba61bc57d186d4e0e295857521314e061e083bf095a034423e50fba1f641ea9bfc5770b414df61bb83b4a6f712dc22953798e6a15aa90ac3130a7a48529bbc72911bd4dd61de83c108b1304e25a845298173a9c69f82931a292fde25f936687932fdc60983c91c0a077c605537389a60efc38886ff0a354dc60ad936f86ce4db62c2936b89f6060a9adc22b047e0892481c6f726b523d64818489092623d2481c903091a23ca61bc531186d4da60ae856aa6cf0ef41df80850a76107a651cc8b1946088c63e5365897e022a609cbf7182638a40e78e88a49b0ef41df924ca6c714bc9b0c57d09d14d7e29784e8a6bb14f426983bf0dde4d6e08f851aa6b30c4c83d5077a0ee060a9abccf1054233ba9aac75d23a94d4e980865b0c6a1d4a9a8c57509d14d3e0db837b05dd0c7627283e086370c742a5831aa3a718748e9463b8bf618ec2e5531b8af24c6a829c5410a96414a33dc67f0cf6172a9a6c1b705d92ec60d281a3067d2d165a28bb0a6974aa430a5343906a0e8a99fc1a30432170401252ab8ae241d2880d1011f1d2f365d3822716b92ea65d4823b17992e3e288858d0b1214043b586b70e412d661fb92aa96a72e3c5a98b5904622d3a5c7d33f170608dc5c7533f846608f45d6530f82b644b20fbc1f726852e66110930e968b4cfc5a281df17314cfe0f0933e97170994303868e9683181c0e34b3f9d563fd259ecb41167a2e0c0f18b3e967b07a40ee8b3c96832ea45c581df16814d262dd81c300492ec65c18b3f03ce2ec29a3c601038d4ce6029804f04d128462c6858f26724d1c99082c1858228429a3d3390b1a163c4fd8a95268b0d9c54353438c024d0602981c6a67f07b459e464b8c5e192a99ec03d011d468e37391a2a6770fdc26153398b1e4ce44fcc36106be0d6c4fc53398b1a163c99c8a8f06b2280299cc58d0b1e0d5c1ae8a0aa66f3aac05553358b1a16243b55333841a02a2998c56f20e94cbe1b38a5293eb0d6c4fa532186d20d945014047808e4c82160c363155d06ce16081b2a65b18c4104532b8d3617cc30b532986660e3a993c04b26414c96029802494930d8452453238bf6162c2c686330d561a3a990c5f903694c7e32885caa63b012c2fa81b4a45f147c9174bcb809e0382162c2c517962ea40f08b8aa63714dc2d053198a7a1c8a98bc2a705563952162c2c5176207945c142c583ba07ac5cc41ef83de07940f18c2283df396c0f78bfc85870b1427d82c2a62b14e429e8090a62704ec93b5311806a0eec7f180aca55717cc955530f81361f02955c5d525564c360198be4a6170f7c01f82028f8318c413d87c104114c262d285a90c9534a69848d29056238ca984c29b05323412983c375251d4c0e29b90be962b0f9c2468468960b4c0c69c8e45053e3c5a57fcb0515fe123458a530585560a5470e5303a60634bc1558e38a6070a4c14a8d0c95f7125c57d4afd8916123c57e4afb8922126457d4b058912124c58253018c66196a97fccfd1aea0aac6e052fd9aaa39c41558f46a5f7))) (q (q (ReplayFast.packedGroup 6 0x1f843f4883520ce425ca79d26d09e953c617a904ea9df0c343904c6184763182a76c8250b3142ee85d8130a9d70c8c17754e98bd21b7aa73c98d0932269aa72cf9d1351538e26b84d50515538634694baa1ff12d487f510f8eba1bac887871b29bf189c18b54dd8db2208aa6dc627243544de3139136a95f149c17e9252a7df1e5c85c8fd71052536a923c42d27dd2ba69238ae915b1491e24c94ae8ec71d8c9235027a12e409ca6dd2b10a8644b27cec52702260da4373923f20a6150c7ce54d98dce3e72275c52f09d5535e3128420a9ab4b0407454d38e0e080a918c767061248c2a68c113030d533e248906da0da0a02a66c50705e1532e25c9460a99310c4054523989a648e24c0c98112f5531e22c8455085a132aa62c48d12f9507e35d941ea987047c185934ca9830d1c556498189322602a5fc30b269d52f62f68458a977034425294b9885a11faa26c163289913762b784dca8d710b4a358482a7c703ec1a1817aa47b070413350e9885a48f241dc58b21d11fbe06b93e28c2f185c1dd87ef107547de32c824e893f10b424f91f6a96f0e0c86d52e18f4e3f5c403882525c211a282cc5cb1f7a4162a5ac565090552ce401882522c152c60808ac4a3bb0fa48ee4ae989322ba2a57c49115a546fe33491bf21d952b60848148a7ab125c9ea51cf8a0a473a548caa906c62a4295bc087256d52ae0db81faa953126424b8ad095d3123457451f58bd60f8a5d8c163176113a66ba81cb1b050f6629891f509d20f6401254a780c6080218ec041063952967eb9041022251c2a51c2411b3152863f4909725e11f1624c828084f749cc8858543278506c613d87c50361527e3ef87ba94930d64524549d89d245cc851549b87ce4bc4412880323914fae1bd93eaa93347fc3f453a397ea35d40e78d82818b4e8c0628fa6a92f41b47c7548f81e203cca474a01834a0684178493b86c22802354cc050d5104a6094893a9b870e646e1406180e204a40305495834a068c19b51dd81a24772a49c2cd04d9524632b824ea91f1bdc1bf91fb05e209541a0548d87ce121c201548b80b2071a55fc5eb0bd2426255bc4bf08492ac65588499091a2afa558cab109222ada9fac16327e9522604180eca90f18e419753f5869a433a8aac57f0ace45547d9538d81da03ac9c693f4a90b159c0bc5483a5820392a40c645194608bc11d8ea8a8ff03ac07680c3009e0092a3ec27d035e0bb2a3dc4b901d950ce55c94331575478e8f18452a8f3191c6cc5477a77e29bc1378a82a81b12e407553918e5e5032214c429272151d61ec885d008542968528182a3d3121c8f45473a10a50c2a38c1b70dee0e24177546fa286463aa36c345159147ce8378531021230dc0b0815f07b2009486f91f2a8d714242b5441f879a14b47fc8071083d51a604292b6894312842cf546782c615aaa32c151029a0bbc0df933ca8c707e46ef542987aa50a49dd546186a6517e32b8456a81b1a0ca18493b8dee503249bc937091e24eaa00c4b728015176238851aa8b71a34a1854599b3e2fd40ef8d74a8af082c124477f8efe1fa2a2ac2750749514e35691faa8a330dc9d68109007e05229a2c36926890cf619e856aa2cb0dec8b2544f90ba053aa26c34f02f5512e37b837f23f551162f583daa72f14ec08483d5272e30dc1de9444a89309bc1ce53a387d212ac9d1544786f64962a22cfb320dd510e7948d4b053e3982a20c7730f1150fe13993aea87b06dc0ff4fcf8686045c82d433d8e5e3f3c19e86438c8610e27c8cfd71f2150ee25391f6a87315e45054ff9877e3fe2a1bc27306920e92a1ac35505cd50ce1e28ac4a8631bdc1c4875aa85f1bdc1c492368ccb12b4332542d8dee0e243ac542b843a395a2a6c42b0a991f3e1f9860c8f3b1e743e7542990960fb2a13cf3905623932694cd291c823c4c14f8d34a84b40540e354058b5a50129bcc5c50b820f049bc4435878210d4824485b82c2158c08f93a92762216c8245423823e0bba8a4d149020606dc17782e70de60a328a4c11f23d6452294ec085253950861ee804102e5507e357875287e30fc4012541da43a0da4163541b9dc20acc70f54198b5e16c439a50b381e60a3283ec52b216645cc83e4ff1882221741ef43ed87da3fc2a0bcfdf0ad5505631c8218a827068c123541185323932a07c3510cc150360df82f0a817058c397833ca81317ac31b865aa80f18e432d54058b6e196aa01c6cd0e6950062568438a7ff013c04553fda602099a16fc2e705de048c14642dd85be0b7428d53fb8dee1d629fcc5010ad54fde2d885bf0cb54fd602780c327754df63b1937c81b7122406d4f7b86d23dea9f9c0d11f81032e06280caa44f034407548b7834622dc91353f18d7603aa946c34d251943563d290d49d7f3afc75882311c354fbe1f88482a7db15f42b553eb841609aa9f4c58b07d23fc29f3c20b04cd4f96050826ca7c7037401251c3a386080a9f0c35102e54f7e1f5860c8eaf1d5c91b53dd8c9e172a9edc50508b5470e8e1808ca7b30ddc91b53d78db23e8288fd1d7223d4f562448ae8a38b108c8e28420a4e317ac93853d380a6023a7d0c493078a3e842ca53d188fe120c1f484cca79f17a440bd301102e196a9e6c56b1f724f327e7c58d0e5e3f3c19e53cd8d1a10e24c5c49313154e4e2989392a7970dbc1d753c9a0a6) (ReplayFast.packedGroup 6 0x178c32d46bfaaee1afaadbc38d01be1d6c2b285690906145c0cb54098dde0c3c29e94089f6302247d84595a3c2095c94d4407878a14842b9859522fe20a407d87fb080d448e8918596ab6b3f7c31c80a504313cc61498f30ab670d1450455b189aa0a32ad7c4430d261002a32c11f28c956b6029933cab5710c482455a98236063aad3c2690e9a09926cecd9d1b160a846af4fe39fc602ca481c58d1205225e0ae8899112e3ecaad2c11d10ad568e1c68f8cab43071c09f9014ab3f357c6c282271889567628d959b881a01541fa53cd8b1a1d149e655999f7211bc21c479986c21e62a13c0fb1a6b14a4930459b9a6a166ca135597856638caacac29d1e3539067208297055a38d2720ce4105423c4a8e1c03d2385564e0368085027e4812ac8c53d062a4842359c6b32aed43b62ed824126191ce6401906721da13dc39c558f86121bbc1754577823e0baa250c5770941563624b8598ab170a9473055898dbe1c82ac3c375076556161ba83ae8fbb1ca40ad83670fb948963b09224a73b1ca41b2827f273a446a8ffc4f123fd560e1ad839eab030c041d2557f836e09a2abec6eb2af71d7c8185579a30a172aabbc82f0e564d52abac2ff28a955ce29f86a6aae31d7c98d556f868a408aab6c38d22b555ae29b916caad3098c36354f58fc253d43d09067232713c48c9556786fa456aab2c1271f1955461c39550aac70dd48ad5229823a01d47d8504f85fa413a810d0212235446688c936f104941b6180852720da0e7a8b1d2290eb544961b0936b22491ea617a87a922c5558632985caa0ff2174a4e507d8aea217483e4dc38bc61c721cccdc3073241faaa4c36b04311d6637587589e43179c1f04e558a0e0b5c62c4e3d853e0a8c6b94b7796ee2dd428d4d31aa9235d22dbc5b70c55316602f81c700ba146a121c0130016023a116cc59045a090c15982991a61316662c8e3d1caa0a8c71a4e3d85360ad471e4c599a06341c14e8d14848708b469582a11a8908b615b82b1053e3c82115c0130016022a112c22b044a090c1168c588c971a54325555f836a0014104555d8ad2065a930c2fd24c1027e07680eb02f205cc03d8071013d107e25a83d5202e0f340cd8105083e4eeaaadc351258d4a261ba9288aab30da4976545f9f5a517aaabc0e32aab05940c7555399e642546d05551824e037c0ca5349895a4d22972c531272e47cc972554f870e456a93ec10924f95076373941caa9b0b2c143554baa960aac14f8f1caa9735041498d32aa9333f414f8db0a38b550c8e284ccaa8f551caa48d17053638faaa4c2b1053234caaa3ce571a8e0a7c791554587d6108aaa1c5390a6a1332aa0c69b0d3e3e1a8dfc48b237d54fe143909501ea052a429c36b10a554ee334846a9437124424b8a1a991b54ec646553d8d9e0a22a2fd04524c946ce08d91b2a823056c08b8363031113e62bf842d0946517a11fc257048d08e611f8238867b1cbc2c6833c880b13cc27c8404a7cb4f9410c41b383a606ca79cc64104313c6e79c8e3d1e420a9478d4f39a82239541498f38a8230a44a0852398b1e057491c534fa9c62f0a729c10702e53846377830d269d11ae401906708d5341618390e68b4714d42d14c658a7a1c7a01cd35f0dbd00de0f0930c806300dc0188c3100723192018c031006a342a656ce1f1c8e075c6fe4c8d9abe358c0f58d6c98c334141518e4c832705740c9423f847e318411882331959318611f8c93047a384211fc23f048208d464642399ca608e462d82431c2108e611c8c609ca738ac63482371ca554eea9d81e103ba36eaa9dcd9703ca3632a9ccd7319de136c6b45537a02a4812164c6e70591214e1a583ae909b1b34a0c86de8a7f21344298803212e1664140853f09de119a6accd591e9e0aac73f553589a2135436f51978dee1d6a235c46d08d613dc8cb5349819e4d242a9855708fa54ce28b818ea9771a14a5d55318e5e1d4aa97c00d00120a2c2dc81c69a7f058c800405b80ae016c28d81450a5e450a69acd351a7e0acc682552d86264c628c1c4c12305168629a875f0b4154ae1b08184a48f03749235527823e1bbca93552985ea0e6aa93c30f2751549685494728c37188430d90a8a233056c3949119050106168338fd70309502688b871f0bca54829d0c05724ed215636e852f10a944be897930ea1270c0484949f982c64e8249dc93b13f111de2b3847690a314e4428476386ee1d8a935c51f24d5137628f84dc85071bcc141444b88965022932c52124c943de87c90f69fb700d47ed4fff82fa3ffa81bc523206d116e22d8722a7b31bac3b093d8a38347043ac552387de120a943c3cd07aa405c296819b01f604147fc928702611d0627b8740aa431b3c36f519b8a06466a9b7c15b20ce3f5c394936eaa3f0d84334936aa9b3045ca6c551d85fe28d2a8dc68d29f5205628f82a705522052a76d19129d9546630f8720a0674be401f83e10bda1c8227ac361206506160c281870a9613d2a8bd19112d9545613782ff0749544e39095118d7a1adc22a550f86f64d3c17781bf011d0fc61df83f0aa1b058c1a79212aa170bd482d55098c36541e1f5841caa0b0c0417c8a92a5c3209497088031081540e292950185ea494aa7fc52f0a3553f633394fb870647eaa7cc68326a953de3138722a6d73f5c833873d0e7e152c9b554f586c2)) (q (ReplayFast.packedGroup 6 0x178c80544dd83062a040628a790a4a30044fb890314ee231c4618313206229fc2b7908d14f64fd453a836309ba485454286e70e5238849e28a83090a56ac07644dd920629dc0c18a81018a29e418988c3118e40c453f908d14f615bc36c90e91022209426e92f30786428453e50e9920629dc0c18a81018a29e418988c3118e40c453f908d14f64fd453a906722364894542508d8ade149424993d7080d40c68f99450818b240c53b831303062a044818a770a7602148748a73206203ec461939714fe15bc28f908d180227dc46391cf22ae031453e92331506124491788271f5a49ac36c9215247e2a12874c30723f140c60428903206229da846c085120629dc083903186260522600c903236629da481d031211a3004542890303062a0446388c32062058c8378a7f0ade147c91f8a73023e0c3c8158f9f21c603ecad58a7922fe29ea600cc0112052dbeaf2906092072a0c0c18a812062058c8378a7f0ade147c1c8914113ee3e3c41887eb12062a143b58361247e376c1bd8a72920714f40c18a810e5e0e0c375875b0d121a3453e849121d229cc18796171f3e2dbc6dc959b120543a61ae82f5222247c46da508da28227da818c39103062a041a988c3118e40c4af389f6a06329d446388c306b240c4539811f25ca0d1453f90711f525472818ca7502b60d641c888c7118648b453f95bf06a605f27d4c53d27350b2608b921d05913006375875d180240c453a4c0187220c641a283531b9d23060c18a8106022304375875d211a00ac84789f6918b1d74a1748c1950a060c54083010ee229cc7ce89f706be1b9c3eb88c114fa447434280df14f243a42498a7a918312244b28a7b10170334a0647d7822a149c140906d104a20a43e890b9058e0a6c9304771950a1dc486389f68ee3060c54083610055168629a876529ed060e4b296110a6a460c85f8a8314f640fc2bc916d14ee16842568a8514fa1dc43348fb707ce4bb48df880b100e29cc27d87ab10ce1cf42a5872914ea415c0c189f68ee31dc41ad8a748ee30d548ce8a850ede1da453b836106be27dc82b8a728edf14d4823444586120ed207ec34d06124f2a055c1130a4e231c46186eb29f61a0c3468a8314fa12441408829217204cc080961b210e29fa032c6eb2af62a044b2914113ee00ae293827b020229fc2be811327de04dc03180fd01f6586c9af83c30fae00ac51a94d325fd00ae293811327de04dc13d802b01f62314460806900ca29e480b8a7b0ae24f1c41288271fae1ffc0c181870a9205643b787710f1e1e240558445091202f23ebc52704f6040453f852f02264fbc09b806301fa00ac07d90270fae20d446288c10e1e460451a806900ca259453c9017228e29ec53e8571278e122441288271fae1ffc0c18fa902b23004055518186220c3453b8a73073e0a6c8c082c2ac3703ec0808a7f2c3314bc7f25617ac2e047c18089c4ac2f3844a8e52e3a5c63692b0ac11b1f85584e08d80cd031d584653c8fcb12c9466609386ef2331453e180914eaa6f06840fe4847908e54da0a9c1530681583e3778c65023e0bac90cc7b720553ed63db82ec9f2b1bb430c8722980f1bb43748c06981f14647ca80890e4a3ed2603c6c924321b1a5fdcc0f180e072c5fd4f978fa23e5a3f6cda10fda36cab06c28d05d5582e2f2922aac130064011812b27613a4e29787229d073a4c0f08e82ac0f12d422b522b8dd61d649158754ac0b1bacabb9318a44b1bac912481380d2204ab01c56302f158061c48377062d57fe01e810eabfb024c1e455fb80820f72afcc1410e4a108a8e3c375218940d608b91c7058d04d681a81348c7b148c31e47d384fe1f4aafbc0fb24c157d608095d2a96752cc8f455f38bc61aac32e55f186460a22309c5d307f21a6430983baabdf1a542fc8461017a19c43ef87948fe70abc6b946138fe620fc30955ed80a204fc0454ffb8bea012c0da44db89b63772023cffb008d57ae2df85e906a61b7c2be81631fd1357628a871a98873574621821d1881357611982211ab9361e2df86629b0b57ac6c3823b045e36126c3cd8704423662af5cc450447313c1118c42abd3020caed55e7a3ae05caa5fc11f297d18f61ac815b0c7957961b0936aa42314e4377830d24211fd63fa81989aef35dc6af81cf17d543c61b0936b21e1578e2788136abc3463c0ba55d3aba64992aefd1790a353c862bf80251e424802ad5c06d00ee15fc25c90e12b56478a7ddc6ef0a7a445c7dd871eabb714f4aed55dd8e521cf2aedc31502a1576637392a4a20f1bac88355d78a7a1bac3ae95770e355286a5083a2abab05742c784d324720c9c9bc55d39022200c8f4519d8ebe1bac8ce52918e361c7c8e98316a3834a448e055bd8c5256f2ae8c6eb2005573e2fe862aaaaf046c0b3955721bd48961bb83130a7a4892ac1c0cd1f85525ea4b83452b0518f6180810124e510e631e8438ab9b020c8ed81070206520aae5c5790b4157261aa928eab8f0e7c82887e509f613c485c9045a08a04caae2c5390e45570e2d685fb0dbe1c6a89cc5392271556e2bf955aab83046483d5157a2ae0542adfd1f3272e4eb2adec539084956ee2bf8a0aaabf4b4c96b440f8a36103c0a84fd9834a0684173476d8bf218c4aaf409d8f6a1efc7ec85a9013906d63b681b49eeb309c7c283fd1ee900a60178028ab73) (ReplayFast.packedGroup 6 0xa84630486b90d61bac3b0858d077a004401185bb0b6600649ec837723b24d4c1d983b506a20c24188938b025658240e3931526e614bc29c8719021e23e426183c91aa222c2435c76106ee4dd41a883b288d311a4477479d877a0f042bf8c128ce70a3c3a0846906321ca433988e9110a21d4293879d1132431c46586e706ca226447487371222004400c889710e623942b892a711d613dc47a886a90e7163c269889e90e3209406d479d851e11a433988850e821e7447446738022008c00f80190ce621f443891d9273121c6439837110e121f63b8887c90d715c442f467390fa056c089867322d61d043ce88ce8ce70c241b3887d0e820c642e0801f0f3a4f2c1b78351043219cc45e479d86ce056c293912d1fae1eac412886b122231f43ce828090fb0a3c44743b186ee0ec2112d35b044919ce3398e231c260884631428f90fa0c4c18c80230b8a222415f828f0a7a0ef42e085b3186e244c36f92150e6a558c4538e2111424e12710c3190046171415f828f0a221c7c1d4827f1775244e43e888912260c4c18c80230b8a0afc147827f1baf3c6c6eb95971c81375e78d82a91c81244e1de8c370b8a16cc36f48ff8e0e551a453c36306ca229a450c3c109a620e60b7883890fb21f42348874911321f4234887510fa0c64444887306261714011811f0dde5832444c36f10e521f62348a7b11dd21de1558da08f4f0dd48ac474188d240fc477446d8f5621ac3d388070cd20d9c3a0846c88d311a44478877111216249ae88d290ef222443b887d08d22284ab891a31261228615f85350b12582437591a31121222647f892090ef23fc23488771111227e2bf937890ef227c08d8fc3019a21da44fc319113d222618c8889113f14d42c784d30af20574823875f26f1224e17d8275073921f648888ff113e11a443e89131142006400f8011004616249ae889306ae0e4418c85c10b7655c4453868f071e19a46eb49138eca4c6a47fc8ff1226229248bc35b18f9244e4898e2112624c1c08890411fae20947c783bd186e245a710c35912224464248879d8f3a24a2489c469111d23fe23488ff1226223a47fc58f08d20c642e085c51262223c39a935d11a6446c434909711fe15b491c48ff92224bcc47f8599090a12443ce9367134d244e08d93068f3b24442468485249a23fa27bc4bf249911a6488879d063217042e290931c421ca41ad88a50e6a057491c856d0af215f42bf89131242245c4848f8f091210ac412925f10be200c46984f7070e11a409391a49d1f0c3489b4a7587ce123453a81370806174c182881c9c9b49546f74e218f3a24c2640c30d233131f639486690e79302e0ad922c8f3b1e7484988a48f3b1e7484d88d298031bac3ae908e8f3b0d5c17e95cb0f3a24841a290708f3b1e7448b4a7d860a51523cec79d0632008c2e286eb0a5e29f4147858d077a0e441e084d302ba4e242be856b0e161d1ca8288d317ef09fc1ab8f148f3b1634375852f2762044453e8bf701f614bc1de8391208e4e2436c95051242234c39d85270f392fde1de9360950b0c04a4b4a8382c60e3a540cea718160a5414f8e4c94ff147c080811505f2494253ec58f024e4ec253dc31317ed29e62a785510bf929d6292912a8ceb01ec07646738ce608cc1138eac8ce7323c10e8c80866f0d3419b45a98ce616a433a4a738b66170432d4a358caa4f724fbc62f2bdd0ce6367953d1fc20b7c0118338938b045492141358a4204d493249659916317c10e8c7c8fef0f9c1e2842b291a1fdc23449038a3e5762460c1dd1d1d1f5e17e87d68267149c1cf87e10fca1fa483390b9212e53cc09947a38c4e1b223b8d11b10ca1f541b286e71059031633490f08157073476e40658dde189c18687228057240c0328a77018a27143d18a35060a00ac53988c10ee251dc4b289f702263dbc0558a7492cb1e8c0328a77018a27140158a73146a0c1484d87708f471e8c53a806514ee00ac53980c5138a0c348cc909313ed1e8e0328a77018a27140158a7306021dc41869199015627da1b9c163219d01960328a75005603f45394183896a03aa032c065150a00ac539837306121d841da4065805629cc1b889f702b603144e281130a4e4dbc8de872906ce1e5c41287a305021f6c242905d00c603b44b2402b94f2060c540806513ee03144e282f9005529e603289f7018a27140c18a811f3a2a141b1835d14ea0db453b406580ca240e0c18a8080cb019453b91d912c9019606289c505f2019454286e706be1f5c48188c11505240e24b84910932259453d8a7d219a29e2032c06506aa4a3c4b24065818a27144608a83072205740328a7506a60d148368497219e29ea032c0c5138a0be403248c3871a4a3a416c11504fe41e226ec6eb23f503160628964880f15f40bd43078afa042495e40c5920629dc26e8a73105a031436c84dd14e6047c4818a77060e060c54088c3104e3eb4203926a9187060c7c78a80818b240c53b84dd14e6047c18380c5080f03ec83d40c5918629fc4818a77080e031453c8183150245fc9fa8a7a9187240c53b927d080f240c53b84dd14e6101c416cd0514fd101e4818a7709ba29cc18381831502031453c882d14f6124c203482d89b2240c53b84dd14e6031446388c30afe047c183853d1f3e40ac377882d00da01dcad5810321921c841d48f212b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x221616595f08053018c0144129871204a2441d38100cd11de2af847691030914a434643814e190a42ac57b10a921fe03390f687b315ec1ec487781de523a42dc55d10b521d62c5946a84f7149c13d486f926e24fa436c1172839210628693a6900315cc40047c58a4a1f1240ec52722151ffe1b093448ff300ec1e547438dda180498c466d8b5a16e4376861d0cd73a4c36f45bb89661d9c83245ab83820bba141c7310505151e12082271d5d0f8e2bf857d07c515162f0929f033102be0578eab21d902be019843f015d03de19580f71fc114fe11a823b1881118e6bb81d508c6356a0eac1d503a62fea27bc29f054639fa27ac57b28e911ae263937f099511a6713823b18cd119623284691c4e075c734446983a2072c77f44659d3e3a1c0f08e0288c707746bd41eb83a60766724823b18bd02ae0f580ab195a074c0ec8e2883d707ac74181dd03ca3a220f5cdfd1bf607ac70240ab8396074405544438b1e15ac2868190882f18e48064401a5d2345a1e3c48913350ee62df85af0dbd0ed649c893c86db31fc1b686970d3637a21b6cd990d26365a162c53b00fe052a147c29f10ed0a061498d5e83df1a34adb4187871a1a3406f91c12b6e1d0c8b140db89a64de2033c067051e036c0c395cb11c1061e06d81871261036e03380db237224a206dc87b0b821cdc2dd86910d1e244433480670a6a0a3c43a90bf11be50e406d4187aafa019e0338920830b0f9c2a340dba71637c2033c28f11be21ec8a0889f12120a3c46f889f10f6019c49480db12221baca7d866706da1224477853f287e03f69db802a81b72444452828f0b8216ec34780db11b624b40c288eb01fa29ec44540fd830a23ac24485710b06149c0899161104a3f5c83380fd15420da47c586e7030e15142a5841710350616244857106c21664a7a88252a56464405b8aa1030a222c0f79165116507be18283a304de4fac45f418586f61bbc9ae830f297e2f1c17f88b281b717042dd868f1222229414780db030a29cc24485710b3220940f7951f126107be24485710b3220944019281016e23544789191119637c432393eb14ed061648886691261036e45285c10b761a3c4988911091215c414786690b3214fc412846b232202dc46988df0022008c1b5826b04da4fac8b288b72716231c13886a680cf019c45240bb8ff25232033c911051e227c43d84f711ea11a41da881d10de23e40338931113e21ec27b88f5017623cc466857129d902ee27b88f525e220948c888d280cf23e427b8691030a149c08981ef00ce02ec1408825017254aa05dc90b1202036c1f388251fae200c42080b9816e4592033c11300ce242c48088b90ae201a41828f8880cf044c29383b90cda19ac1b09053050220d481393ef104a209c41488692a5613d43ff87fb279202dc05d80b908ca118c2a181570dc60b1445788ad10da110c53a80670b560f1c20042c5860a04dc1d1806904de4fac45d41ef8226149c09680110032238c47283e70ae2036c41288291fae200c3fd8841016e4594455809100d2444c7c481eb03ca2fe20c2c4f7030a238c47288850a4a4d7408f830f01b6384441488ab0ff62cf416280630c1e444a0c2c8f909ee004400c8883110e22449788361104a06141bd80b722ca4fac43f8091110209bca508ef71de21af40f7488391f213dc9ae830f1106242c48092f1104a200c58a80b722ca226445c488386c2047c29e86ef077e0dec5bb486f89ee171401188d911ae23542b8852501b62094414880320ce1fec85c8b15016e223c470866d0cd648fc46486ef10de220c9ae830f051a530c454889985fe2dc2437c3610a4a21bc34883b902264f243718a7500c601a474788a8911f13dc46b852526aa23142aa85691192223c4419307275604ec072488fa4c24f8ca57481da7b21d9c27b881d251a235a40ec7670b060f9c292888f11b2238406d88251fae200c58a80b714f6220c089881d06aa0dbc89688c90a8a1b9c40d481d8b82007c135889907650ed627b891311f2226c40e83b5293624221dac76709ee23cc2b8836b076a221c8b0882510064a0405b88e8903b2074479890111c615c44738598903b526c40e891511c9226e27b889a88d313dc47a828f1222199c489846911372274a4d889a88d313dc23488f30cce23d4147881d122a223c4724915a5e2239eaf2882488d313dc47a891108d2223e3b3928c88d3199c27b8469077a15c461b857d26be03ec44788e329662212447c571111e20944148803217247a48e4888709de0c04885488fa2c2223a234c66709ee1a4447389151006209406d922f0a4a11a248ac66709ee1a448f484690d062dbc48048e791c6239c8f491cd245d244e46c88d710e314948f4880310e123e6375875d2a61207646c91311215110e40e85d30b9e110a47bc539084523a613687670b7600641a6923524620c440e3489f913e21ea467c7672b0d22f6180812e913f0a3c44f88de8a8f0d7c2a348b18c22444a1dac3130769229e375875d233d227eadd937491330d4410c48978a5a4b6a444c357181504ce1ad813290fb124491788290ff6209c3ff856f0a4a0f9c21583c52b5e526a43ac579077a0f042e085b326f6196a435c0e304d11d061c59011024e5572339c51f1f4111a648a84f711ed0a3e43d84690ce624c4147874110d521ce5408ea7052e) (ReplayFast.packedGroup 6 0xbe44de447f8a4e448a0d6c685019e12bc23f81ad0ace54ca627c557067d310e298814120fd30be0a39592917f310c6178235117d310e149829725d5237e46f8f1d1c7e0ab479a4c2f98ba387411d8e3a985737e415b8cfc91bf237c72782a11e9d300e6448c7a972f22a446c8293052e2e5a460d277007a50941e441e38aa6155c05441d38b06099a0e6c1d303c607dc0e68ee303d3072c74a41cd839a23020e9ce4f1c6207a40e98c0303ee382260cc1e31c9e38c40f48c0283c7078c60c81dd182d078e0f1920c843f3afc10f942b1ddd087e92e821f1c6130a61df83c108f6019a60ac3bf0782019c25791b69827140c6ae48b7814203aa09ac101026915ce2b988b6980f160c360467b891211922c1c68500ce19ea2a6c5830a992fee2dc86f9277913a62748d9e888b0dbc2224bf99d9e38cc11a8f1897ef478421348cb823e452229fc8cb0a7e35bc1198c4e9197357ca518c449193232c4644b9d8dde43f41774b9b88ea203a10ec21d0466321a5a1cb431c612e5e63682211c311f0eaa587c31a2d2e0e5ce823b17052e16044862904052dfe5bf8b851a3e0a7c7674b8585560a4c68e4b7f9c3e4c146804b439d62089c64c4b3d9e1a090464c4b3b852e2e1258acc6f1c62088470d49658b5225920ecc1d91c3d2a0611d8e4894f7356453d82ad055e345a53dcd41056e393a53ac5af0b62457c10c4a73820245fa4fbcf3d1a6e0adc721499b84fe3ca23c8c99b0f2234b24cdc293052a34224b2c0f70ad520062158800927f39e411a8233199124e610682488deb1a2437a94fa926f1bacae24931a0ea15bc4cf492d8fda244c3db89148fdb1fb44968da3054a3582496c29305223592494c5b50b8e1b7a48ac9151b6635941558cf4922b24546b182b119e5245615282a719dd244e860891305660aa46b149139b7e0a946b949119ad636e41498da8905b1bac3aa47a58f4a1f54416490b80ee0522484c57b0a5e4262480c90103c607a471449019dba077c72348f58a6a167a479c53b228d23c6144953d0da63192475c15d227523a6297886091cf046c0a548e58e5e0d02471c2f517ed2386aa98d63054236fa46fc293052e39fa46dcf371dba0e5479d432f865e505a057c241015d236646c88db1da20a4c71748db855a0a5c70e48d99dc2387c1508ece8f43056c1ac87a1073d235e2858fb9216d23563b3920b180e1c8a469d383211242d2466c3ad1b3d22ae2ea81e717c92126a9a871a90433b1465f82271cd5203e03392b50d1d2036395872d210a4b0a3f8ce6105263ca23efc1a10346099a140cd8d0502362a3e1ce4f052a38fa0dac5f50baa06d23ddc52f0f561b7438d47b98a0e1e1c87e47ab8bce179484c4795a8e2270a3c9d52711a11e461558e368f1f003404747878bca1c8a3bdd0df02951dce2e581c105bd19c6843870b27f519be36e90b48c930d641ae8a8c8c63091c316ce0b005517de54789a68bc3049c06681968b53135cad845a58106080a2c3c1630af205d22a3c84705dd13f6394835b073e41448ff87e889a710448c4449b83461354269849a893b12740f081df1685127659d81ed172d126e31c910c88d3075c98e446183ae510498e43cb8c624cb434d85f30f861f7c3374223807e47d20f5c5e30d7218aa056c5fb015902fe26884d7017b0504aff40ad89aa134c2f1921680d70114035404da6121852024c4ff27f1000635e86b70d62086c46981eb0002324c7848f0119c211840248ef9009a08e47158547064a3f7c2bf8456809b02646428c15008a02f43c887731c56151c1288e8b039e4c9a024c6b10d6e1af446981eb000233847808f0908c2324c04c869106aa086c1e18035087a544411c8e2b06860ea42a385e104a20c947458fdf009611fc05e8add0f221e543b987f1101e4c9c1e5849d039a41c2000c1eb0d7a000464882411c4d00060f586b711a60004615824119ad00060f586b10d22000464a82411c590006111800118e20944466400188c20d54120843f08d2026421f8461017a02fc000804d00922dfc24d80ad1091126e21f862f0ce216a42fb84fd09362034056c7870159126e24e8525093513f62c384fd0ef61eac434919488d318bc3c7879510421f7c33885a50c91088e230862f0f2622ac62d81cd0e2a322a0f5c6b10d6e1af446986910446094446a862d046a11a46148c6b18ae18bc23081eb0f2717e4993949f0ce118b665f8cc518ea30bc23085f90096086c11c8c69064a072c99387b90f761e4c3ef80bd0ce2025c316821891ab088c12886b10d6e1af446982330476381c66c8e6b1cea012c04c8461017a1e443b9932703d71c540f542238d6e088a469c2571b09233663c822918b5232ea408ca304423ada464d4811dbd088e11182330476088470b48c7846608ec5cd48bf855a3cc245dc5e92a6922e626893ec916f148486e48ad8afe478a3a8c5150ea211ea2cdc59b115a4c4c68382ad1a8922ce4598e411e3522ceaca8dd6915f531c26648ad8b364c4c15282a91a2922ae025809913ed22a64b288a91c3e088470748a98466089c75448a59886567a1cbcd671abe0e5c6b1489f861a0a2244ec36129e9226e28c8e5491331cbca5b489186b244622a2c03b0a89223e25a8674911714ac83e4037846600da20fc79d083d19ce2b886729083135c42047f98bc21fe2443c6332be5)) (q (ReplayFast.packedGroup 6 0xfec7aa83ff18350fee1fc83fb183d44360a093189a0f34ac71a82951a0d34ae14982ab1a550ce60d28338a20f14f418b51058bea175430a92a9261922ae2ea81e7269622aa87bc4d129fd43d612c87bca1db004c0058090a1d31b6c80d50dd8b72180cae150db8b72570a336c66d0e39434e2c795dea19b45e47e150c98daa0a22861d179032d02d618691a88163212c17640038162000c05a50c18dde0c5a84cc0a110b303847fb88588ac3142c2b087528fa7045c3e9508fa2864c52846d143011542163069222a0fb057c087466b8e3a4754375872b0cd541e604780930a7a56927fbc05701c131e6281871a8edb1efc3b643bf877e31e2017c3fd005d3eee0d18fbd1e71089e11380331fed221e10d88868167026c7dd80b29ff7075c7fd505d809e41723c1c141121901ae12f880e805b00b499b88aa805f00bc2e9806b0f064caa4cac58327bd0b6616c851a878f0f1c4ca478b81321e2a7f1c6af25290eee01a8fe30775419621e9310a0bb038c047498b849e00aa4c3c987092e262a820c14102e51e2e1fc90408c9702d43c5864aa08310f42e99310a063086c3304987932a12644c35021a4ae00aa4e5c30113954046291914ea0170e7caf287e096271b9c82d4b03822e1b9ca854337866e058c92d873125a648ea57ecafd160612545894973892a264a4abc97300d2255a804c30d2435324e37595431925401650c83c51451251e1ad89469fdf2b2c84989e49fcf424c4bb44a9895224d27dfc36706c22ab264ccb3519322c727ddcfe726593e862d890088c83190439a4f9b8e5215344318c5c9f2f08cc6b24f8b89c63fa26c3cabf1c092a061198a808e871d0c7dd465f8436197a37cc5b11b0d16ae37c85aa9f13279432389d89edf2bd43238ae28cbf08e47058abf0cbd3d3e32388009e7b0a8c15782c69e770da4a6c4f379f6e434c62e48d395762ae4aac8ac08aeb15d429a88d30f561c82254c95900d225ea032c76700c910ce254843327d13cc6347847504c93c86769829f1c612ade0428ab69e3b48241274f1b87c21162784c00b1e113c660dd81d29e2b09f49494f098862478a780c0b7227d119e24783e72316459c23342c986d20b2235fc75d0d7d3b162af8ec490b7050442d4e118a0e3842057c099015d3be62a896029137143444d4d1d8e5e3472455c02d115517861c385e08f7314643dc4417848a105a01bc5d5006d11de2ac84768cef19f433b868100ce172a770c30f2c1d1f4e1b187d2881f14ec207446d8e5211b276fc1452bf13b763ae96048d7f30a435f4ecf8eba441a762c5532b3121de397887690b7050c42d45958346165275fc5892266128442346f39d4e28ca219c5150de610ca75bc38d0f79391e1418e469d633e6c62e4eafa2d21dee08d81670ef53aa6854875a901b0efc1e08c788f7b203486d41f184ea1ca41ad839d0fc21f943ec87bd063e51f40f84ea7a1262b3a74fcfbd02a6172a749c43126653a3e6ec8d6705423692745c30110393a2619190949d0f0bfc5384e838a4a165a73ac52f0dba5462735c2f513fd318e0898c629cab437ca414e47958e53ea720c75d1569167629a859d09620f3427386db0e0e541c7164e3ba14e2b1a717c68126a938b626888550af63ef4abc4e2b8dda42dc7de91849c53235c7df86050a35388624c89d68a8f1bbc29784d1061a40142a34e1d8602385e828839f09f613c48824e1389a22afc7f54e118a3243f40fa871a9c13191cab94e07896a5422702cfe90cb91fde29084870fed380e33495d29bf7019c9604df185fe51226f4c30f023e430a175c32506520baa6a2c37b1a89303e37686e9146912ce28a86270966303a6ebc30f0dde14f4a898c889b4745fc5884d998a0e146438d4c69861a482a2bbc6ef0aed259e1af835b12cd054608e806d02a110be17e8c68879f34dc22a8457079e10ba6bdc6ef297d35de81088929abb28bc50f89f31a8228626acc1bd03f93546330827328f13516377811f061e50241754d418c2249a269bc659263d0e6e137839a9a5b43d46cf4d1f810207fa5fbc38d03de4a6c0338bf683df0e340f780df0a32065268ec38502d20d0268ac30f00ce14f43ae86eb0b1a1894387882f220e13541438d09802a046490246138be6184a67ac2f51399272e17a89ca958f1a34033908487370bec1cd47cba152475239dc0fb29b90aee13f873b05761f2c27984f11f2d2af6504835713fd1ea61ae87a8956b163488b952726ba0e24b058c888827179c20995ce95632ac45638ab1156a2ac42478abc99c32b0455c95d31575336629c871a99af06ec85448b1891e22c2662c4970d4d1e6e17e879b24c132b6089905a8ffb1f9427d91268f0322c403487810ff9328e08e81509933191c0154c958dd6324e97a935299234f4426443b18ec20ec2645c71d0dd21b7a644c30f0dde3192643c03f08b131fe20684ca98f702149bb41cd839a02aa326c64d2ac112ce25980892b7931e6241806684971944107824a98eb195c3604c718dd61d6a634c35f0a4e0e7c634904e98d70f449514c698a82526246ac62711a923ce04288f298c70c0481242e5849e091c55f940685c70b8c172884698c30b5c4234c5d86ce31f2458c52900d222c262dc6430ad51fe629b88e68feb1fd43fc4c578b8616d47f74a3789264bc24ddca3706020bd44dd4a37946e) (ReplayFast.packedGroup 6 0xb4463087ff093a2eba0c4c9eb147e294c46489bd1496044c0c44a9582a60d3c10d8765207e15e447a846d0e2a14d40038983095a42fc54a9405048a03945f58a5129160f225f5c2c1071e07fc57c826117d630946598f651cba00b47604a95a07e001c0a9898308da1c5454a8a5101ca092412983c8952b2a540724bb39c52099a54ad2dd0491054e3b2903f0af223d400383531baa15e447a8a77152a058c53b85790b123614192833106522d6c2b58153042650044c14b5b9766231c5ad4dbd81ca260a5f5c66915d52a566de8f6e92e305bc709496997d6365c0f38d5e919327ac9978a3e88db2324236903f000e412c1a78535239643448bb8985126a25c43b88968919340fc3b28a95000e0d3c2368eb1069e0c944644eb18af223d46eac6611b7b12dc4c148c9919229da54aca95000e40fc57c4a9588da40fc1c78f9f06aa15e400388f5155a283c4e98113090a2a5241bc575036e20da54ac983095a039457580b7031111b681f800708da2a548a08982952b11b481f800715f20574ab291591b6a2a546c3caad0ee22a4a54ac9cf06ca27223efd03f000e260a160c7df05822a524fdc7ff15f111b64fd903f000e1d942364c5b89a2361a236c535069e29dc4c190bf0cc23dbc6de418982b611b40c449fba07e001c57c8db50fff3efc50747df8ffe1f7a4a3ceb123791f7e98b89fa8de31bd41c187df29f61bc469b9456924f0d844a349238662316a15ec7cd0579245e70993bb03460922487d3930212481a41bc70704011fe61c188e4800f001c2bc95710eca20dc3fc915b2c2a041c08195d5121e24bc8f0490faae215e48ad95d50ff2040c083811b2bb6585429b91cb02ba55ac24289172c2602dc1aa82f306862a3c1ce87e12a76478406f890e922f1fe408181072c2a24948f04837800e1d947cf85792ae20d0c1d2883714662a8c1ae82f5122e058c1a7802b04e60e743f189a926063f2c8378b211622517c5994917aae23e7c55182f51466045c1ae9023159d20de7cf956b090a0d0c41b8163069e00ac469818505e6052407d81091cd620fc9818fcb095a0bd454e8a99152e3d3c54d483f84e625b41d091910fc1061646982732ad612142bc883f073a4c0c7e584ad20de0612469c35f06c227fa0c2c7e3030a19a458b8b0728be2c8a41fc95304e60d841ce95170fc120de7cf95710a6e0e4449d838f2a7e1ce43f3862f8c5e0bd44b647e7aad64c0c7e584ad0fce427c46947e7951a2a6c54c8f37152d1ce650489ff1aee238c18a89f28c5f0e7c3f0936f23222a321d2d571145e2ce45818aa0800f3e243b280070c5e1bcc3af83a4830b1f843f3880320ce213ca1f8b171602061454c43a5860245041a7802b04e60d0c1d289a90fc215e447a8485227e02dc06f87388eff23d424293711e021f8439cd53b13391bce8a089a68c5f001c7c4862f0ebe15e40ae83430de63f2c9a48faf2b921ce4588852902ea03ec3cd877e8e730d0c39c88370fc2432a41bc80320ce245c55c8fb715751bce1a186f28eff4344551477984360d4a39ccac10e52413c8688a9a8de726a4337c9770e52413c87a462f800e3e243b2834315961d7c59c8729209e434455040078ebe3e2400387650a6a18bc1a7802b04e619bc4d490bf16421984a3c46e58c8e453a337c34f00561d9429a83430cde3f2c85f916d095a19843728a19143e289418094370efe3eda372c27302260d8489290a50cd2152c58b904f0c8e2a6c1bd8dd48cdf058c2bc834312a60d841808c630a96571a317cf890de614d47c480070af223d424281ab217e12b430ac34306021854877835b0e52287c512839f0cd21ce43f0461594122b041b0951f209906ae7f38952800f15e43b285890686248c4938a2f02261d7c59c836121262b2c0b1834f00560c046319113073e416c2a5815702b22cc43f087e30fca13c437186e70dca385c2688fd72bca1f3485c813701f603fca6890b50cde011436c87070e1638143ba8779000e1ddc41f819f057206ac0d388370c2a18bc7a44f898eca1d7c4f39147069e279401582730a6a45244ec8f8912823f2c8b684ad13ae276c8a7cfb722fa4d428a3c9e70a6a27944e89147229e27648af8867100e25047e5934913ae3edc4ed515fa236431c4e6514f8a6a452685f8940a28f26e44a08fcb217e45b44eb89d9095a3cdc4ed443381f644521e9c3d3086544ee05b94d0a2270d84180810118c6152c70b50f5a1a225b257ec5791f1a141c2cf464b887e192a016c09b00590fee1fd8afc85b30b5c16c506b9b8642dc83543c7878e26827accad315bd2c96029853d2b412b4e889849309122b4a035c60703421a340354b1b8a06145497a4b0b8d1a019c0d190f495ff2bfc5858b1b090e2c9266cc6eb19b13d4e07a8286983b519cada4afd9eb230741fe8f5295f72bec57e513781264ffc29c803f083944ae29786db0e35449e09095549507057454141b5809606d2891c0132495446601e878325f6450c00a805521ee15748004b8da7c2433c01e907c96af2e345d5823316ad023e3138625011d1d4623d875107de488a889cad7090e2b9a842d0d921090ba629c82e898f331e43064dc38bd2370a846c03d21193fb60488f5580a2215a60dc6fd0e1a306a60fc7050e3257b460dd13520f10ffe2aa8fec878315548d543bf8b8a0f0456383be87f7))) (q (q (ReplayFast.packedGroup 6 0x12b43ff40919f5e01d600b87691305005e2bc8007002e1d9403a80bb0ebe14d447a90bf090a220c7e5806301222c4449789e716424e5404180fb021229c45998611207906f69d493250161003e8a5800f0ace002445640bb80ea1d9400b809101761d7c29a8a33217e2c840de834f1d4d06f66a8802a817701d47e580170af2001c1a1815d11960d543af88f51622038c29481751f8603ec093879b154502463af8b3880eb1d7c4d48017802e0244003876500ea0d0c0de8fcb260601dc9d6956b095a020c4418063017607dc3f386ef023e40ac18780fb05c20e740ad83a5161207c453443a582a62c1c6a08a62873b2b04562866919c10b865808abb14ba056c0f8c2ff0c2207c20fbcfcb260601dc9d6808300c628a44518d5d01f64e5205dcacb145e2c7c5948b0f16621ca40ad8521078a153405d41bd800e005c0488083069e06f49df8765260619840b1956b095a01d47e585790b1200ac1d28d8506c20c945d78922837b005c03a87650122001c2bc816302ea28bc1b08141069e020c0158a6f05fe07da00ec01d037a092410885ca8123005c3b287370af223d4256848509420e7403a91470c2a28bc8498aca8043001c01e853502c615e42c486ef0042134451f8091061a15d438386db0dba54dc0fe82e3037a211c1708e9e8943001c0b180170af21d9447a8175007a12b41ce834f0cc2162401584a1021e135c1ec44a18b1213441ecc9231b090086377803d2286499c93a810f0122008426b80ef061a211c05843a59432289450f8a2f04e61b921cecfaf002d07de45483251dae32841198e42830b014c048400fa296159c8aa800f115901d600b8579000e16240ae8fc92692019c06d91830a6a3ebc47a80e302ea3f0c01e812100ea043c48b8e131271036eab580e32c2901d600b876922820d4a00bc39d0e6e06143378589000e1da42bc85370eca01d49b883d9071e0e940a0801700e605bc06d84a106a6131c0398109028207dc12481a3041a4122263c7012a6e412406b8435841a30ea00bc007073a15e403a9371074a4cf433781850b121da439b853707b204ec1c7893b002e01545bb4017800e0e742bc807526e20e9499e8055002e00f4ab5905d048606142c487690e6e14dc084816f01b61284afd83530a161c0437d86ed0dd21f2439a85cb0ad617bc762824526710e961a1839d0cde1d940c28589000e1da42bc87370a6e01d49b883d90942222c1d284c7029a01448f5838f06a605d40af858700fa07dc1438249277216cc2e2843483ef4fdc12294e90e4237ac0fb93fc8b0f1cdc49d8a8f1b21131e00385890af20e7429b866f0ed21cdc03a9371030a0f641c781750ac61c0c18a956b027e146c2388473164a09b221ac6df10e50f66377811f2a4e40ac18788d3086a05bc99e934d0b521ff20c2c39d0eca19bc1a18163069e0f640c2802a87b30e7403a80070af24dc437940758ed21cdc3b2866f073a55ac29b80070b120d0c03383d9098e01d420d840d0b0e16f40a0813b02de0d4c3bf838f212a18ba3bfc6ef2a4e1c8428d90490f6e157c420857704ba4cca2dec587073a55ac003876507b2131c2088c37081a106c03a807f00ce1da439b866f0a6e1624815893b071e16f48f58721125245ea2dec13f0e061c2c28d8bd30b522d7c1518bb88b0f0e74ab580070eca0f6426383f70cde0d0c0b1834f0cc258442c381411b0a0c94194857703090f6639b87650cde0e743bf91330ed255ac29b8579000e16241a983d9007a050409d816f0212040c3ef893b071e20fc74981090282019c2de904900a60994136820f0d1e16b42dc86ed0bf6562241fd13300ce16245e5801d041a028c41f903308b219645ba80670b123afc5d9483f8a161bb4374856b1a6e506478d47df8276050401e80670dde549c3ef883f11a63a4c01248d380a62104ad2483f807a2f2c82e825d01464d3442087fd8ad61b5485943d9a266019c29b85790ed2001c2c4902b02ea0e3c2b1816102be2f2c2de87fd272621741ec86fb20f11ff62bc81750ace44cc03380070b7a1ff422c803f07c245ec2d685af00a61a3c13647fd848a194439ccb8b04d518be39b893b074a18bc39c477f869e058c1ce91330eca19bc003834300560614379c6ef023e40ac187803d2a1d061646983a5030a20fc735430b823e0c2c0a6466f8cde0d0c4bb872929e2431c4b6466fa03a0e7639b87650cde0e741a19147124e25dc4a9815b18c519be2bc800713d61cdc25d839d068619bc8a3439d873a001c031834312820c044a98361022640942a587fc873b001c2bc89eb0976415c1a783430de60e741808cf4873b0fdcb08827314961dfc1ce4a4b86be25b251fc05100aa3f1a4f5c15d13d60064af049eb82ba57848918009002e013c86647fda2420e7c3fe90509197064c0718afc906f00f493347df919651920a9c15b1f35001e81f80070eca2bd43ef8fcb207e15e40a982f3000e27ac3af88f5095a28fc4e987ff093a0c0c377883714a11ffe57681010ffd28fe2bc88f5095a3f2ca56814901f61ffa4f5cfaf0fbd1ffe57c8aed15b62bac7018ae2893b54144e941538ebe001c81f876515ea054c8bb87de88db09441298192831338f46d782b71ac1054e81f846d152a0c341878153069e15e447a84850e2a1c0c29a80070b12260c7e584ad01ca02dc0c483c915f2) (ReplayFast.packedGroup 6 0xba4ac280f08ee72c846d18b3281e30ba41db903f0ec203c4493877327960eaa154c553290903c607882a90afa14bc17242a981e2249c3b982a905d20ebc1aa93e101f60edc3b083b52796203429381311466287c5048a2f13fe125caec480d876a27644e889e713ca27344ee8497120503c63b982a928264f8404f90cf0ae6157407891f7049642dc406817d1ffe1e7496580e525f6015487b480d85520ba41d78b8d107d1dce154941327c2394c081879d0ee504c629393ef2562044c098882500c63f5c89d80e48fbf1b6c1414781879a1e023d2c00d004603cc058477385520ba41d7877301c91e760688dfa8ee7504c123820d04ae096440690de813f1e7404f4573877a428403342a7930e26244b989a0852334a43ef82a70522340a273c5411e750ec67ec877285530aa41a882e927950aa681f896d1246233c1d88b3714560da437383510552278417c84e706d62b243d2930e89cf468c2738f1510d90cdea53812e8553233c1d88b3714560da408b86e712420ba419b8853163a2b240ad827f22364e7443188651f5a1f5416382f7055229ac48b87fd165a15cc58648cf9246233c4a9433786a215fc867824b276605cca0985630aba47dc85b82e9066e14f482495a522ad233e46783b129c9233e49383b102fe0d4417488cf075e245c1aa8929234646448308ac492532b3c6058b32924f0ba442943b186a20ec2491c35105d2561248bc35111eb04240b948cf919e2732459c2892a7a1b4c38f459b916642542cd48d599161c8a469c0ef0a3501ce0398ca2919f279c4e891a313711bb629c86ec87630ba41d848c18d52573a23fc0e52906034403341818226060440e43b58ae215bc58c43b3820211fa19bc3511ca50ba61a88337119e0ba21d5cac9153e2cdc3b889e085d30eac17443798c4a49ba19bc351066e0c24189831107660ed44e18a3d148e1dc41bc8a70876b0ecc174d03f06220c4c184833705e60ed49f082e901f6270c4608a3c876b0c444b043b38756476481f89a307564764184896d05e60cdc1a88309062640fc1d5955b23b225dc1d9877106f226a21d9c9cd13b20ed494b857106f2279c373911b06ca4a9443284f321790de60ae876106f205e21d5d03f06260c2419b82f307564f8407d82e90766230454f8a8d154642ac4ff48c189ce230485688f491831dc451944e794122b247ce8ace876727344e889b913ce0d8c46942e9a7c20c4c1a88ef906220c242c686eb0ec20ecc41f823f231a446417480ea87570c4c1a8903f06220c2419b84e707560ddc4a08917219e092c0b994130aba08fc8fb863104b2094440693a3216e024c846918d007a2302273d03f06260c2419b88d51282139c48bc91715322a7c5468aa3255627fa48bc91714562b248d18b36922f26a47ce895291ab0d4484048c187da022a273c351219e057c2b4855d02e60cdc184857f11aa4ecc1898ef90622417c1d994130e061c5c38a86d72c12093c69b84e700122302273c10f2642139cafe48f58ee22cda477ca9915761dc4590409f8afe12d404f48d78206395246ad09524fe0a1a3e9c7290dce1f4a469c6e704fe40d2458c96911622fa40f68d6c86971134127433786120dac1a5820b066d232e9e1881c916325a40f081df17e522b6293811321764ac21dfc06701a20efa44ec0c3041a4e923c7c7b71fc21e3c0a7489b9ac20a546b1488b8b5654921e7c3cd09ce1e0425a86db079d1e3e00a878e877f16cc1df4849855a33ba259d591096647923bdd4c512f5033e067877a90831c541e446a98e0244d20c7c593093218443544165a5ce36c2067c11b0b1e05948b4818f0512033c2dc86d30cdd20fe11f80e48ddb1bb48a6480583760954754406b8d0601aa3ffc1d1220919b630e866c8167088405946658a161992269cff109a51ff618a8b848fcf2bec57f47df854a34aa017c1ed005d1f2629d8ab68f0314e4703477f8dd244aa2bbc30f0aed1dbe37490e88ed3144c44d475f8a1638aa379c6191a2916762c4859c85770d1415d46e58a521e02338c3890ce11b861ad8d768ceb0c4446a466f89ae3422332c4ff109118be28888d68c2b22ecaf545ef869237c2259c315096507560d781d48b7b474c390458781be019c8f045758e66483a2a6c48d15b9100e1b084028a5741a488d4521822641da250c4bf094251fa26dc93f167a39e210ecb43043a2c52263c2630d85128625f8674888b1d9c22244038fc222747eb90670a8615049b643d9883e2c421d2c0df13390e7624b89d886a72634034896085c3135456342c18a5e1c6a00ec01d03e2019a0f1c1e302e907de319919683e31a34a1641539f26511436440db8dc2414205dc7291c2d02461808361201501d667e84db1bf10086377811f061e35ec1bd874305dd001e003876e803b0e243de401792760b02003c589000e1da42bc8017003a024403a8fcb13a655c4ab5807701b6130425693ad01762be40108ae28177058c1a78a770cc23dbc5ad83d880432ab457a8aed15d6054c507401d8ebe1d942c480910ed2005c03a80bb0a5615e4003885d1f9652740b78e1315b6199457583e7020a03ec5718af5092a14a447688ef025a018c57c8fb7100a201c3fd90b910ce100c45891bb07862944549938325720c3401086db0dba2ab41a987b718fa0074a1a40bb95ea3f2c2bc875f11ea)) (q (ReplayFast.packedGroup 6 0x18aa02bc0110a26143402b816b1f9a009219cc0110afa2afc26882250176001c9b1844b0ab61dac99a8615069e0a3ca9e8fe112ca048c39687472152405419c4095802215f4268949d012a3eca30ac6150cb9231e5748ad715ce123c578455b8f861b6c6a19363089615f405d8a8f069e54f47f086ef02461c8c2ad889b1c25156e00884d11a6e17ec2fe855b118d2a3e14a802a95031dac3e1489b97a22e941558b62909331ec0a78119023e3ff23f9c84911360aac3f9489b9b7e0adc6b1428f95020a3c44d4a8199e233cc1498cee9093212467d4a778bd254824c8c99117a129be3b588de9417282c5c48bcf05422eda505ca0b16762e7a505c293055a2efa500c8bb1f1653a2271c225000e1dac46f94e90e1a138c709899397a22e941498bc493232e941568be2925f39c41568f808ec338c477182ad1e21103e6e0840f1ae908960788761213a18e411247618ec222d248ec53d0e41214e94d9057051634723b0c85301e23e843168639230e1d8431c80f10afe0d34a0a87351fa61c842858511065d245e48b8ca50542326a48bc293055a3272429c0f10056214c8c386390439240e2b5883b0b1a1a3a429c34d10a523b65d28b5d04662ed2429c62d01e215fc7d0802b043a22044298174915300448bc8f8c90a742cc46f4295957e316c32e863910a508866018b7f11520a4c14a822091bb237475c82931d69237615682a11d6523461d68316918f10ec45c9213174a2d745ef824500662e9c0598bb4917f162c26483c717b522f60088f95146922d60788224844333fc1108c309147094c07248a197920aac5b0488d9a4630ca43dcba916a908d611a82411e1608cc11a47f9855a0adc69d47a78a9e15740ba479390722e0c5a7478797262e542b5423b9a2208ec61947278ad6012428587872a69191e5c088c7169918b6a0788828b9328bc3238a1e846b331c11a8c968b8f236445f8bf9150232941508c5e8b8738e473782971c8917065cb8c02878f0f1c9cf85c10922264a2e0d39f132116d630a900c8b6746b422a44f7802202ec948438b80223f240b393ba85230d3c112c8a5005502ee05d822511d90926124802a81b7149c1808ebc817702ec06d88dd069e13dc01540bb8b8e16d40d285c10522237405d88a32126223408486df1b9902ee2e088dd052203ec2d983450b8623443c986ef0716049c4468a01125e0c041aa80ba8b870d140d081a505ea09fc7918e911c6a3c4c3ae8715125e3c7c3b881d1111a0c5445a4291834a08b414845c18b822ec43938555292a282c015834929e20dec46845c18b8224ba2d9c0db0b6623740b1862d1146170c3d3892f08060d841cf830105ea17223d3c1a3034a1fe22e1c5c30b6a0d0c1a4802b2b76196c94c462d87024a3c43c40db8b6618b40ae80db111a584c43c40db868a149c180831f11a20e2c0938387125e2804394835b01b518b6451909306b2223448b87928b931e4c44645c59aea36c41508df887171bdc0d081a50716049c17845c18e5e2ec2148c1a5052234a22d9c5b3123913de0d188a4880313dc200422daa8e1c2c11645b3800e16ca148c1a50522341a2d9c1a3282618b2112c2250b660ea407881a30342170462b82668b8303c401581a31b0916ce078802b03460872112c0f10056170c0d185b5044a19743b380f10056068c10f4573a4b200aa0bbc579000e05da251c7e521721f848338fd7225a464c88543bf802257321dec011034649221a3c0110a7a05440a4907302e9093e0088007149605cc0838fb280eb045c1ae851f1205019e1a7802a804703c4015802302aa1e9a011c347273900462e4887b077e093c00885730946008c033858b077a17042e285b3117a196c3b5873511424d8c36f8df518aa377403a8a6988822c6245ec5c910f60efc12780110ae6128c01185c10b660d3c32d938b0ed637d2127c87b0ae6008c2e085b30cb6093c008887b0ae6128c01185c900560efc9c5876b1e1a3d7c11b8cc8910703c429f802a8947220c43d4023982a21ea00fc101117900667558226802303c40088023003e00642518a53267e0d344f54a5381e2361401544a381e217042d9866309461972525c007236928fe01a80b293d708e401549a1871e1dac00b8dda930f0e3c00b8e8e92f70ed42cc44a380ce128c3428c288963159c2ab84b108a50936126822500550c7e1ab827f073e1f843f487d9212e0c7c2cb45bd861a16f2203c109080d05f60be95be92e70c34a554969897e535a49fc82921720454922440782c6101a49cc361127124ee2018361073d0d46387835092730c0413d48eb82ba4a2403391c6818323ac06045bd85064f042de433b86f616ac19d49298a3e15bc2cb882921724042007c57f097251ec784806d2092003a493c579000e4b5a491d29b0b0e064a420c841274524861ac8917822e245617a956e92271ca41a294f0920720d4888431f8a86150418f48cf8af2001c96348cd87ce1234292811325c24bc23e7c76b1c3507160e287ce8ef71dec7ac4853979a2e92424c84919e520361508d628e77245439d89128af7311462482311881103e1568df8821714c40854351875a23345fa81ed1bdd07de2c68c5b157e15a40fb865c85d3103c646410b8216513a078c35101e20ba43b383b681e30d4407843cf8af60f3a3a1c6ef023e1d0c7da8c8881e3) (q (ReplayFast.packedGroup 6 0x30647784b9017651eca06804f01821d9c93a84cf0b761e8c48644cf869a03c4619821c857715fc25c80bb0ace057c229947b281a00fc3ce400f8afe12e405d800f15e2522415d80fb02ea159c0b1946085770d0c22f8a0f146627fc51489f306be0bd42b7926b057620641cdca090fd60e6c033445f8b021e6457c8aeb15262bb43738369022e133c28f926b10223eb4833881b104e1cfc22f922e8f33208c54e8b0316650af6477857f097202ec0038343166e28ac3cc800f29122bcc535836105fe32cc54f87d31592058c0338175034e0e6c07d82bd0fc532ce578857f023e3e7c187902b21c601b478488428f33001c4f0800714562cdc4778cb3165a40dc54f84450f322bca659c007166e02ec1a18ca301822bca651c11306c20c04812839f02aa128c07d8eec994352ec0d688ef943e2c840038b1d06863284571800f069a276422288ee9943100c1b0839f06020bfc17a89d914ba3ea454c4c9b8a5e384a64cd0f7228507de0fb853e992f0d2407e492ba12a1edc64448bdac2a034c06c88432579086e10d892a8b5b086c2d646f984361be2015c8bd005516d610d85b4852b086c14a4435886a00aa44ec89d00550f3e1e7802a83ef086c0fb434b869600aa41fc83f005503c6078802a99173c7401546f18de200aa60ec21b1839321e10d8c9898fb086c7d04baf84362eba63acc7500553186a2b802a97172e2c0154b89971200aa62dc21b1c09092e125802a94eb086c53a432f84360cba62bc21b2b6930ce10d9414946b28d40154c2984364032612c21b2115305610d8f3889f313e40154c0fa7ce00aa11fc23f0055302ea48802a9807086c8c34bf9aa1a00aa5f9d44d00552fae9f5802a97bf086ca3b49eb93d600aa331c21b1fbd1946328802a848b0914015420f841e00aa106c20d00550846108802a8c9f193c01546578cae00aa32fc21b0cc5086610d82188cb3196401546558caa00aa123c2470055197610d865c85cb197c172802a96272c4c59a8bdf15ea27945f588cf145d2fae849892715952f7e59a8217842e4c6a589d03f16690dde1bb87bc92574f94133479b8a4604043cd485b8afa0e24297935f1fca17b433886db11151d0e2c38ba6875f511c015436f823e57a4187902b21c61d0a1b5c3492a51047608e8af4842f04741ba8af50af2001c10b8aa10dde3e7c815885b02f1085eab88579000e085c1a292d71595085e17a811716262ce208ec21726b20474189814902e602ec31682250afe05d42b38c8708b1085e1898109075e0ea41b5836f01e2166c10b8fa129d10ebe1d78313044a220a1d7c313075d0dd6495915b06ea28364958a0d146355b43b54a0d97a624ae4958a0d001e2542495c92b2ada28ba495cbdf072228c449596150ed605dc5f4c1070206161a5efc3910e6e1dac5178bd3ac2a05dc06980d90176210a5e8c7f31fc20a3a45bcb41116d237646e8e0d1c320a5c707476d8f6a1db25e7c63f076d19d6377884b05dd0306a3d84b9281a013c55b914b001e14bc20f86751219004600880c082fb00440be45bd802216f219dc01106750f3e00883ce876300441d847ef80221fba5e6c0111d5d035600880d4911700444454bcb80225492067c011019d128600884a0900b004440241bd802206f2378c0110de12efe008947e87a700441e94bb9802242125dbc01120d51d4600887509767004466b4bb180224b7a5d7c0111f7502c600880b0975300448694ba7802243325cfc01121851f2e00887ca972f004475b4b8d802239525c5c011181d2e260088d368b3b00442ce475f80221d7a5c2c0111c5919d600886748c9b00443264b83802242da317c0110c5d1d5e00887568f7b00443de4671802219c251ac01114692dfe00892b896ef00449154b6380223b725afc01122ad032e00880ca96bb00448434b5b8022555a5aac01122f116560088594969f0044adf4b458022575a5a1c0111d9d22660088898967b0044abb46b380221aca59dc011223d2ca600892e48c37004430d4b15802251ca57fc01129a92bf6008905895f700448704af1802247ca574c01125752ade0089154952b0044a144a8f80224eea4f5c0112769212e008884a8c77004431d49c98022474a4ddc0111ffd109e00884269217004486248d78022475a422c01121bd210e0089048905f00444214661802220ba30ac01121b1172e00890a88b8f00447ea45c18022211222cc0111f6510c60088fbc876f00442e54025802200920a8c0b72819003e189801101e2185408380bb001e05447d990cf076e198410bc0f113d5054629e8150801f004400780130c2a02ec08388d6801f004430a80bb02064e3c078802b2092003c10b8fdf086e3614331900d0b620a342e042178022185405d800f0c5a41240b7810702064e3c07888830f3a03ac05486bb042e105c3318a7511bd003e008861501764124084843108b24a7400744598c2a05c40838109271e03c401582252c0e11641f0831d1b0a29d42e346158022052403691eb121603c401580bb21c205cc316876718ca22d420b84da876f0ebc30a83b6846b08d49754965968a316245bd3470d8116b600887570b5a16bc34193e50432004c0e34615875203c40158e0b047218e435d88b72a91156e5ff8a7a8a27001c3b5444ba8363b52105c20b00550d3e4dd82f705fe0c0c4e4416b87ee) (ReplayFast.packedGroup 6 0x47c18782eb052105461ce81f7073a25b405c816300ce01141ce906f153a0e7405d8f8f10621fac1df867d147904de51e83bf12d902e61ce8a8d008a02e44bb86f7023e163472095e906de03fe048901e81732b3c4bb83430b7624ec17f804501720e7454640b98a7a4e6c52340918b520c3c29e811f1f3e40ac3db90b3123a16c44604045873a0fac02280b9153a0d0c04880ff060224ec29380b900ce2ccc80986f70eba546c5988b23299e50da07fc9dd017302441ce8929139a02440338f8f10621fac33e80b9125202ec4f389c32896404c37b8687061a16f4383921a81733e3c4128929073a0d849b5952b0cce273405c89c28123001c5968067000e27841d080070686044c18090110202148c85c91150fca09cc1cf8b3506c20242022c3eb008a0d841ec818102a202460039391166d01161f583d903020544022800702a22782022c34306020e7c3f08fd729a202dc3f290b90fc61f34631815702b2044c1ce80070a5e4e4448f891b166e019c2be8091195a128c33384f10dc603ec07f81372146011436c87750eee067c15c81a722ca29aa1ecc15107430e740fbc007153d06060a8839d000e2a7c1c880670afa14bc0b1800703021dac14a84da8303019c2be837f03ed05461d0867706aa0d0c180893b02260e7405d841f00ce054459c943713521fa484b93c70f8a0f64590415187420e74089867706aa107c2198343060224ec07d88cb0a8615c40c08b2102a226a2219c1631dd9107e39787970dd61634180852709a202ec1a184dd00ce058c2be8fb9083e2a8437a8b5d0b7a1e8c5ef8432883f15f42c683010a4e02ec1a18273222a03ec34487a2874315f41d089e7073a27341c880bb083e279439f87e9212e1f144eb91a70dee512c5ae8e468e7f019c268858d02c615f41ce89cd28963ee437b80bb0cfa270c5ae85bc87430e741a183611276100c1d082f305fe27344e1806704e6536c4f2467d86865452338cb4b16ce08cc5b545479fd217ac32f441f8afa058c033875d272219f21f5c3eb0b76107c2a389d1073a02ec1a183010cee24ec1aa8acf15962a3455d8571278e232c41880fb0fd629f4297885b148e3f94091830d1fc240b22a3c5bb13a224a4562441f93a216ec1f58acb0cee0d541a18301127624a408983910ef20e7405d8007159e2a3456289770b1a107ca708ab915622b04275852f0dca2334a18845f148e02dc5ae89eb0a8d13ae396872b0dee02ec42a8ac717961ef41d881c10ce21c5430684eb0a2e04145fd43eb8b760fac39f87a986c22b3a39fc67713a10fae1c88779118a0faa33bc3430a4e044c180901887d71d741ce8391000e2a2c4e383eb12522a221f5c0bb0dd6420c39586610e5a1554003852f0f76477c2e58677062e06ec5dc8c75180e0fac1f786c7048a1ea4262439d92421cfc1ce806705ea045c1ae82bf068652bca809071204a0e7c27881550fc21f44163929720de2b123d4c86b03fd1cfe17a811706ba55bc1ce80670b77001c56445258dd64e4c2be8109068e4eac3858b5d0ea50e76292839d01761ea40b1906f0b761bac2c6853d0e7e0bd408b835d057e0d0c89880c707061bd41df951b1b6a2dd46178c59204a0e7c838871517de35f42a187e91ba6425c0ed859914ce124452f45bb873a1ea40b1906f06860bd439f893b06ba41c4599439d86861cfca57873f05ea0d741a185bb20e20e722ddc34305ea1cfc49d89e6873b202c4ee87a90722058c15f857d073a1d7433e439d8722149439f82f5022e0d7415f80bb06862794812839f0a861fa42dd9097083e0e742cc480b8e7e0d0ca57467d8a5e02ec2c68c2523aa443c33e882e8f530e443bc452590161cfc29283430f52055417a835d20e241bc4cf480b8e7e0d0ca5789408a4b1cfc139852510160d0c17a811706ba52bcab7893322622792405c2f5068652bc49d89428a4b202c13783430e7e0bd4a80893b0a4a258c3fe898e901709cc4d383910f311e8e297882f1fc91cfe39f835d0722001c59b877907061e8c59a8273101640c46438ef49017001c3d18b3504e60d741b591030722001c39f8b370ef20e0c26e89a306ba02ec40589e1077e29ac0d38d66901702ec0039011165a2d74297841f1fca509c58647a387221cfc0038b370f333094a7c47978eba20b2321c643071e09b239fc6e705ea3f3a321c269064a09b230bc0bb048a48f451a45f38d022cf496c45d38a4e44ba2c0c68316c513d69428286899f04142c38fc288bf043427a44458c7e08621c5cb5b22ed0c9e5c190f6857b033407542bb8ba60fe42f98616835b001c57940c1817600440ae906f0afa202c7e481ad0b1e05d41c585070a32063415d80c111720c9c15e88eb0ef10af605d80110afa05740ba838b031a3f2454781ad101641bc28385190576030410680a8818312fc05d8a8f0afa190c21b80c101ca243412486af0d761ae413481f30e4503060608d84857702ec008857d02ba05d41c5818d01d5030655f865e801f23bc2bf82bd057605d40078445097202ec65980fb0182117c4118a2888bf117c41189dc88bf40e457689391665030605d84b92719003e477857f19420aec0ba80fb057a02ec1a1800f0182133c22f841f0b765414465881d0b02150c3cb8af91f222a8a2ddc9d3139a540c4eb45819f3a328c54944cf9372283c519842f13fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73606e8151800e03c457940dd803e121407882bd01ba05442498497091212140e68001142e4fcc51141cd8926125c24293d527e62b620a8c0dd0ae2124c2448485003e0914078815115d6477456d4151857a0d0c000815101b60d5413580d10441054607580ed01a2284c04289b281bb121415e80dd0cae287c06e865701e2000457140dd890a0af40788137090a007c078849909220374068815100022baa0a8c491090a073206ec2bd01ba2bac0008a2481bb52e47e08b0080d71854a7d401f80d6007c34280f105220544345848501760ba42168b890afe114c91380dd13020004175817502ba0dbe4a4849912a10bae2bf842d0082478c08287ef086a0fc423e40dd89aa15fc05d8fa707a203743f7845910761b440ba80ef22710ba63428513090a4c041748ae110a252a2174c001143e001c2898485255a2144153429181e2007c003806b00ce2bcc003829101be5854aa883aa852300040dec0071455054600f868500d6121400381bd166a125421d80f10d0a144c980800701e205444288ad6837b007c342848501e2125c57a89a700020af4517401f81e2007c0de829105d2122457542e995c60a4624280010522122415cc997057a287a148c001090a08864ce81cd857a28920dec007090a03c45798151800e00040ab814f857a28aa04ec007145a0af44d2401f8cae121400f89a7013a098c075401f80d618cc32b868f000e03c43b58659048a06f4131801f090a03aa00fc26306aa181c30285fb0c0616e405d80070686054407f83872c2a0574a64814f21b61b7c29c871d10de0bcc18b839f03fe1f9403190b9003e267a0dec06b0c66195c1228739013a03c407f815709220e920a7c4d10a5e117c5d440ff800e054400080450922253204ec657048a01ac31987390d1e001c078876b019a027430187810a72436a035c485017603c4346868300d61d243a6874501fe2b1c980814f037a230c04e82210399090e00389ef000229320e6c57f00ce02ec00380f101d603b444792b704c2013c061879d039a2bec2e3870b0e0e1e940558a3b148a238c526422181e21a34341806b0e9a1d143a480ff260202ec563814f0b1a06f4461809d090a51a4248806701e203b42bf853909aa02ec043807b00e22adc228819b004a073438587070d9e1074875851700be0d3c07c80ab01f627b44e08a43215a28e20e6c5c70dad06f60ab819f892226720a8c97f092225f20a7c9a701e2230c09bcaf5000228ba07fc0f1000e19641e388c3026e00045178a1b01fd04de003814f02a203fe07f848b026d05469ea849115b9053e59a93d515c101ae341868d000e01ac32c85e90bc633643f3406b8d061a34078806b15ea001c579849115d501ae078868d0d0602ec5cb809d0f7a098c00e8485000e0004517814f13fa0bd4022806b01d202140438316829f1244512409d800e231c000809d166a285c2468a22813b001c04e8137091e285204ec4990922284a035c6830d1a18cc12280bb000e329c75d809b00d6173432c85eb0fce3d041fb906480d7393c019801d0f7a01ac0e682631d2a339c04e87851fe904de0038a2100022b9a07fc007143a000456f4045800e253c000897e801f001c3b58d30800303fc007804506320e740bf83910176001c84989cd000225b429289a0800303fc022831907220e740079093139a4e4ca9e810900020d640bf8343026e0e3c5518791127504de07f804506320e441ce800f212627349c986db0dba02ec2c1877900020d0c330875d0b0231d41798a990ae21e8207fc00f000201141ac839d06862a74838800f073a011454e863d139a02ec17f8136801f011407f9093001d03fe07f804506320e447cf830f023e0004003834321ce41ec0a7892b02a21daa0a7c045061e047c83d8107020605bc87380ff1f3e1bbc00083430aee530c17681bd04a20974a64814e82a303ec187853d0dde0c6413e87b70fba21848a992f91bae1dca0a7c3b520ea3a1c3d040ff808a0c64377858d1c822ad444a80fe801f25040228319001e0544000815b06b20d0c4f388c513ca067c4ec94e1029e276c4ee849120e241dc17982ff02221e520cfc001008a0d0c2b884970f42166417982ff104a52944e1414f8a5e15f426888c513ca0e242c680bb079e538442a84eb13ae276c58a94310f8a1b6c33388252146200c2148838801f0544000804502fe02ec1a1873720ea224449d856f0ae21f7414b89dd13b2003c1e78e2113c900060229093000e00044f040918eba17ca000c007073a2a7c0228319029e48640488389061e1bbc1c8800718ca1dac1c8809107120c3c3778c65123a06040a7804504fa0d6400383430c4e0004124820506361f6c3f187dd073e0bfc53641818d6e144a0a7c30f1f3e024408f86ef269a0bb4128805304ba042c29e80bb000e40ac0b78843187602a42ac884705d229aa085c0bb0abe158c0548843044221cc45d82488123011418c85770b52047c18786ef05de14f41ac85ab036e06040488c89222e24aca0486dd029e21242be810b17aa306a048c181023e0c3c37782ef036e15dc02283190722001c3b5858d0121060608f830f0dde0bbc0db81bf0722011418c87790aee02ec770902b1f3e210c3db889d22a6090a0acd09313c1055e00389a282a301141c883190ef102e6a7582ec808b02e40a880450dde) (ReplayFast.packedGroup 6 0x4d400382a300fa02ec078814f018603240718a8f24e24fdca7480fb21620bcc4588243076a27cc00088cb1379053e0b780070992162c0a79271211a471209ac0bb000e040c083879d0fde132203dd4050246091405d80070c664c04adc85eb0bd201ec1308263054611d47f180c30192038c34781352546078c66c90b111ee2344421910883c71bdc178407ba60217a431995b9280a048c03e8245000e01ec094868d0986132466c874d04ca03940439340825303c428980670571037620080dc80f74c042f494050246091405d800701e2019c09482e910e61e9c0f1807b08010ba6319940527ee0ba4289868f0e6a162c2378b7b107104a698085e90c6650149fb812905d2144c3478735178a2f0c237883885d305bca0280070b1a1bdc34684c30992053c072959b007a021420c810f09ae234a094c0bb000e21cc3d381e301ba01ee289874d02521a3413284c30e2e1324072959b00f60b6426b802481bb38fc06e8f3483c705840f142b9802e0e3c7b68e6105423ca2151d0fb099904962fd860104cd048e03382a300ce01f400f824501e24fdc8598d431dda4eac53b81230cf20492091d3f71a8642cc7768a7705720a34091801b27561e9ca0285a90176144c3778bcb232e178c333868d0fe6227c166871704ca146c42c80b707ca0b141218a63249e25ea162c46501c60f220f6c1ed12010ae61c482cb0a2629ec2f495210a5e0ce2151d3f705110a4600b81699eda398415b8d4a826b099c9629300824b144c6158d7480fb01f409293f700ce431c144412580fa001c07881350d721aec03385a9218e54f4143909505123d4c00d929b224e1b4cac1825d01be1314092853b0e350496092831714f504d600f8de70d6e1a4403e8067003e431ca9e8287212a4a6c893825d1ad60ae415b8d1918721ffc6a7407d803e02ec078807d01b2034c09a8169023614f4ab688430a26053435d870b030f061c7378e39054634320b4c13500fa037c06992cd0b1e007c12280bb01e20a441c0816911ca0d0482b85130aaa18d439886550d762bf40e9891103760c5a148c0f1003e04d403e80df01a64b342c782910a26193c35d822111761c2ca01883916090ae66608f770ffe3a820c3c1871e5a0a7c6a94221803e0882148c01f00fa037c0668007071a300437584c9279e08866b581cd9b520a846f2419f9e2e39141508f44828f1f0c46f9403107104d605d80f1003e01f409a86550c9e037c06992cd019a09140038b8b028e14e42628de6828f034c06c80bb028e431c0cf81cd10861f0a0cfd0c701762e5c06980d901be163c0cf811b22b622f4421814b0aa215f428d887f29d21c3c2dc959b2ad1067e18b86270cca1c6ca0188391a61051e05d838102d242bc1a09057039a1cc42188f19062d04d606f80cd000e4aca092c1ff0176001c2628d1f0a7210345d4407d80fa163c12280f1235e44fc0ae96151f86064c2838519071a067c11083170c4e049438d864f280603c418b862706aa007c12281350d5e09a40f980e5028d04d634886c704be04d2092c0f1235e585411082450b1e05747e18193071a067c18b8627024a145c283801f0c8a02ec35d86ad0e1603ac240826903e606ec2128a3523da15949d580a901f62a3c4cf899d132e20044c6422181e209142c791af02ba58547e18193071a067c00f82210d762442110c0f1048a163c8d7815d2c2a3f0c0c9838d033e1464283801f039b1c8c35c8627069e3d1a0cfc50d000e144c0cf8a6f0f8617a40b88fea833f4fdc28c850d0a0e0c5c97a8feb260215f413494e91c21065e7388d55053e3cba0a3c0f1062e0bcc05d81bb146a47b436d8343133e41c44c141359ef2330c73887ff1d4503e67388f81056e355206ec2b71a6502767138f03055a3b6a03ec0bb026a01f41c582bc80fb04d404e80dd003e03c48ad811b288a163c05d8007071a0e041c38a832c2a22f405b80df01b209742a88171098a065c07c8b050b0e010c031807d028e067c23287050bfa48120cfca5914aa29943fb8a60832f0a2414385b90da614f43374135826a03340ab418785420adc697413581ba027400380f102ba45440c380e51f86018c0888af3161a2c7459689e1139604d20c3c15d00ce027400f800701e2067c1c68187032e13147a9897f12ea3c944b5419f80ce067a06ec52f00ce02ec2be88bd01ba0e1c1c6858f02ba384c060819f800e25d449e896b0ee2269206ec0bb121502760788067013a03720a7c57d0a5a384a06ec00715922bcc59a834301ba2a7c0a7838d166e0eac37087fd14d5053e94789a281bb001c0ae80dc813b3004003815d013a03762f089a2813b019c00383ab223a05742c7801f0176001c8ad96152c26046c29d825d01b2034c421817502960b142a8808f01122e2c3768ba914d6566c232401f803e0272022c1050e85007e022814f0002121415c801f01ba067c06e8657134d007e02280dd003e12140e680df2972265a0e6c045029e000406e801f039a0dbc24f894a839b01140a7800101ba195c4a54045829e000406e801f090a01140e68fa512a5073604e848901ba267204ec0dd02ad011606e814f000e0734000801f090a091407880451312121c033815d133225d40c380df013a09acb0a8387127a1dc44b541cd892626320a7c0dd01e2260a06ec1cd000203742428007029d)) (q (ReplayFast.packedGroup 6 0xadc7b8402b80ba00ac35786ad012900ae015802d048a038403e80672129038616682cb04cd027615b8cf880fb00b404e86d500ba01f407894f901c2048e191838e81c300b404e86cf00ba038435d80f10daa53e403e80670521038602e802d013a1b54a7c86cf00fa007c078806703d90276015802d00ba195403e801f048a02ec0788a35110a04940e9826b0c2e070c30586090376538c18b8bff051654bc29e801b01ea40542a7858b01c21f24a4e8a770e361aec5ca8b61056e2f62015c02d00ba195405d809d02465484367802b0a5e28d42c18b8b0d6e07343db953d0afa07049ef907e839b0174016812300561aec05d865517161b3c2c18a352a42007c1918c0f0c2e182c5ff828b01ea43dc4508b94824700b402e801f039a1aec35682a301e6048c1468bff0646185a091c09d048a01740e686ad003e1aec151802d01e22e3c033812285470a8c6868e6f055e3912151c2a31aa60ab469c42a385560adc7a241ed802e0e3c7b08d49056e3962091d339017603cc01e81230049073604e802d00ba007c12280bb14f6264405480f3007a1abc99c802500ce42cc091c6d509aa425441c80a304d60b6c134410b8176042a04ec02d00ba007c04e86b90d6e00ac054c92f1e8d00ae32a80bb2a421b3c297802a813b00b402e865500fa007c05d820301521aec3568bf11716027445d95210d9e1c2451a81230f6e54f47f09363038200349ef91728247017405d8a35005a0c8c60786172a5e017c0e18bff0516109407a949d0a9e509204ec0f1013a07b41a040a9805a02a402e410b8d061854035942f21921d4a054c65501762e2c391871d0a5e5482046cf211a4d00b6016805d02461aec698402d8152017409186bb0d721abc32a864f00fa091405d80f100ce0234084810b054607fca1e81cd00590a8e35d94590681042e0a0814311a9023603380a900ba048c35d86b90d5e1954327869100fa091405d80f1021600f499c822103920a040468d97188a357c5ac8d9a8503038c13582692afe07341c74221807a4d94486410b8152048c140805d0d761ae435786550c9e02ec11086150ea6042c5d981fe8443019c02e86b900fa0914016805d0d7250f403e80f1037b22c41a0402d81e20e3c00b8e231822323c756802d1de502a6078824500fa017432786550246019c05486bb0d721abc34881bc82171aec35780bb0c2a1d5c3a996010e560424a748b44815305bc35d86b90d5e02ec99c822105460b5425f84af01c6243497d826b04d2042c0a1884301521564171942485ab0a8c35d80bb176e4cf2151c03d0f0605049b24221807a02ec11080bf028207cc133826901c6468420c840d17720e3c16982d523f9088605d81fd2436073400b838f25c5073630a8bb30ea506f64588df71b122e6462a414f977a0a4c5e44123803e379c110801f0e16244204ac01f1bcd01ee0e68c671c2a389c7348e6d01360f2a02ec01f0246017403d8095027f1c543879278812b0174091801f01e20254289813f19863c147bc8e710bd2078401b85d526021ecc7bf881f0f3d025604a807b00ba048c00f82450e6e16340a7818724f206f45c98c671c2a389c734809b079639b43a28838837b007c091805d00f607340a7c70b0e22325204ac05d0246007c07885530abe15642b38feb0bd204fc04a8186827f144c93c40958246159c2a9855f0ab23fac2f4807b05e60174a02807d003e03c493c87030e2e326c04a8141061e0c5462c813187920d0204ac5670aca157c2a980f124ea019c9e6875b06aa04c203dc05d0246007c488405da7ee048c02e95b90c6a18dc03d814f02de138c2c688391402282a03dc05d0e1e1c5409185c480bb001c02e807b062a1ff42d284cc80f7017403d812300fa007c12280f1012a06f409f806705d205bc08681050a5e15f400380bb1c26163445f82a30f3a55fa174c0dd27561c448ea830d05470e3c00b857d28862f544b841bd81e2091400f807d024601ec02e809527ee53a42e24095800e144c37594fb012a099c13588170eb64f3c0db82a30bd64eac801889701f60bcc09881bd157a283a0dec001152206b44e981358ade232a04ac5130b1a0d5404a82f30e161c5c0988fe50afa05bc64d4131826200040d6897b104a3f5c09a827b261e52c209ac00113a504c6507813113710256375858d27ee001c0a780fb02e205bc64d94e90e425744aa18095141e04c44d789b5136245fc4db4131868641b40de4095800206b44e983b50261017603d940527ee048c12280f1012a09ac1348135058a053c09f85130e9616341c481c700be017464c42c585a20c5a09fd3f71326053c38e8dc302e205bc45d8fea826b01ec122809504d209ac091807d01e204d429e813e826b501405d80f1026a17a43e5911705d104fea0280070a261d2c2c6838918b24d042af80e5192104d646f80dd02820b440728c930251025603d93f7024603c409a8095029e0c3c078812327ee04d400382a300fa01ec04a853b029e501400f82450176522c13382eb0a261c0c2c6834107920b14206813f00fe132428d84d70fdd0d064f9800114a10bae0788007054614ec03e8c9505d3019c1c74095800e0a8c9fb8095062e053a04ad3ab27ee50c4289814f01ba1c4437f93f701761e9c9d594310a260374a748eed07aa02520a7c7c310e61c2419c94e8826b) (ReplayFast.packedGroup 6 0x1ef42e5870b0262073471d402981e200ac32b800700ce064c4d0401f80560064226802d001e194432c8657048a02ec0788715003e2e0c3878719121201ec01490db015a1a3c99181c308e2099428d82d31d121712014c0bb005600b400c80f10cae1c5432c8651001e007c5c1807b0e1e1c64122826904ce00a4186862903f23a24094917701be11aa014c019005a003c12280292672050420d890c805302ec015802d003203c432b8715000e1964328800f003e2e0c03d844d0876091401487cf1c6231bc73e8a3f1ccd00a69d18029184e305c6068be7006602ca014c029008e01f465d8ccb18ee06643b687ac808f3b0c7668e81008e066203ec09b044e1e243c287b10f7e2f942d3820880f7113432c8657087618040fa8b890c561da426a83f70836102c5da8b47174a2f5c0ef854480b32f145d282a117c5007e05d8899003a425430a858d0e1e1c6471d90a709ee15843e5813d0bf90066016801f00b204fc01586570876007c12280f100f6144c7388cc31d923c1400c8f7880f7007c6f380bb0056196439b8059005a007c122870b1c7601ea02cc00f01e600b401586510cb2195c00f8245017603c4033857f02de16a485990952a9a16e436a82cd01c2431c41d880f0e2a0c342328340805b003c0158657003e03c4033805912221edc0164019803200da02cc02b0cae019c0078651003e03c422480590a2601f401688de80fb144c45d87b701e90166015844900fa003c0b7857f00ce194432c82450176163430a80a9023222ec38481310e56172c3a3874529d209ac13383b120de041448580590256405208cc0f10056195c32c8651001e019c2bf807d089202a405d86150b1a05bc07d801f005a38ec8538a0b123a1c845c481310a06141c3068747111606ec1a788e0815305bc05d801d0f7a425446f858d0cd61d3c393407d801e00ac0b780670ca2196412280bb00fa22ec3db86fd0e0e02a422480f50b1a00745cb81310e56172c31d94e90bfe180483790f7274209a207ac993028d02a600f800f00ce01f43db891080fb00ac32b8067001e196421d801f048a02ec00380f1005a237446c8a6f1c76429c5c4812500fa170c48b803301663d0c1498f2a80fb001c537858d141605bc098874711bd00b60b785a921661b540168513132204c4054402d8b5216340988de51b720ab46b5400f8056194432c8657003e03c400785130b1a00b438a870710e60a8c03385a901ea02ec30a872b0e8e0ec4144402d817600ac32c865101e2195c00785130c2a163400f802d00ce01f445d8709067253a4a9086cd160a03d604a813080fb15fc289858d10e60a8c39085a90892141c03e8747071207342b5407d90e616a42c6807d0daa15ac04ac15f17a101f605d888b051100b605d802b0cb219440788657001e144c30a82450e161c5c03e8389005a113c22480f504ce0b8404a40f5859a07048538b88812b0e242c680bb04ce1d14344868d1c7615ac167851b02ba566c024402d81e200ac32b800f00fa0c3428983890e161c5c05d86590ca218542c6843b003e09140c382cd059e03841328465158e1354142851b068211e42c383f707a200b203ec0f10056195c00787170e1602ec32c86510a2618542c6843b003e091404a8745158e1a243468e3b09aa0734228813101ea046418c807c81eb098462c94c903e606e40218421004a03d44234131889e40a203ec03108ca04c403e85d517ca1eb43df81d3056e3304781819d1d8d074e68d8c391a42026c103413198ce38547138e63013606743df8fda823303c40158657001e144c2c680bb0cb2025456384d50e8a1c2c71d81cd08a21a3434487170ca2185421d801f048a0a1c7a9857f002a146c2b583f508920fdc232802d805a319c70a8e691cde398c04d85d1077500b62a2802d1a99025601580f10cae003c38587170176196432885130c2a163400f8245000e1bc404a826704d21d1c1c68049023204c40c3847301c631fa098c57f039a05d208cc0bb0232183428d8b891ea647b208cc50909aa18345c44095805615fc04a856302e9025601580f10cae003c28986f10afe1c5c38580bb0cb2194430a858d012a145c305805f1712172c0f991ed0eb6073412e88750ad6114442384490841025601580f10afe195c00787170e1602ec32c86510a2618542c6801f0a363d4c8538187171211340dd88d1164a04640ba804302c24c8203ecf77056e353a02eceab0005003e01586510cb2195c12280bb00ba11342278449001e34c403e8a7b012a16e426a86d50262240c0e6c32b2505070e1318b9a82630b3400e82cb1e610256015805d089e113432c80f1048a195c0078d3100fa13b453d80bb17122214303809504c9048e28d84d70b0d025634585fb0c0e180c00390db0a72132c06680e3009101f63678038809307fc098400f80560174227844d0cb2195c078804901ba00e436586cd0ea6003a024c02b00ba1124227844d048a03c402485b909aa1b5436786d30ea629ec070807d04ce09ac0b48059291607cc021809513f215aa04ac0f100ce284203ec1230b1e4da2024c02b00ba1124227844d0cb2091405d8b89007229ec070888505120494133832b065a1824024871a80bb00ac3288659003e091405d92fd1ce22f6c6aa82b7053e3e04797952122ba1b3c1938b89110a18143058266805b))) (q (q (ReplayFast.packedGroup 6 0xd0c217894086cf008c03290af12a50196011834d0002260a011c34300ca25dc011815b273a25b21b2c307133d008e011806512d9008e4a9897706ca1dc44a080230ef10d964bb911b10d2425c43287d506864e742a4854306ca09fc373872902ae02ec00783670236456cb0a80d901a6210c83d82f3058e13cc42f8485074a4bbc97989a7131a1894263436781e225dc3b88913126901964bb80650002254c032835b0e52055c1b3899f150a553c4a04367a57e03ec0848443128101964c1815712ee0dc44a989310612055c1b8895306ce03c405d8d050a5e2504293907502260ea49f785d30ae22584242899700ca4a1ca7343a98606069c72183a91c9d110e1a18e1c87170c0c1c542698c7e1b02015c8b50c7203c421f862d069a105c37c865f186617ac53a802b074e0eb413486410196002c00d81711fa64b6c189810e84d3068c078942f062216b2015c8b5087e0d3407886390cbe29d433186f9082e18b40158a0b10e609a441c937d0c8108c61188b56887f0bac078413f806a04fa118cb5104622d3221ecd6d039222c40eb82211ab6094c075443998a631041508c4684c7098c015434f871e005c84a834f13ed10d638c851b059e3d4a219c767044910b67c6851702ba15fc21691710e8a110a213c8430a7a01ca06ad29b01aa109a218c6390cb910a67aa808a884b30542b542bb82e6433c01e8458807700ec0f282ba8847370c5c1439387263bc21d1c35f07461f843f49067212e49b48314305860a204a20fc2fd21ad10662be8bf2873b38bc2b2875d0d021afc23d8b1b0739102e25f9054880315c4ac6416782ce449c5bf43f582260d841d190e50fc21f942a590672172578c2c241d38e5a074a02ec23300b90aee34c82ba87e3192455e43ef9fb219d21f5c57f0b650f961c28852868f02ec1a341bb8c3a06ea1ecc5b5001d0c7e36a831e85ab068c16a40d781ae10d21eacd8504910f46601800e879f30a4007407780ee01b422c8178834b069436783b6819f2cec46b902f02363e345e682cb02e60c8c06743cb828244621ddc1a117650ec605d86f2874307e460f439d8ea22ec21c8c5110ebd0e2e24786e486df0e5478242398472262a19cc555189d0cd605d815d2b5249d45d3417781f605da196c1d118110cae32b8454863f0cd432042eb85d615ec11b8f9685d715ec6c7823d1abd0ba62f1865e85cf267c41189a285c72a8417c89e485c354144e682f509390b6e28294cc85af04044a042d58bf62f3a148c345063d0a36377891c850311bc21c426b84b603aa133c2f30d761adc075825305ce07f41a7416d86623052026c2671ac1000e21f80030f121e340b6877d009909a613482ad05262f02134cba1052e2e1a131c26704c635cc133c2ad052636ba131c2971ac109866e38c4b047a35aa12fcda51ace0a7c67b424597222eec1498bc6844f1fc479f42099ffa498cae042078dba301a0f6cb6716e20a4c5b6416582ca37020e9c58d1f7247520e1c1c30d3a1a847c341c39efa1a5c7bf41bb861a35620dcc31512390676a2987568313049c7a941478daa1cd2092ce61024a3d9a0a2c71d220e1c6a09fc43d0c2504ae6d382931b6d04a648692fb10ad049674e87ff196d017621e805d033102fe05f89448233153c28d40f5a66e2f92070ce311a4e0adc78840cb83124d5c67d407d80fa4d3a05fc00112b102ce2d48bc300fb2e8c1508be080f7130c06580e480ab578402a805121ed011e29e902e805b16a4505402b9b7e20346d04029820e210cad28b5e803f1b4c8594019927e4582007c0f1005600b400c844d001e00a40a0803d00f6043c05984d900ce02fc00f84490ca2196421d82450176242436d8b8900fa500c41c8bb5174a2f740238bd680fb02fc0a0803d0176163403e942d172e4ce418b918d004a0a04376912281671c2c484407b801e05bc0168029017e050401580190892113c32c8657048a03c400a80ef00f6144c38b88090b1a01f42068839231e1d1c071826a80f7003c082802d005202fc0a0801f0056006422486510cb202ec078807b0c2a01f43a9942d0e56172c18b94e903e631e203dc0f300ce1714a018b7d1071011e0f087f4805300b40078047028a00a400f802b00321124227844d0ca2195c12280bb000e03c403d80670206041c45e953f08fe02cc5c484d501c2132c211850f10721caca018513057103860838103248e1fbc61d8842816702ec003954509960fbc3f791d080f700b41878047803e03c4023807b287a02a203dc00f02de019c00f8019005a00ac32b80bb01e20c5c84a81ff03762e2403d90a70a260ae47088fc304ba3e3203dc4d50e161b345be8130808f007c4584029803e0064016800f0056194432c8657017603c4014807d0a2601ec18b80b30792097c30382cd05ae203c5c480470e221712059c02d01e200a403d831701e202a6863834080f7007c014807b079200b4007813d028a03c401586570cb21944007801900fa144c00f844d087602ec5c1871b1176026c347860521b6146c26c8ba50fea2f5a04dc58b28b901f622480bb0b1a2b1c34485cb09aa20e203dc02d001e04f40a280190056194432c86570176181c5c484d5008e1a3c2c68615061e3162023c4d50b1611c4374851a8053007ca1e81ff04be181c13080bb00562e2426a8019005a196401480bb0b1a) (ReplayFast.packedGroup 6 0x476c8158adb15da294454982f706d2045c37387d3155a058c8a58ae30ce645fc51b90f31e7909160038af3004e1d7408e8983048a124424c8aeb11e62b6a122c243130640ac54991db14a20bdc05d824115da08ec507800715e60d0c91788251fae1f443ec8245155a0d8c13f941106360b0c05b8205035e569a122c0bb13060904576800715e648bc415884f0486476c528875d023a1bac033816304e2452c57194fd275d090e01382430eba04744c1800715e604245768107020603ec05d824515c645fc56d808508fd0916a34800715e60424576856f020e040c07d80bb15b6164c4138fad24d61b64803814108fd090e003810915da03ec11d802715f2283c579924110462a4c36c822a847702ec29e80cf130508d6293829084570c3c14641dd95561dc457b41d993ea27a20ead4ed0a86139a0cfc7b702c9060613586c4829b16342c78a11071e0912085c067004e0a242d885bf021502be2be8b4f0a622174a5640278e0e1c540138262809b001c45794c7015e0a9c02682930b8502be00394c7033d009e383802701e20eb41a68351015e198c2d48235029a42cc36a883904560ab443d414d89120764157823b1a0102be013835114a500c62f3883c804f009c38a8707006202bc3f980f31f4650c2057c0af00ce1c5438390950fe500c638a80af004e1d343a280310e0e1fca018c0670b52003c2c6909502e2426c1ea83a504b609541f7803d03f6039401840c986060bfc4e940af804e1de4194832309ba221c1ea40278302009c19483d4804f111423980070ef21dac38a86270d7a1894057820f004d02be3bc80f3212a083405781dd08f102be057890d0126032407540af81da127c018c463017d009e003876b0c4e1c54389870708e6009c7a9814d069d009e23c818108e6001c3b587790e0e1c4c38087150c4e1af4358861f0c4a02bc10682a32c3202ec30c83b704fa0a140ee8243004e40cc018848f0556128a013c2a301762bfc074802704a60aac2518dfd03aa387a155c34306060bfc4e789d50fba26b2121c24314c6123452b41dd817621147cf40af854658643bc84f907b611e401880d1091e128c15682ab1a4a33346ab8c3d03ba02ba251c4a31e9632947a685db0c95128e2ef82b70ff234f43258c34891f00c4251848f18be392c72485d70c95128e6368e7b1cee39942ec864a891f00c41578c311a16344468985dd0c95122615b888c88e7111419481892b0611e2222c18107a90e967e8824880d738ec0354351875a1adc112419f800e1334153819e86230b2c99443098a5e02ec26893892c320434082847f0f3a3d540758a8f08b2104410680d72992130a120c57d15e24e5ca288c43121d08be239840d098900662b7851f0032274a114c8210452090411741918176001c0ae80df0322248c2658c6b099108a66338cbf0452320a132c01b04ca15542b4817884cb0994318419d8bd218542c68c0318ae0e0c0ce42658e1620b412c91d48457191c3c941c3899a12220c1c595224d014e0e18f0d1e1e1a54782401b852a0e9c385870f0dfe54b41888309045602ec029801b018643b40c184a10c59014e14a834d061202ec07883a700a62a3c1dc8219049d014e027805304ca1114136422b807a03c404593ff0456014c132826d069a1112184c2950e160c2431680f102e20e944768350874b157ca9a88bb29790d460b7817101e2123c4414309852a0e9c37f870b246e0c44387830907920d441d2416d910205b412d81310d8d0d46078947b01ca030c015834d07aa11143604309852a0e9c37f870b246e0c24188870f01760d4425484a3002a11fc1d244a98012128e5a088b70d8e00ac25c83a486a30d4414a449f88da094c07283a98752114a14ac2950e1e1c2c00783d5093e096c1298c551bde35d41b687ff1b05127e6cf8c551bde35d466a803700662cfa20bd0c7117a0c5a14ac16f02e21c3c3858711000e02ec36c80fb0ef2087426d88ed0662105c45d829502621b1c12d867f281a20bc17342958bd231f414a86de891f17a462d4489854e379a1c5c84b05e1093e1ea88a5001d085e572838b15a9076e05d86db0dba0c9c1f983b6839f073c72f829d1c6d073e15982991e4d01ce18f856a80bf4c6c29b95710af2001c2c480bb00e60c5418787150e0612245e98927002e0e3c0bc81730ac605840af8107027a2e3428d805f12c2073c0ed4073aae215e47e280bb042e4c6c29b80070b124b5c0bc88cf02e6093c2b1816100e648a401486ef0e02007c541848f152e2ae44718ada891f005c2478dd30c2229c44f98a3d213e291a247ca511526184417b8dba8913001c82044878e06473a1c2c17327662a3a02bc72f070a3e6402b819288fb001c5404479804626a2238c95b0926257a196c38328150856034894083cf1414281913c80d7068c10a806a836b33a47ae81b51d31073e0f38e9b039e308a0f3c1e70659076e72d8e0103b62ff2235c77b08d511be194877888d7024c2548bf0876715bc1d9445f8a5e4e4c22ac71b21821c72229c0231309113e0118954888702ec5c1830f02890ea6011800112a90e960118962845f38541178c6686e30d64ab7436792ae24ca11ecadb046f0d1455c4231868a27420abc23116ae08dc11e8b8080cb158c7aa84588047055c011905700ca254a0abc023069a25b44c1815706ce)) (q (ReplayFast.packedGroup 6 0x14fc3b586ad0d761de4452833102e2058c013806b046635b45b280c11ad501ae33880490ef22294198832902e214fc0b18b490872035438580e680931de445283310a7e18e419481710176012413188bb033901262c68779114a0cc4194853f02c602ec013801b087201ac6ce82330bd635b45b28d690dd61d74a7d903104b604c4667878b1ad500ee05d803b0b1a012405f872f01fe134409a800f02c605c44528fe901aa06749c441358a7e019a07fc0bf00b6008c024803b004e0d044588c8d11a221dc05e40bf804600ec05f875d026d02fe0248779001e016c011803b0b1a02ec01380070d220db43a480ff09a214bc0868b5d061210a445880be81ff016c01180ff019303241a040ff80460d0402d802301fe001c1a18a0f2aea1fa484b8a291f1e28aa07fc00113a6028c576404980761d74024407f81ee3bb2024c04900fe003c124820d18c200ec0118027191a0a3c3f98bd101fe54f4006836d071209541f740ff93e20004527404980fe003c1248c610076008c02d80270e16234438187170eba04dc2c693ab01960db4a2d85a9059e0b34344825b0a36025407f834108ca44a4024409581ca566c075407f80761de40b1879902ea14fc2bf9030807701fc3bc8095007604ae14781218652229201dc07f012a1de40b180070ed6009c0b8853f114a1aec35683310652098c0f6891111760f6406a843b01ce365c6c68d5f1b2600ec6cd40e78a7e1de4452832903da098c1ec843b000e1dac35d89110d5a009c07381a9046604ac626861318a1039e003876b0a7e1de44528329064a016c6b1839704ce114a060cd7101aa04fc6b4409580460d0403f81a7000e1c5c381805b11a21c2c3b58027012a03046af8d6d16ce2d940eb8f551ab60b34065843d1149030601388b0812b069c6af826f08a501fe03f847880e716a4039407f801e001c3b5802300b6009c04a80c12286092403f86c3044206f2060c00f000e1dac011805b004e092403f86c306823234458870b11a2038c06582cb2925025603380c12c323bb438580948183001c29784d10ed61a44011805b0176009c082810d0f3a11fc25080eb121a061435a86430dde3d545b48b7916ce1ffc5a540a38202000409a81ac813b379404e8d6a80af07fc1178ba88047431c051802315f2016c01189d300ae361c05d83811215015e0038af3152629fc57640238242028c02b805b004603040a580e713bd052e00389e3068641c41aa928f128103060038b371546030453f8b32818303044d440238296001c0c383ab2282008a0c3c343085e008c0608a9d150a4504546414b800e0d0c4f089cd06be41c407389dc8243016c86382e081cf03044a040d588a2151a067c00f0491028e3ae8057800e1dac02b838d032502064f28b3520da2bd202bc0070ed6230c073818d000e1dac02d80bb004e02042b28c25001e015c05184cb099a03549578041270d028e0c681210176001c05192a3019e035426493ab079a043a067c0412755028e00785650176001c20893870992035401e93aa80af001c3b580810e8a039c612800f0e5e015c093805b004e260c6f08ddf1bc61a4c4f280cf1669020602b80e7031a062c09081270a2e143428380070ed61bac2c7805b0176009c3ad808100ce06240a5858f08ea132c94a857f255e15ac0518447115200f447b414b9246001c3b586eb0eb6003c1f584771072061c3858b0481031bac3ad877904b634747fe8721062e020423a814a810302ec0038bf70296064404084ca82971de41f28c7d0451015e073818d0316048428b8507000e1dac375805b01761214461818f0eb6052c1e381b90afe1de412d805707ca31f41f5414b890a02ec0138007085a0354153814b259d06e60078485031602ec00383c70afe0fac22b80a316a9063e24280070ed615943a28c2508f6003c1ff83c68297020489b4123a0722bb2073c0072b461daa06cc30112da08d44bb40cf86022b2c11a8aa080b7016c11d407f8d6a09aa02dc001004e001c06c807f00b61dac50686eb019e28ac2b780e723b640ac4f98123245e164c2488a1911e62892091c275000227fc0038a2b068620c441587eb109e224c1aa83f100ce058c8fd914b0cce287c2e48cc481cf00044a940cf81f6000400383431456033c50c80e729ba08aa073c001000e28ac2b7851f0dd60d0c4ff8953010a23cc1208a25062a12444f9922f04ea209c418882b1f5a1fac42784df11260f0c1aa83f1084247ec03384b50cce172435340cf945615bc3758593104e20c47d687eb24d61b6411581b913fe27cc13a818f1126199c1aa84dd07e1016e00080d909b201fc29e80bb000e1d74067812301f605c40818107089e28ac50c917f143e12e478491e3108a210c2af855901ce121c02d8b5e824700042278001000e0d0c8ed902b024628cc5158a1913e627fc50f851f0ade0d7c3738493146e4a941cd8830824715fc8a5856702c6532a067c75d000201fc94e844e80ff048c05d853d019e42bc03f4123800e28c206cc00101b228a49c981090afa1c2c1a3895281b314f405d80cf06c901feb0a811b22b6163c29e80bb004e001c3bc800f01a6131c06c80df1086011c0a592af0e061314117807f0245090604291ef21c651a409e92a30e4a401a11dc983048a2be4003876b048608ec5078af30176009c1a188330482) (ReplayFast.packedGroup 6 0x8941a6857f0c72008c3b1802d117623b4052402d8a7e0d34015857f0c72008c01688ed065d02ce01183290b89023e2c18b8325a20eda045c02311be29ec19490948103008c64f8c6f053e30fa033c8b30f850146018806701e2008c0288081212a0c5c0b2408180a2023c018802301161c3c0408415271220dc2e2408180a2022c047870f07ee003c01180811bea31546ba85c51bba0b3422093a30a89022e377853900ce008c04540818dde14e403380230102022e0cf871e8103014404784090dde019c011870f016602045be84348103008c028808f0e1e1712028c0310c52022c01180510e3a304c04080bd821e02f402088f68103008c314805119b2019c9089095001a003c078802301020922028c08f02e205bc067808700a1033e04583b9004614e407880bb01a9023e045853901e202ec01180cf0772023c06ac0d5052a1c8a06ac515170617b447b40cf8062008c22a408f801e008c018808b211a00f4087883702e214e403383b9011e24dc46a87231326213487f92850bda2412047c0f10529022e0788023000624dc14a8cd880ab008c3e1952114f501460ba803101e2008c5be805128de000c375805480a303c401181750a72014439182950e3501460338023006203c45be80512422425401e800f0dd6000c087807d0dfe0f54040c1830571014601e803101e2022c049908d00a20fb437580038176008c018877f0a5e15f4033808100060a241c7858f01aa0c5c0678251041a083c0ff885d16aa023cb0c916903b6009206ac0810006019c1c7858f004614bc00780bb0e461c748cd85190dba0c9c10783d4811f02ec26740038a5e008c00140818a5e008c04080038dde1c6c86380028103008c00780811ed23d9c047869f1ded023e0338031000e0d0c09e8b3505c6279455081dd085e08d4566408180ce00ee05d8017002200ec040896712dd0206549803b8176005c008898306be0d5c4bc4003827a019c2978031001e008c0038343027e00ec0e480b5002e3da47b38ef70b9e1a7c65b8003010100ee09f8067006200eca9e8317002e023a01dc0230a5e1bbc391801b0dba00ec06a413f80ce14bc011838f0dde1c8c16582951a6104f6011877f001e02ec103800f00461b0436480670afa14bc3bf84d101761c6cb0c851102de3ee4317873510aa22e41d28280826b550478686930d3e3c3a06ec2cb01b904ae2b2943a8243164458940a58432500c33180a4821740fc02f40ff8eca001c48c40e78d9e23fa05cc269049902be0b9907d02f1029e2d885b90c55022601184d10a5e117c2099388809314bc8474031814e008c0449409023e0c3c88b86ef0062012429e80bb1f3e02bc61b8415007e1e3c9e980b8811300c405380892a79029e05380d5804634c204dc0230f4e05d4776855121ba026cace40cb8046136a053c031003601f2047c023044d01f60118164806300c4011831318ca1ba4644855b04c500c60188067004601f401185c481130484033407d86520872018c0231912012429e8779001e00c403e828911e216a47a982870b6216e42df86e9002a003422180a72a7e023c63d80890b1e0e82047c08f0f4e0f540c084af10fd029e024853d0b1a042c28d92f70c5501f6018802301b900c6011892b11be05c4011892b1912012405d8031028a1bac45e898680631c14053813d02de05c4011892b0ef2003c64480490a7a02ec003807d00b217f420b80891686429c0e98031076e1884a6384cd054e49e2053c141020e040c05d847e8113008c644838f002e0ae44958168809b077c0e58c088093008c18a804914f6008c02483150a7a0c2c10487c280930c5405d802302e2040c0838109084e0134aed91cf0f7243f48f3959107c2008c00383b907a2480402481c2809b02ec18a84270212040c0b78171004614f40038083011201348f3910d0e3e40cc31195352a420ee436f83d10d9a0f5490088af014e0a9c2b5814f0f0d013637486ef0516144428580890106008c18a80bb009a15ac053843708460f52026c6e90176032c31392f90dfa272431a804c81971bac37480230e3a53a4426821307a9030630d8cd8813b20b42aa86eb0f762ddc160407f8cc6109203dc023087d01ae7c789a28047008c1d684331106008a02dc6db2c31012605d800700f603b201dc07f2a41009e29794ee804700ec01180270092003c035805b0e160c34033909501ce092421c8d9d1d1e005c3ae813706da096c12a809d1ada35bc6ad8ccf0b9e1a7c7fd409d81820a846f68df3013a3602060cdab1b5a35e404ec69f0ffd016e013805b007601240358023040600f404e8067001e092490d87b703fa039c971825501aa005a05fc6db0dba2a3c10883b6813b019c131909511d2499a035c049017e4eac3d38027007601ac03380c10b52032c0078023000e1c0c3858717061a227c7a981cd0b72039c28d81750afe03fc00b875d0eb6096c3468095078e132404e40ff99ee0adc6ec40e78046009c1c7874d01ab1d741b6813681970124033806b0092003c6b7803b004e310406080cb050e54f414481cd2c3200342d8817507c615fca9c8a691ad1032e186803a81831fcc90d953c817f0124067406b80d60a3a024c049017e01ac0908778817f04ac3bc406b8e16032a024c779114a0ca40248d9d1abe362c38582931b19012633880070092)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c568854d15bd008e238895c803b00046e4401b92a625dc8d1896c8033000411c400f85ae267a003c03d0091000e1fe8eca8003093c015820b00060004003800f003228ac4ff8a0905ea08d40184019801e000c0168023000e456c00c83ab153e2b2496a8357133500660018019001e00b494780d88033000c007802d22b6008c94b89cd13a20d5c79489411ea6560a007c003000200b400d8023000e0d0c00c800f166a28bc565915b024e06544f2825b06024fec27e8b38801f431c0018001000e28ac504800f145200745198a85006300c44dc401d8dee00b401187550e564fec0018001001e28a400e8007145600ac078834304aa078c17782f3220209d444f8340801f007400180011412003c1ad803b1465003e0038003000228ac016802b001e02ec01183431dee3da4350895320da2ca44dc403b8afa00b405d80230dee1eec3de401d8006000450480071456006401183430222047c4dc85270602165c27e8829146619e485c85550ad2411200cc003000200b400d802b001e02ec0118007218e28ac5048a2f0ae215bc50f8a29003228cc37b875507820f5c00e40198a82150c015800f040a008c1a1835b1dee3da419086970fb6218caee401181320232001c03b003200b400d802b01e202ec011800315262bd4008882d0eb2096c3a08a0f008a044c09181f10db2030412a8b9d05e60c341a080a3042d004601580f1003600c40018af500322a4c01d802d001e008c008809b04b609544e9802300a20bcc37780550e361b6409140558686141c16d819504fa283c0518aa90fba2bba028c6ef08b5004601580f10032000c549802300220c34311805502ca3f742074011805603c4018800300460044028914314a22434a2c40118006008c0088a7b0bca0152008c02b01e2006454990c7005a008c38789fb02d1000e016801b005603c405d80590006016c008898280b701cc2be852f0f5600ac05d8023041e094c5c180812c32016c38782df00cd020626880bb0046043408287ef0f3a0202039c57d0a5e1eac01580bb0046001c039820f011209b42fd82d5101e1b6c2c58b83061102262be852f0f5602ec0118601076e1dbc02d81f500a2029a02cc57d005a008c37587590f762c2a00cc019007700ac0a84019857e00b401580f1004601146c38aad15f24b54022812d005603c401d801b15ea003c011827f1da63ccc35080188077011401d802b01e22bb201dc02d0176008c02c82f9025a0afc016801b0056003c07880230006077401d8ef71ed23cfc34b83171ed607e412d8dbc80b302745ae8758808b00c401580f113a500b601580f1006201644e9802b01e200b402c8aed005603c4022805915260be40518a0f1b0e0e3457c405986aa00b4018804500b207dc4e68343060241c454e4059800200b4018800700b202240548ac3144e1dc41c68b2e81530d54018805901120d0c3cd4089800e278202cc2f506aa0d0c8388355005a016401889dc80b30bd41a1823520e22b12022c02d003600ac00780f100460164022808900aa179412c8387013604da044c05900460b2c6984059806200b4015805122860164168830d121a2104863802b01e20d0202cc02302ca00ac0288031005a006c0118fdd216620dc38e94ab014d011601180dd14f500b60228259004650b4015820f01e200c429786eb23aa15a4395828909ee15f4011802d02e90116015820d0afa01640ae8175017604340224059817600ac107857d01e2000c29787ab1706006c128825904ae083426880230c86016480d876f076e17fc0448fdd11360b72044c01b005603c405d80b1021a11f202cc02b01e2008c3878311061a0b4c02c8088813704d47c28f830d2e3c1a046c03301e9022e59e86c081032df484c4073805603c41d4404b99da3c44752804b0361006e04090c70116006c011808100e60b342e2408b8036008c0408c69005603c404540818062006c03986910056003c078802329be1b04945825904b609546cc819500fb005c092401b80e600ac0078023003601f4360928b0d92096412d80812a7a064c01580f1002e097a040c7110dfe095412c802b01e2008c05a808105e2049c045c341004613a2040c0230e2202d437f825504b6006c01580f101ee45748a8834101360f2203ec70f00e700ac107808100fa01cc015800f00461b0412d8255015607f401580f103260d02040c02b001e03c401180810d82095405581fd0152022a040c0730056083c07880bb0046189c312861f00622e0c38f90fd2036022c9ed8253037e06541a08055121a3062039c02b001e008c12c82510d82189c0408073070e022a039c02b006203c4011834100e61d82040c02b041e003c01182590d8201f630f80bb0c320edc367807c80e703240f48e4e805b006c0b2402b805a01cc0158fdd00460a540b24073805a00ac01180730166020406586391102403c1e788bb066204c404687c3032e08cc387802d0056403c19888bb110218e41e784510046399c098819b07a205b4739878b19b5020604080b3805611ba039c02311d900b601580b30ef100ae067853f069a00b4440802b0afe05d400d8663004623b403985c4819f14fc1a6802d110200ac2bf817500360e9c01180bb0f7a29d42e2402d8a7e00ac05d8023044a194c1bb802d0a7e0d3431c831f2806098a016c53f0056) (ReplayFast.packedGroup 6 0x82c106805702ba2e7c0ca803d1ea634c202bc07b0d2201f201dc03b03fd010e005862703fa00ee12a80808017189c05d86c10076370c021800b01fe02e42d040438cda370c31380bb0a7a12cc8f388d50dd230dc326930a801700ec05d86270d82466c6e1800b0efe023c31c80808017189c36086c7007602ec9058dc30cda199401594e914ee23541dc86e90a02141c00580430406121457480e30246059c02b820b03d1015e03d934d002e0e3c0c4815b0481010e313920b0d8229dc02180568017002c32f40578406470c14740439b8614e446a403b8c4e1b04186804300761c4405d850325a2011451a80570aaa47b404e909502210276022818a80af067c03d86270d8200ac363830d008600ec2808711008a193c63a8057095e07b400b838f013a073c0a384f480af189c36086c7061a0c54021803b0a7214bc29a87110a064b440228c75017628d42628057010101fe73f814f056a345a02bc11128de42540ff91ed04a652d2005c57f0892194c00588a5175e3072021c0bb008a2e2a01dc6270d821c6c97a80a50076199403f94e90b72010c02b80c701be120c28b8fc2818f015c063904701761b1c63a808104a207fcacd8ba900f2347c26240c781a608347d540578aa607b2021c6270e361b0497a80a5208e00ec05d807f0cca31d40ae86d90d8e4a3c086820d00ae0de406f9203173e09b40f9804301f60b9a045c08b28d9015e9479047098a11b468f805704d900ee313803b0d81029605286270d8200ec38d40a580f60c34015810d0416005c1c78dda81233d542ae812280ff189c360864f25ea02ec2be877f076e023c1f9821680571bac3ae802b00fe189c38d872329f209949d5407f80f6024403f88c5062d01fe048802b0eba1bac05d80a5168a1c6c5a186810c3e1aac03f8b76814b02443ae870f0d064d54360872b29d204249d54091817600ac8ef8683167901fe1d8833307a900ae015807f014a1d74039407f812201fc29c853d0a5e572c0638667163a2c344f08b2d2bea2c9a063c07f005614e429e852f0eba572c47c946d163a2c344f08b2d078a04040b695fb0269024603f802b0eba572c717872f28da01ca03fcc01005614e429e852f0a3a13fc3ae858d29f215542b4872f0e5601fc04840a5869207d203fc07f03e902461da808b0b2e20944138fd71f5a02440528a1f157642444ec407f843a002c03f40a5876a4eac0f880fb216605b427080a52866401414b87a081230ed42cb88251fae277451490911589022e1a28ac500f608f41a28225157500ae3ae80c700f614e429e852f0eba572c05d802b298200b402a809100f6274c5798aed15d604048bf848d15c612e4054405580f6260a016c07b15b500ae3ae802b005a022c32b8054811701ec05d802b005a0e7429c95cb0ef6090a015c07b2b9614e405d809103ea022c32a864f048a1abc0158242848b01ec05d875d0eae14f42819355167a19ac5dc83bb0589022e3ae80bb0d06022a016c0bb0d6614e4281875d0dd6572c12286550cae507c357864f0eae172c5dc856504ba00b2122c75d2515090e03d85390a5e07c43ae80a91ee608f412083c515c5090603d8aec81732e2c05c8b82847f13542dc8965079107ae0f580ea847701ec18b423992da21b44d44233868a2b140808230845f0d144bb41df869215f45f9811302be58647f081df1c6508b603d8a5082b701ec0ad8aac801702ec009800b24ea05e2115d10d228902f607780bc82b701ec4e98af3141e056c29042298aaa15a4091422781f60442112c673056a45fa078cabf086101ee03d80f0843f16bc2db40f1808a03c210cc03b0031000600083fa81cf000407340b9800202e210bc001070902be00080ae836b00040da4211800223d2104c0010659081e00082ba840b00044c541f7800241020fac001181507c6000942083db00049634077800201da0f4c0010671078e00082ea83bf000411641dd8002101a0bec00102f9076e000833a83b3000422541d780020aa20e9c0010e750736000859a813f000404f41c380020d2a0dfc001107d06f60008c8a837300042ba41b180020f2a0d6c001067906a6000824a834f0004172419f80024b5a0cec00111b5066e00087ec832f0004496419380023be20c8c0012abd063e0008d3e831b000411f418b800240820c4c0010731061e00090ce830b000493d4183800226ea0c0c001200105ee0008d0e82f300042e04175800231ca0b9c0011bfd05c60008e9682df0004654416d80023d5a0b4c0011dcd05960008dc482af000465741518002372a0a7c0011cad052e0008d64827f00045d5413d80022eb209bc0011dc904d60008d46826300045b94123800205e2089c00102f504460008172821b0004123410580023a1207bc0011dd103d60008caa81bb000462440d580023372067c0011b1d032e0008bec819300046d940c1800230b205ac001067d02ce0008cde8163000465840a980023d6a053c001184102960008f2281470004777409d80023d4204dc8c914920762044c0011b8d0206000863080e700046e74067800234b202dc001043e18e417480011232195a02cc00111f63bac0e58e5080ab1a0c36240518bca0692024c00104c1011600089188077000431886390bd2197c2bf8c031232055c5a9875d014a00c60008372805b1abca9184c48057)) (q (ReplayFast.packedGroup 6 0x42c02a817f06c201044d189770806006c1a2839f061e1bbc08f87dd05fe09f49a68960808315f44a081090081052e2998020822b045441288290fa242e4163829b1389051e85c95f717f1051617e823480f7096c040401780f6005a09bc07b13f5026e03d809a826b01ec24e413180f63dba094c07b1525049603d8aa6822701ec554410580f62baa080c07b15e903fe03d8af281f301ec57140e980f6274a073c07b150d038603d8aa481bf01ec3b540dd80f62be2069c07b1405033e03d8a0e818f01ec1c740b980f62aba058c07b1559029e2ab85630aba15a400c808102c6315a02dc6b700b5029607d80a522fe267c4ee88d7145102964cb89d911ae287a051c215004102760428020812b153c091408f9bde379c1fc8ddc8117125c9d78c05080100b69f88018804300840168b0e804300840158b1080eb107c8ba402d931a01d40168a1880eb230c045405f868a5602016c05f152e00b4047859101161a443758075006253ec07e951b0cce09cc58387e71c122c0203ac08f005a263404a80bb02fa0efc03a8889161101d6047802d148201d4559409593ae023c01682fd06ba089c13d408f8116572c586408b80422c4202fc02100be2c42033c3590ba5017eae5805f21362864016806721262ae2033c02d161a1bdc1bf892916120176268857d00b9017e47e89d72ae22c344c6817d1612015e18781d28043017c01680212372015a010c02d00be0084493805e80c30554525405f80f600b455c835b0e52019c02f89d700c208dc8498e1702ee2862033c07b047a01ec03387370ed601ca033c02d046e00340394057961a015c0454061860200b202ec1630062546c0d6402180f61cdc586876b00ba2a5c01080611431008602e8a9702fe019c01089d680bb023c02e8a18811f0d7c37390af13ae1f5c24282bd1319022e54b805d143245044c6405d82c605fc8c8805d104a3e3c8378b0880af022c187805681172c344eb806100cf019c2be8301143201fe1b0893b04f60d2403ec0fb17e5019e50c89291611018681d898c80bb28647ce89d680af0dec0c4404d869204da025c36f1ec5010e03b8f9e8083058c089403b85fa0e8a01cc1170a4e0bf49a1402380b204140f081728003002c85982cb0b7e000410d86ad0031000685985b90b620b3c079830d061e002c38b870b0e2a0bcc37780fb0eca00ac05d81f5005e01340118025151e00f402083c929ae29c4116808b000229545208133137d008e05d800922864b6c1ef83d300c22a540118130805f002c35d8018804701541a28a4715822b2433d8aba801b052c067801901ba1adc356801d02a217540f0803725521e7a005c04500f6002c05d80390032195c5c5864f0caa010c0068539176e1c6c0118317007634c4392842112d21abc03d802f00ce260a017c18d17ea33546f78ddd1bee00bc6cf403b8d9e06941668994804702ec00c8b8b0086003401c864f176e195432b8691004614e438d95351a6206948ae85f10dda2f745d288ab168d008e29c871b01763b7c0818107009a3fe2006c0430032195432780bb1716195c01c800b0096003433f86af0b0606942d1803b0a7a445c076823f004639c405482991e5d00ee32b86af0d0a020412d825901d200ea006c00b0072006432b8043001a1dfc040820b237201cc458808b0459003600c86550176012c0218b8b0cae002c51a86df0a5e1c8c02b831d037a062c0068fe11a61015e03d80bb26c630dc18b81c10c1a0fcc547804d841a0202025c0430032195405d8b8b0016012c2c180571469012e03d802b001602ec01c80190cae2e2c021871b0a6a0b040a2853d0e3a1a4403d82830b8a0b2c16693a314e208b4092808b01360d6c053928f06cd010e00c86550cae02ec3128619146a010c29786db1fca422496d404380f6006435c85a30176186451a86250cae00e4005815300861c3c02583170506171416693a3045a022c051816d029e02c402e80a88097010c387871900321ae430c86250cae00e4005802b01da171413e830f05e6012c857823912a5012e03d85c50b460a1c495801511ce03e403f80e1038e005c1c7804d0045010e0c58196807701ec033846a8073006432780bb1716002c02186b900721c8c297803a807301ec02186af0d72195405d8b8b0cae002c0258a3500ae53a4388857d09a600e461b8221038a0c5a02bc07b21f2079c0a2404b8086002c0fb86b90efe1abc05d8b8b009614e4205871b211a29dc698404b84560442021c6550c9e02ec5c5865700161a4402182bf00ae19fc34286ab0b06445c3bf803b011e1c6c29c800700fa0b34040825b009605ec03f80e103c20acc0da404b80fe038475281cb0095023e3bf822314ee1c4403e841d1a624234040825b012901f61158d3080771c7453b803a80af193c05d8b8b0cae002c36386250c32321451a8057061e322408f805101ce0bb40818107177e56b202bc6250016015c3879389228a044202bc6250ede451407387f2808701ec32780bb1716002c02186c70c4a186451a84d50102082c1068057062e0734386805101ce0534094405780f6135430c80bb0a7a07dc632805101ce0534014404380f6195432780bb1716002c3558583028a1dfc53b803b062e05040c2403b81762edc115828e8017189c005802b00860c34022803b03e602ec040825b04b2) (ReplayFast.packedGroup 6 0x401e806d02060ef401680010176007c0368207010a002c038804d01be1bac014891d043e56e400c4029803217a401c401f80e2065c005807700020444038801f0286020405d819f0a9e1544109802880ef000408880710016007c08186ef0dd20a2c0cd401f822200f48468193000e15f404a819f003e1bec131400b801e01c400081110032370c05d80810c722e0c01e800b010a01b403b81030276050c98c83bd14f207aa005c0710002044400c8dc30176020431c8b830326001c005857d0122060a005c0710002044400c8dc3010218e405d800b228a027c32d408b81d6003a038c00103ee044401e80bb010208ec0c986ef000e06c404a807101160ef405080f304a6095c1c540958852157404a408b83ee064c088803d017603ac038840d0836060c05e8119015d000605d811100b2000404580a317d208ea051c0810002016412b95648003000402c807f81a2003a000c001014601fc0c8400180b2024c00080a701160164114804d010208ec050825304b61bbc63882f11fee03b400c80a5016d0006045805904520134088909501020b3412d8c710002037c05bc8410136376a053c0590176044408181070f3a003a052c6bb01bd028e02c809384ae0202045c081032e01fe0f1820a80d74b24007405981ca003a026ca4b003201642bc810b0176044401e8459009e01ac045807f009a00e2045c10b089a12c47d7809280ff042c25d84c1012501ae075859f0a66024a02cca4b014e01ac02c800f01da3ebc260803880d706fc00740598032178c0408a4b02c601541e481110b6242cc2f488cf2b96026c74740559146003a026c5e90bd64e0c05740478bea0744950402380b2008c0b84041811205941fc801c807712fc01040398032501c040401b81be01ca007c03913520154020896d001e244c4bb400f808225b401d812d00360bcc01c89a9008e267c291804d1346233c4a9800f1ef5013601d8523007226a4020896d0dce01541af801b05e610bc08a8f8e808f00e44d4804112da1b9c02a835f0076006c179804712a6233c4d18527085e0d2408a85970a8215c48318997028e2192023c01b008200ec096823b02c600e44d4896d0dce01541af82f310f23e7411c90d5195a268c85c829b2372048469a8f7b025e008427780630c5216748218997237e2672020c03b025a006c17980391352015402089a3008e01340b1895306c209ec07d8eed001d013682b80478082268c00d830d12c200ec1798039135201544bb822f06b61ca4a4b84fd02660e7c828899f0ae203ec3f284fb132e42e480b830500410106467805500360c348dc85f70242258401d812d05e600e44d4895303560d8487883f506f6199c33480a3009a267409585728077250408589a300360c3c023896c803700e44d4804112ee00ec4a9936f104a01fc4a0801b021601ac4cf407f8356015201dc03913520154020897706b600ec03f891312d901fe64090d1070e17dc06f8ef6808301540208961007601fc4b682ff06f600e44d4905712a60d846da407f934e00e44d4805506be0bec88887e1232201fc4a9404180aa01044b682f5007226a4373835f02c600ec43c807f12a608e408b90d50592416c13e829d053642e40d78349041602d404587330e62267c4e483370035022e01c89a9206e208c4a0810b134501fe1c088cf01be3cfa020c6ef007226a402a837b190252fc4a9894106c20c046da403b807226a402a91b9134600ec4b680411282006c4cf8f8f104a20c43f5807f12a60d845b793312a56199c4bb80b7011635ec4b0408b80aa17bc5f5407f8082250401d896d2ace065a020d1b9134600e44d480550082267c03f8a8512ed01fe03f91b9134601044cf8f8f104e3eb42b78527025a00ec4b686ef00aa0df4180800f20720ecc26f86d922a600841a983fd0c4e067203fd1b9134601044cf8f8f105242e402a901112a501068dc89a3007226a402a857d060201044a9807f035501060ae8055060200ec4b686ef1cea46e44d18039135221e40208977045e13f4099857101f6452c4cb4041824e076a01dd1b9134600e44d48055008225840238527085e00ec137818b045d011e01c89a91282006c045899f0a3e48fc2958953215e25da020c039135201548dc89a310f2244c4bb816300822504045801b133e147c91f8953008e046c0c38fb1014a008200dc94100720c1c00d8952811700e44d485430a8215bc79d899f060e254a020c055007226a4489897702c60bd431386e706be46e44d188790a4e10bc3eb8115069212147c78597133e15b42b8852f132e2fe442a832b0722139439040398082572c4d18055029a250406c803912a607bc4ce95cb071a05744d1814d1282149c020896d00aa03f40a889a709ba1244139866722ea022c4148997217257dc8a541518072229c4a94039829a2504020896d2b96268c02a835d02a225dc89880fd134e09cc01c4151ab96268c020896d00aa250417e822721590536020896d00aa55b44a9835d022e053448a8976829b01044b680552ada00ac4d3895306ba03f41c182731b21010602a86f72136254c1c4814d112a01041ac830f12ee508c0a7d44b04aa08220a6d09b00aa254c4a0814d06b225dc0f180fc829b010402a8301061a36d4064837f045d04261f48020808301541c488c50bee364200dc9a91282))) (q (q (ReplayFast.packedGroup 6 0xc2044c163004d016e34880de803f0dec01340039d86000c606400f800202ec00f8001001e02fc0ff401b9dfa305c1fe8f06802f0564515400f8002022402d80c50102082c00c804d016e02f400780a5003625cc00b80ad018e398438782b31ed902b60fd82512b163cfa044c0bb003f01bc103400f80b60064040861d093606a42f180bb1706003c2c687cb003e02e2007c05b0032178c0628081035202ec05a80bd001e04e4056932316160954044861501731c5438981fb1eaa081a01fc027019200fc1a285d301fd016e00c85e300b602e2064c3192b66033a062c0bb0002001c0588206817310c4040405580aa02e2061c2a50566339200fc1a3003d02fe02a8080817307fc000402f838600642f5802f0071025604a8655003102c60378006812704a407f90ad019d023e1c18026811703f4013404f8416009a01fc23101d100f60008b7d00e6044411481d70176001c045803d009e01741038459117200fc04781f91aea0a946e040898bf605aa03dc05d000d00de6f38d6b01120acc1528de50e1636e2015c0491ad6312c044802b1b2a022c0038093000201ec1298dd1006e378c6bf83950f5a1ebc2fc87b50f8e06cc13c8db90d36518a01bc089006e377c15281f91b71029e2bc814b0b3d026ea258026812303cc0a0818080c319a48e44027804e00ae0e48000804f291c05d802b016201e403780610afa009c0bc8219010206ec05f4061948e02c40378079017601840bc8a47016201e405d802b061a1bbc064812d24ea043c42580f32699009e52380b100de00ac05d857d0a5e428c0138a8f0c4e020400c80f10419018652380611592032405c85290ada165c41887eb0afa15fc0538091025a08ccac0809b01b5024652380611592032405c85290ada165c41490b9104e3eb42be857f014e3a2c04840a7948e018456480b901920384539811280570184564802b014d02c65238061159200ac4b980a6812301345039265140901868dc8031015e013406480b101222824560830100c2031205cc0b9159200762bc801c817300ac04380a781b2039a048d5cb159d00ae02680910056029c06980c90172030c7ce8ac8818746e404840a7812246e405340918192030c048804d01a5024604880a7016102460bf8031057e03242bc95cb002e02bc00e916f016e030c05c812525da0382034c0690f8a126430888290ff642e42028304810f024418681b700ba080201fc03f010d00760a5801c803f185400f40c981922742071c109010a1202030c09b022203ec0648a0913a20c04030409b809a282404d803100561ea204dc09b014e2a3413a80e5061a291a04dc3552b96005c8dc803104ea038c04d40e586aa0622071c30d031103662c880a7151902be2bc8535015e167a01dc03b006103368dc8030819303240fb8196819302c408580a71f3e2a32053c0a7159203244e840a7857e0334088909501f602ec0538ac905ea2b14411829d1b420c5400040cd809a033405d80a71592036406489aa81b32b24a5789d081a300ac01840cd85ea2b240268ac50a3e494c50440cb862a020c0a480590146027a012c03d00de0092061c2fd01860d74065822700c315e4066806124e5033628e8529003b00742cf40cb95920326026814505fa0afc09680c307e252bc13d80fb05360ac40ef8232818701345044031809a00c40804021871215f426886eb0b1a546c37a81630fbe2e140d6400f8042003a042c085001d00ee01d800e80bb0174007409d813a003a05ec4b9001d02de25b800e816b129400740af895a003a055c0e3001d01e603c800e80df01bc00740a38186003a026c04d001d027e18a8426804f1bbc013409587ee0f6a043c3f707b9008625a8020810b12ac0104077881a008202ec0870041010e29c8020803f068400f4031810a2a84517800f124a01742bf803100863fba02eca2f0146572c59a808515421bdc0078b1f00ee27949e388251fae4244565837f1252017459840858146572c51780a3166a02144f294af012a424c5174085945e249459a800f014602140be807316620d1440a809e8147048406f8b35017628bc59c80a313ca02ac26c856f0a3e4cc491f8acb1a8a2a82055c0a313ca2cc4053c17d001d028e0808361166a0c04849892927de207449d8acb166203ec1a4841880fb0bf41ae807d04f5028610580b4812318a401040838106003a042c11d166a0244179800f010a00c40cb40918146028400780310121028e18780df01460d1406440a3823e0c3c3758acb06fe053c17740a186ea2a8408b83711595024659a80df06ea01de05d817d076a021403b8091061e2a84598809f86ba41c404acc971595024605d817d03a62cc2042c0bb02fa14f417f82f5154204447cf939b01f6021452d8a6722fe008203bc3450f4101c61ea83bd00b101b6253802080cb083c040404d819a03ac02c815d024615f4088803d01c60cd2016ce4d17e9007e1288804803b008425e800e8017032c00e83fd02c9001e076800e800301c40888001007a013405d800b00da064c003801f01be16343758f5500ca3fb41038181005203bc3548720803f01dc000811100da007c038802d228a12fc0758093031208b203bc06d003e02040388001022200b48a28625097e03ac12980aa805b000400f800b0176060c027802c80db007c00580810222) (ReplayFast.packedGroup 6 0xdc00781e30001005600c801d0042117400a40218042276c00c802513ba00cc07d804d13724eac01381e30032007404580f113ce07544e64027805e0064741882526de48844f3945b139900962be852f0199008610881e30032044407d80331646000606b80210001008e05d80248037006c59389db008e2a6a00cc081003218e405c800100ba00a200dc01b00462c9a004c0270011005e00b8008800f0184003404f80d20022025c1450011011e03a8008808b017c004404380ce0022020c0db001100fe0258008807b031c003403b89fa002201cc871000d00d60628006806745fc00340318856001a017c571000d00b6056800880570d74004402380e6001a00ec071000d006e02c800680270c04004401186c20022002c07b000e01c400c80810c72001407c8039017217340098e69197a004403f8cea8027001c0048071016200fc77f40098026002405d95cb005603fc026811101f6048c000857d0482008c043805d003601aa009c00703c60024ae5802b0ad2057407f80cf002603f4094882b2862516c4278667003a0412015c01901f2022c004c00901b9008e003822722fd008608880bb013d007600380730032043432280050081004e0038363243e03f2004c007009a1cdc0098729001203a4073810b042203fc120857100b2147c42f80230dce3e7c09440138042034c06780210216022439b800d0026001c010810b01fe016400e4021801203a200ec1d50251004e08f801f061e0424644911701d616ac028400b822600340224009809a004c00e80090e6e00340678105001603940894013800e00240388013002b003c01b4013800e00242bc80cf020a02dc403886701960362004c7370026002400680850079004e057800700e21cdc0068023006e3154005802f1bba00b42208df50bc600e2005c0f901c237d2004c06d014d001e018804d0012001c00580950216004a005d09301da0254003c02b0012005400383611f3a414c813800b10d21cf433380a5012e01fc07180690076028403380bc802b00548498929012615f40198021001500ce84994af069201f2015c0330056004c02b800a805700ac00488890067024c1088012805700ac2c88009000e00340ea8485007900ae04580ad0012004c1ae811701de024c28f883506d500965258111000205840af802480530154040402380c6013405d80010222020c03c806f01f6116452581230ada03a406788ad01fd001607c804f01f200d42ea802303c2001400880b500b600a4015815701ea00bc0b781990f5a1ed4234825502e900ae01a82a501f200d42ea802303c20014008805b00663304017802a80670acc01a402b81f200d42ea802303c2001400882b1053230f46528c9d197203cc0cc80bf0f5e32d43e3839504ed001601180b50056010c0558cd3008600ac01a80770056010c0558023006a07842ea80f9018200cc046800504aa011c06a40778052000403c806f0156068c15882990566030c6668ce308b20242015c05b005500d602d802b004602d46b88639014635a412a802301f201dc6ad8035188101de02180ab199d010e3078054806b00d42308ff48047357c622860f00aa00a42ea80f900b6183c0598099011a072401f81d103ca02740ec823b0086008c15982991d1a0b347684023827a04fc07b802300ee0b62059c05b020602cc05580f68207016c66880ab05663c0a02dc05b0206006431c80a31dfa38940b482b3054a3bec3858ed8820712141fc807a814717ac05140ed8af20362029c6eb01d9009e76d839301ed000e0298002801f000c007802680c30184001406980d2000a014c003001e00a201cc003001e00e207ec401000503e600780fd000503964a3800281c3000c00780e481bf119c00140d18006003c07040cd8006003c06f40cb98ba000a063d5590005031643e80028173003c0638002816f3edc00140b58d36000a058c275000502b61398002814b19a400140a3801e3fcc00140a1801e297204bc00f162d02560078b1c8127003c58c40738916000a038c4950005016e351800280b3125c00140418d4a000a01fc611000500ee24c80028063003c07c4015801e241a009c00f13b1003602d80028017003c54c4009801e287a003c00f1641000e066800f0176016400181e300020444114800700f602b405880790106060c22c810f006203cc02083450141000e0f18009000601340688485001600fc089400b801a01ca004c111000200bc05d80090026005404f80c50076000402c806f068a01cc05c800a80b3078c04080cd022203ec02c804d012a013c035c135012603a202cc0bb0196000200dc06b00b1000e0008083000e00bc01d80590222040c08381c90176210c03883bd012e02dc05280b500063dd43e0801a80d7044403580a31085025600080ad201101ee03d8000807f0d140738319007d00c604a8030804f1a4499d40218042009a03ec07d004d0286050802680531a4401440398d2200e2006c00d0061044e0c58026821337a4013410189ba009a07ec691206103c61d7802681df077401340edaa36009a075c1b9004d039e18c813681cb1a4409840e18d22384a06fc691034d03660cf802681a742bc01340c78d2256e2062c18f004d02fe18c954c817b459401340b98d7a00c205bc6bb006102d63578030815b189c01840a58d72)) (q (ReplayFast.packedGroup 3 0x3d8a001c0050002013400c801d005e3a0c41288030012003405480150086000c5958f9d007e007c54d400380320074000804d000a00bc74188251006002400a8043011200345ed83e70072001c01a8667166615f429780d10005005600c8a2514660f9c0034009800a00bc00c8e83104a200c000804d009e0074004802d0116010c0258a2513e627fc018838901bd0026002804d0002006400e8009002a00e4333801b0086012c4ff401b811e040200ac04d000204b400d8a2500562a6a004c00500020064027801d07120054531830d0011005601780191d0620c43f580010072199c022809a800300544f08019003a) (q (ReplayFast.packedGroup 2 0xa2000c1e302260064001800f009a00740028001008601fc02589ff009e27cc01780c9002600ec0208a3306aa46c2002c001025a013400b80190006003c029800a8007006400e800500060124045400380060134000812d002d00160268003145600145938001003200740068b37007a00440728a9f003e) (ReplayFast.packedGroup 0 0x1e30002008c10280650172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29333 : (runProg 6 (evenMask 217) (s29333,get4 s29333 0) p29333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h80 h82 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u88 88),Z5257,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1858,(R Z6788 u82 82),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z7403 u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z183,Z4064,Z183,Z183⟩,⟨Z1280,(R (R Z5501 u62 62) u126 126),Z1280,Z1280⟩,⟨Z2047,(R Z6963 u70 70),Z2047,Z2047⟩,⟨Z2821,(R Z7500 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u26 Z475 26),Z4620,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1425 26),(R (R Z5794 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2227 107),(R (R Z7190 u82 82) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3083 124),(R Z7674 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4864 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1612 87),(R (R Z6302 u82 82) u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7318 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3339,(R Z7842 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z5293,Z1098,Z1098⟩,⟨Z1886,(R Z6855 u64 64),Z1886,Z1886⟩,⟨(R u124 Z2668 124),(R (R Z7425 u82 82) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1316 26),(R (R Z5703 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2077,(R Z6993 u70 70),Z2077,Z2077⟩,⟨Z2856,Z7555,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4704 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1490,(R (R Z5837 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2244 43),(R Z7232 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3102 124),Z7703,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4894 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6344 u82 82),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R (R Z7343 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5364,Z1114,Z1114⟩,⟨Z1962,(R (R (R (R Z6917 u16 16) u70 70) u80 80) u82 82),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R Z7444 u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z328,(R (R Z4361 u62 62) u126 126),Z328,Z328⟩,⟨Z1365,(R (R Z5736 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2095,(R Z7025 u70 70),Z2095,Z2095⟩,⟨(R Z2888 u88 88),Z7609,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z605,(R (R (R Z4749 u8 8) u62 62) u126 126),Z605,Z605⟩,⟨Z1518,Z5992,Z1518,Z1518⟩,⟨(R u45 Z2300 45),(R Z7256 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,(R Z7753 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z980 87),Z4945,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6528,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u87 Z1193 87),Z5398,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2006,(R (R Z6937 u70 70) u82 82),Z2006,Z2006⟩,⟨(R Z2784 u126 126),(R (R Z7467 u64 64) u82 82),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z348,Z4552,Z348,Z348⟩,⟨Z1400,Z5764,Z1400,Z1400⟩,⟨Z2178,(R Z7114 u88 88),Z2178,Z2178⟩,⟨Z2999,(R Z7650 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4797 u8 8) u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1582,Z6212,Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R (R (R Z7296 u16 16) u80 80) u82 82),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3297 124),Z7806,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z1002,(R (R Z5049 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1781,(R Z6710 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R (R Z7384 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1065 u23 23),(R (R Z5266 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1866,Z6798,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R Z7410 u64 64) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,⟨(R Z1302 u90 90),Z5657,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2051,(R (R Z6971 u70 70) u88 88),Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R Z7507 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4644 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u124 Z1446 124),(R (R Z5805 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2232 107),(R Z7194 u82 82),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3090 124),(R Z7682 u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z750,(R Z4871 u8 8),Z750,Z750⟩,⟨(R u87 Z1616 87),(R Z6310 u82 82),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R (R Z5301 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1890,(R (R Z6886 u70 70) u82 82),Z1890,Z1890⟩,⟨(R u124 Z2674 124),(R (R Z7429 u82 82) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z244 u70 70),Z4272,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1320 26),Z5711,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2081,(R Z7002 u70 70),Z2081,Z2081⟩,⟨(R Z2865 u64 64),(R Z7568 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4716 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1497,(R (R Z5848 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z7238,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),(R Z7711 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z900 26),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1655,(R Z6456 u88 88),Z1655,Z1655⟩,⟨(R u49 Z2495 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),Z5372,(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨Z1972,(R (R (R Z6923 u16 16) u70 70) u80 80),Z1972,Z1972⟩,⟨(R Z2755 u62 62),(R Z7449 u82 82),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u87 Z332 87),Z4472,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1385,(R (R Z5745 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2099,(R (R Z7033 u64 64) u70 70),Z2099,Z2099⟩,⟨(R Z2892 u88 88),(R Z7622 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4775 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1530 26),(R (R (R Z6038 u16 16) u70 70) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2310 45),Z7266,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3242,Z7759,Z3242,Z3242⟩⟩,⟨⟨Z989,Z4992,Z989,Z989⟩,⟨Z1754,Z6548,Z1754,Z1754⟩,⟨(R u113 Z2520 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3559⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5406 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2018,(R (R Z6942 u70 70) u82 82),Z2018,Z2018⟩,⟨Z2795,(R Z7474 u82 82),Z2795,Z2795⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4572,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1408,Z5770,Z1408,Z1408⟩,⟨Z2203,(R Z7144 u64 64),Z2203,Z2203⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7654 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4839 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,(R (R Z6240 u16 16) u80 80),Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R (R (R Z7300 u16 16) u80 80) u82 82),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3309 124),(R Z7814 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1006,Z5197,Z1006,Z1006⟩,⟨(R u107 Z1815 107),(R (R (R Z6764 u16 16) u80 80) u82 82),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1078,Z5276,Z1078,Z1078⟩,⟨Z1876,(R Z6821 u88 88),Z1876,Z1876⟩,⟨Z2647,(R Z7414 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z191,Z4120,Z191,Z191⟩,⟨(R u26 Z1308 26),Z5666,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2057,(R (R Z6976 u70 70) u88 88),Z2057,Z2057⟩,⟨Z2840,Z7513,Z2840,Z2840⟩⟩,⟨⟨Z512,(R (R Z4668 u62 62) u126 126),Z512,Z512⟩,⟨(R u124 Z1457 124),(R (R Z5816 u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2236 107),(R Z7198 u82 82),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3094 124),(R (R Z7687 u64 64) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4876 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1625,(R Z6320 u82 82),Z1625,Z1625⟩,⟨Z2435,(R (R (R Z7335 u16 16) u80 80) u88 88),Z2435,Z2435⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5309,Z1106,Z1106⟩,⟨(R u109 Z1925 109),(R (R Z6902 u70 70) u82 82),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),(R (R (R Z7433 u64 64) u82 82) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4292,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1324 26),Z5718,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2086,(R (R Z7008 u64 64) u70 70),Z2086,Z2086⟩,⟨Z2871,(R (R Z7577 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4732 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1501,(R (R Z5858 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2272 107),Z7246,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),Z7728,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z957 u23 23),Z4929,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1673 u88 88),(R Z6476 u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2508 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),(R (R Z5380 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1986,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1986,Z1986⟩,⟨Z2770,(R Z7456 u82 82),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4506 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1391,Z5753,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7056 u16 16) u80 80) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7641 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4780 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u78 Z1559 78),(R (R Z6054 u70 70) u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2314 109),Z7279,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,(R Z7775 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z993,(R (R Z5010 u62 62) u126 126),Z993,Z993⟩,⟨Z1770,(R Z6568 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R (R Z7371 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩⟩,⟨⟨⟨Z174,(R Z3984 u8 8),Z174,Z174⟩,⟨Z1214,(R (R Z5417 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2028,(R (R Z6947 u70 70) u88 88),Z2028,Z2028⟩,⟨(R Z2810 u23 23),(R (R Z7478 u64 64) u82 82),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z437 65),Z4588,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,Z5779,Z1412,Z1412⟩,⟨(R u43 Z2213 43),(R (R Z7177 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7661 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4849 u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1604,(R (R Z6256 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R (R (R Z7304 u16 16) u80 80) u82 82),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,Z7821,Z3321,Z3321⟩⟩,⟨⟨Z1014,Z5204,Z1014,Z1014⟩,⟨(R u107 Z1828 107),(R (R Z6773 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R (R Z7392 u16 16) u80 80),Z2575,Z2575⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R (R Z5283 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1881,(R Z6847 u64 64),Z1881,Z1881⟩,⟨(R u124 Z2659 124),(R Z7421 u82 82),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4216,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1312 26),(R (R Z5685 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2066,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2066,Z2066⟩,⟨Z2846,(R Z7538 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z542 107),Z4696,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,(R (R Z5826 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2240 107),Z7209,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3098 124),Z7693,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4884 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1636,(R Z6332 u82 82),Z1636,Z1636⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7339 u16 16) u80 80) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1110,Z5356,Z1110,Z1110⟩,⟨Z1939,(R Z6911 u70 70),Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R Z7438 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z4312,Z315,Z315⟩,⟨(R u26 Z1329 26),(R (R Z5723 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2091,(R Z7020 u70 70),Z2091,Z2091⟩,⟨Z2878,Z7595,Z2878,Z2878⟩⟩,⟨⟨(R Z591 u16 16),(R Z4743 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1514,(R (R Z5871 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7251,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3232 u64 64),Z7739,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4935 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1678,Z6502,Z1678,Z1678⟩,⟨(R u113 Z2512 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1189 87),Z5392,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1994 u70 70),(R (R Z6933 u70 70) u82 82),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2779,(R Z7462 u82 82),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z343 87),Z4524,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1395,Z5757,Z1395,Z1395⟩,⟨Z2155,(R Z7078 u82 82),Z2155,Z2155⟩,⟨Z2946,(R Z7645 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z633 45),(R Z4789 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,(R Z6068 u70 70),Z1575,Z1575⟩,⟨(R u109 Z2319 109),(R Z7292 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3262,Z7782,Z3262,Z3262⟩⟩,⟨⟨Z998,(R (R Z5034 u62 62) u126 126),Z998,Z998⟩,⟨Z1775,Z6668,Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R (R Z7375 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨Z179,(R (R (R Z4042 u8 8) u62 62) u126 126),Z179,Z179⟩,⟨(R Z1223 u23 23),(R (R Z5479 u62 62) u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2041,(R (R Z6959 u70 70) u88 88),Z2041,Z2041⟩,⟨Z2816,(R (R Z7485 u64 64) u82 82),Z2816,Z2816⟩⟩,⟨⟨Z455,Z4604,Z455,Z455⟩,⟨(R u26 Z1416 26),(R (R Z5788 u62 62) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2223 43),(R (R Z7182 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R Z7669 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4858 u8 8),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1608,(R (R Z6276 u16 16) u80 80),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7309 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3325,(R Z7836 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z1035,Z5247,Z1035,Z1035⟩,⟨Z1849,(R (R Z6781 u82 82) u88 88),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1041 u82 82) u88 88),Z5258,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1859,(R (R Z6792 u64 64) u82 82),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z7405 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z184,Z4080,Z184,Z184⟩,⟨Z1293,(R (R Z5504 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2048,(R Z6965 u70 70),Z2048,Z2048⟩,⟨(R u87 Z2822 87),(R Z7502 u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z486 78),Z4624,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1427 26),Z5797,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2228 107),(R Z7191 u82 82),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3085 124),(R Z7676 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4866 u8 8) u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1613 87),(R (R Z6304 u82 82) u88 88),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,(R Z7845 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1099,Z5294,Z1099,Z1099⟩,⟨Z1887,Z6858,Z1887,Z1887⟩,⟨(R u124 Z2669 124),(R (R Z7426 u82 82) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4246 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1317 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2078,(R Z6997 u70 70),Z2078,Z2078⟩,⟨Z2859,(R Z7556 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4713 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1493,(R (R Z5841 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u43 Z2246 43),(R Z7234 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3103 124),(R Z7704 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4896 u8 8) u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6346 u64 64) u82 82),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2486 u80 80),(R (R Z7344 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3811,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1115,Z5366,Z1115,Z1115⟩,⟨Z1964,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z7445 u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4362 u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1381,Z5738,Z1381,Z1381⟩,⟨Z2096,(R (R Z7026 u64 64) u70 70),Z2096,Z2096⟩,⟨(R Z2889 u88 88),(R Z7617 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z606,(R Z4750 u8 8),Z606,Z606⟩,⟨Z1519,Z6010,Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z7260,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3238,Z7756,Z3238,Z3238⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4950 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1731,(R Z6530 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R (R Z7362 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u87 Z1194 87),(R (R Z5401 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2012,(R (R Z6938 u70 70) u82 82),Z2012,Z2012⟩,⟨(R Z2785 u126 126),(R Z7468 u82 82),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z386,Z4556,Z386,Z386⟩,⟨Z1403,(R (R Z5766 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2200,Z7126,Z2200,Z2200⟩,⟨(R u43 Z3011 43),(R (R Z7651 u64 64) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4798 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(R Z6232 u64 64),Z1584,Z1584⟩,⟨(R u109 Z2324 109),(R (R (R Z7297 u16 16) u80 80) u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3299,(R Z7807 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z1003,Z5050,Z1003,Z1003⟩,⟨Z1782,(R Z6712 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2549 113),(R (R Z7385 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1070 87),Z5267,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1869,Z6801,Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R (R Z7411 u82 82) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,Z4108,Z188,Z188⟩,⟨(R Z1304 u90 90),Z5658,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2052,(R (R Z6972 u70 70) u88 88),Z2052,Z2052⟩,⟨(R u87 Z2832 87),(R Z7508 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z500,Z4648,Z500,Z500⟩,⟨Z1447,Z5807,Z1447,Z1447⟩,⟨(R u107 Z2233 107),(R Z7195 u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3091 124),(R Z7683 u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z761,(R Z4872 u8 8),Z761,Z761⟩,⟨Z1617,(R Z6312 u82 82),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7332 u16 16) u80 80) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R Z5305 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u45 Z1892 45),(R (R Z6889 u70 70) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R (R Z7430 u82 82) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4276,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1321 26),Z5713,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2082,(R Z7003 u70 70),Z2082,Z2082⟩,⟨Z2867,(R Z7569 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z559,Z4718,Z559,Z559⟩,⟨Z1498,(R (R Z5852 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2269 107),Z7239,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z7720,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u26 Z901 26),Z4926,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1658,(R Z6458 u88 88),Z1658,Z1658⟩,⟨(R u49 Z2505 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5375,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1975,(R (R (R Z6926 u16 16) u70 70) u80 80),Z1975,Z1975⟩,⟨Z2757,(R Z7450 u82 82),Z2757,Z2757⟩⟩,⟨⟨Z333,Z4476,Z333,Z333⟩,⟨Z1387,(R (R Z5748 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2100,(R (R Z7035 u64 64) u70 70),Z2100,Z2100⟩,⟨(R u113 Z2921 113),(R Z7626 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4776 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1547,(R (R (R Z6040 u16 16) u70 70) u80 80),Z1547,Z1547⟩,⟨(R u45 Z2311 45),(R Z7271 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3244,Z7764,Z3244,Z3244⟩⟩,⟨⟨Z990,Z4997,Z990,Z990⟩,⟨Z1756,Z6552,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z7367 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3886,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5410 u62 62) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2020,(R (R Z6943 u70 70) u82 82),Z2020,Z2020⟩,⟨Z2801,(R Z7475 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4576,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1409,(R (R Z5772 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2204,Z7158,Z2204,Z2204⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7655 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4844 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1600 87),(R (R (R Z6248 u16 16) u80 80) u88 88),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2328 109),(R (R (R Z7301 u16 16) u80 80) u82 82),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3314 u126 126),(R Z7816 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1007,Z5198,Z1007,Z1007⟩,⟨(R u107 Z1818 107),(R (R (R Z6767 u16 16) u80 80) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1082 87),Z5278,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1877,(R Z6824 u88 88),Z1877,Z1877⟩,⟨(R Z2649 u60 60),(R Z7415 u82 82),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z192,Z4206,Z192,Z192⟩,⟨(R u26 Z1309 26),(R (R Z5670 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2060,(R (R Z6978 u70 70) u88 88),Z2060,Z2060⟩,⟨Z2841,Z7526,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1458 124),Z5818,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2237 107),(R Z7199 u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3095 124),Z7688,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4878 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1626,(R Z6326 u82 82),Z1626,Z1626⟩,⟨(R Z2456 u64 64),(R (R (R Z7336 u16 16) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z5312 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u109 Z1930 109),(R (R Z6905 u70 70) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R Z7434 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4300,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1325 26),Z5719,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2087,(R Z7013 u70 70),Z2087,Z2087⟩,⟨Z2872,Z7578,Z2872,Z2872⟩⟩,⟨⟨(R Z588 u16 16),(R Z4740 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R Z5862 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u107 Z2273 107),(R Z7247 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),(R Z7729 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z958 u23 23),Z4930,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6478 u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),Z5381,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1991 u70 70),(R (R (R Z6930 u16 16) u70 70) u80 80),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2772,(R Z7457 u82 82),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4508 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1392,Z5754,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7065 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4782 u8 8) u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z6056 u70 70) u88 88),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2315 109),Z7281,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7776,Z3258,Z3258⟩⟩,⟨⟨Z994,(R (R Z5019 u62 62) u126 126),Z994,Z994⟩,⟨Z1771,Z6622,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R (R Z7372 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3574⟩⟩,⟨⟨⟨Z175,(R Z4004 u8 8),Z175,Z175⟩,⟨Z1216,(R (R Z5452 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2029,(R Z6950 u70 70),Z2029,Z2029⟩,⟨(R Z2811 u23 23),(R (R Z7482 u64 64) u82 82),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u65 Z440 65),Z4592,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5781 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R (R Z7178 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z7662 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4850 u8 8),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1605,(R (R Z6260 u16 16) u80 80),Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R (R (R Z7305 u16 16) u80 80) u82 82),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,(R Z7822 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1023,(R (R Z5206 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u107 Z1830 107),(R (R Z6774 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R (R Z7393 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5285,Z1095,Z1095⟩,⟨Z1882,Z6849,Z1882,Z1882⟩,⟨(R u124 Z2662 124),(R (R Z7422 u64 64) u82 82),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1313 26),(R (R Z5691 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2072 u8 8),(R Z6982 u70 70),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2847,Z7541,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4701 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1487,Z5828,Z1487,Z1487⟩,⟨(R u107 Z2241 107),Z7221,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3099 124),Z7695,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4885 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1646 u16 16),(R Z6334 u82 82),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7340 u16 16) u80 80) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5358,Z1111,Z1111⟩,⟨Z1943,(R Z6913 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z7440 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z318,Z4336,Z318,Z318⟩,⟨(R u26 Z1330 26),(R (R Z5730 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2092,(R (R Z7021 u64 64) u70 70),Z2092,Z2092⟩,⟨Z2880,(R Z7596 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z593,(R Z4744 u8 8),Z593,Z593⟩,⟨Z1515,(R Z5970 u82 82),Z1515,Z1515⟩,⟨(R u107 Z2277 107),Z7253,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3234 u64 64),Z7743,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),Z4940,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6504,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1190 87),Z5393,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1995 u70 70),(R (R (R Z6934 u70 70) u82 82) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2781 u126 126),(R Z7463 u82 82),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z344,Z4540,Z344,Z344⟩,⟨Z1397,(R (R Z5759 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2175,(R (R Z7081 u64 64) u82 82),Z2175,Z2175⟩,⟨(R u124 Z2975 124),(R Z7646 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4790 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,(R Z6086 u70 70),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R (R (R Z7293 u16 16) u80 80) u82 82),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R Z7786 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z999,(R (R Z5040 u62 62) u126 126),Z999,Z999⟩,⟨Z1778,(R Z6672 u64 64),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩⟩,⟨⟨⟨Z180,(R (R (R Z4044 u8 8) u62 62) u126 126),Z180,Z180⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z5486 u62 62) u126 126),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2043,(R Z6960 u70 70),Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R Z7486 u82 82),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z459,Z4608,Z459,Z459⟩,⟨Z1418,Z5789,Z1418,Z1418⟩,⟨(R u43 Z2224 43),(R (R Z7186 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3079 124),(R Z7671 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4859 u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u87 Z1609 87),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),(R (R Z7310 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z7838,Z3327,Z3327⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z5248,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1850,(R Z6783 u82 82),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R Z7399 u82 82) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z5260,Z1042,Z1042⟩,⟨Z1862,(R Z6794 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z7406 u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z4084,Z185,Z185⟩,⟨Z1296,(R (R Z5508 u62 62) u126 126),Z1296,Z1296⟩,⟨Z2049,(R Z6967 u70 70),Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R Z7503 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4636,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,Z5798,Z1430,Z1430⟩,⟨(R u107 Z2229 107),(R Z7192 u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3087 124),(R (R Z7677 u64 64) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4867 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1614,(R Z6306 u82 82),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7320 u16 16) u80 80) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,(R Z7847 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R (R Z5296 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1888,Z6860,Z1888,Z1888⟩,⟨(R u124 Z2671 124),(R (R Z7427 u82 82) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4248 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1318 26),Z5709,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2079,(R Z6999 u70 70),Z2079,Z2079⟩,⟨(R Z2861 u64 64),(R Z7566 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4714 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1494,Z5843,Z1494,Z1494⟩,⟨(R u43 Z2247 43),(R Z7236 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3104 124),Z7706,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4897 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6348 u64 64) u82 82),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1130,Z5368,Z1130,Z1130⟩,⟨Z1965,(R (R (R (R Z6920 u16 16) u70 70) u80 80) u88 88),Z1965,Z1965⟩,⟨Z2734,(R Z7447 u82 82),Z2734,Z2734⟩⟩,⟨⟨Z330,(R (R Z4363 u62 62) u126 126),Z330,Z330⟩,⟨Z1382,(R (R Z5741 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2097,(R Z7031 u70 70),Z2097,Z2097⟩,⟨(R Z2890 u88 88),Z7619,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z607,(R Z4768 u8 8),Z607,Z607⟩,⟨(R u26 Z1520 26),Z6012,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2308 45),Z7263,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3239,Z7757,Z3239,Z3239⟩⟩,⟨⟨Z982,(R (R Z4964 u62 62) u126 126),Z982,Z982⟩,⟨Z1742,(R Z6532 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3545⟩⟩,⟨⟨⟨Z149,Z3883,Z149,Z149⟩,⟨(R (R u87 Z1195 87) u88 88),Z5403,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2015,(R (R Z6939 u70 70) u82 82),Z2015,Z2015⟩,⟨(R Z2786 u126 126),(R Z7472 u82 82),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4560,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1404,Z5768,Z1404,Z1404⟩,⟨Z2201,Z7135,Z2201,Z2201⟩,⟨(R u43 Z3016 43),(R Z7652 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,(R (R (R Z6234 u16 16) u80 80) u82 82),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R (R (R Z7298 u16 16) u80 80) u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3307 124),Z7809,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1004,(R (R Z5052 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1784,(R Z6724 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1071 87),Z5273,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1870,(R Z6817 u64 64),Z1870,Z1870⟩,⟨Z2626,(R Z7412 u82 82),Z2626,Z2626⟩⟩,⟨⟨Z189,(R (R Z4114 u62 62) u126 126),Z189,Z189⟩,⟨(R Z1305 u90 90),(R (R Z5661 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2054,(R (R Z6973 u70 70) u88 88),Z2054,Z2054⟩,⟨(R u87 Z2833 87),(R Z7510 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4656,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u124 Z1448 124),(R (R Z5809 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2234 107),(R Z7196 u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3092 124),(R (R Z7684 u64 64) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z767,(R (R (R Z4874 u8 8) u62 62) u126 126),Z767,Z767⟩,⟨(R u87 Z1618 87),(R Z6314 u82 82),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7333 u16 16) u80 80) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,Z5306,Z1104,Z1104⟩,⟨(R u109 Z1918 109),(R Z6892 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R (R Z7431 u82 82) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4280,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1322 26),(R (R Z5715 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2084,(R Z7005 u70 70),Z2084,Z2084⟩,⟨Z2868,(R Z7570 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨Z1499,(R (R Z5855 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u107 Z2270 107),Z7240,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7721,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z906,Z4927,Z906,Z906⟩,⟨Z1664,(R Z6460 u88 88),Z1664,Z1664⟩,⟨(R u113 Z2506 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1146 u70 70) u82 82),Z5377,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1981,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1981,Z1981⟩,⟨Z2763,(R Z7451 u82 82),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z334 87),Z4480,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1388,Z5749,Z1388,Z1388⟩,⟨Z2101,Z7051,Z2101,Z2101⟩,⟨(R u113 Z2924 113),(R Z7631 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4777 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u78 Z1548 78),(R (R Z6042 u70 70) u82 82),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2312 45),Z7272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,Z7766,Z3246,Z3246⟩⟩,⟨⟨Z991,(R (R Z5000 u62 62) u126 126),Z991,Z991⟩,⟨Z1768,Z6556,Z1768,Z1768⟩,⟨Z2522,(R (R Z7368 u16 16) u80 80),Z2522,Z2522⟩,Z3564⟩⟩,⟨⟨⟨Z172,Z3910,Z172,Z172⟩,⟨(R (R u87 Z1199 87) u88 88),Z5411,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2021,(R (R Z6944 u70 70) u82 82),Z2021,Z2021⟩,⟨Z2804,(R Z7476 u82 82),Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z4582 u62 62) u126 126),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1410,(R (R Z5777 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2206,(R Z7172 u64 64),Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7656 u88 88),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1602,(R (R Z6252 u16 16) u80 80),Z1602,Z1602⟩,⟨Z2329,(R (R (R Z7302 u16 16) u80 80) u82 82),Z2329,Z2329⟩,⟨Z3318,(R Z7817 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1008,Z5201,Z1008,Z1008⟩,⟨(R u107 Z1819 107),(R (R Z6770 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1083 87),Z5280,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1879,(R Z6825 u88 88),Z1879,Z1879⟩,⟨(R Z2650 u60 60),(R Z7417 u82 82),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z193,Z4208,Z193,Z193⟩,⟨(R u26 Z1310 26),Z5671,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2061,(R (R Z6979 u70 70) u88 88),Z2061,Z2061⟩,⟨Z2843,(R Z7530 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z522 43),Z4680,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1459 124),Z5819,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2238 107),(R Z7200 u82 82),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3096 124),Z7689,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4879 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1627,(R Z6328 u82 82),Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R (R (R Z7337 u16 16) u80 80) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5325 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u109 Z1931 109),(R Z6907 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R Z7435 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4306 u62 62) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u26 Z1326 26),Z5720,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2088,(R Z7014 u70 70),Z2088,Z2088⟩,⟨Z2874,Z7586,Z2874,Z2874⟩⟩,⟨⟨Z589,(R Z4741 u8 8),Z589,Z589⟩,⟨Z1510,(R (R Z5864 u62 62) u126 126),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7248,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z3153 u126 126),(R Z7732 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4931,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1676 u80 80) u88 88),(R (R Z6492 u64 64) u88 88),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),Z5385,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1992 u70 70),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2773,(R Z7459 u82 82),Z2773,Z2773⟩⟩,⟨⟨Z341,Z4516,Z341,Z341⟩,⟨Z1393,Z5755,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7643 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,(R Z4783 u8 8),Z618,Z618⟩,⟨Z1572,(R Z6064 u70 70),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z7282 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,Z7777,Z3260,Z3260⟩⟩,⟨⟨Z995,Z5020,Z995,Z995⟩,⟨Z1772,(R Z6628 u64 64),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R (R Z7373 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩⟩,⟨⟨⟨Z176,(R Z4012 u8 8),Z176,Z176⟩,⟨Z1219,(R (R Z5462 u62 62) u126 126),Z1219,Z1219⟩,⟨Z2032,(R Z6955 u70 70),Z2032,Z2032⟩,⟨(R Z2812 u23 23),(R Z7483 u82 82),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1414 26),(R (R Z5784 u62 62) u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2221 43),(R (R Z7179 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3042 107),(R Z7663 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4854 u8 8),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u87 Z1606 87),(R (R Z6262 u16 16) u80 80),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u82 82),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z1024,Z5207,Z1024,Z1024⟩,⟨Z1833,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z5287,Z1096,Z1096⟩,⟨Z1884,Z6850,Z1884,Z1884⟩,⟨(R u124 Z2663 124),(R (R Z7423 u82 82) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4224,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1314 26),(R (R Z5696 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2073 u8 8),(R Z6990 u70 70),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2850,(R Z7545 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4702 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1488,(R (R Z5830 u62 62) u126 126),Z1488,Z1488⟩,⟨Z2242,(R Z7227 u88 88),Z2242,Z2242⟩,⟨(R u124 Z3100 124),(R Z7696 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1647 u64 64),(R Z6336 u82 82),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2482,(R (R (R Z7341 u16 16) u80 80) u88 88),Z2482,Z2482⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z5361 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1956,(R Z6915 u70 70),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7442 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4352,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1333 26),Z5733,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2093,(R Z7022 u70 70),Z2093,Z2093⟩,⟨Z2883,Z7601,Z2883,Z2883⟩⟩,⟨⟨Z594,(R Z4746 u8 8),Z594,Z594⟩,⟨Z1516,(R Z5972 u82 82),Z1516,Z1516⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7254,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R Z3235 u64 64),Z7746,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z971,Z4942,Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6512,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1191 87),(R (R Z5395 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R (R Z6935 u70 70) u82 82),Z1996,Z1996⟩,⟨(R Z2782 u126 126),(R Z7465 u82 82),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4546 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1398,Z5761,Z1398,Z1398⟩,⟨Z2176,Z7086,Z2176,Z2176⟩,⟨(R u124 Z2986 124),(R Z7647 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4791 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,(R (R Z6100 u64 64) u70 70),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R (R (R Z7294 u16 16) u80 80) u82 82),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3295 124),(R Z7790 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1000,(R (R Z5045 u62 62) u126 126),Z1000,Z1000⟩,⟨Z1779,(R Z6688 u64 64),Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3595⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,⟨Z1254,(R (R Z5492 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2044,(R Z6961 u70 70),Z2044,Z2044⟩,⟨Z2818,(R (R Z7487 u64 64) u82 82),Z2818,Z2818⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4614 u62 62) u126 126),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1419,Z5791,Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3080 124),(R (R Z7672 u64 64) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4861 u8 8),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1610,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7312 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3328,(R Z7839 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z5253,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1853,(R Z6785 u82 82),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7401 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1063 u23 23),Z5262,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1863,Z6796,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z7407 u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z4088,Z186,Z186⟩,⟨(R Z1301 u90 90),Z5653,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2050,(R (R Z6970 u64 64) u70 70),Z2050,Z2050⟩,⟨(R u87 Z2828 87),(R Z7506 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4642 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1445,(R (R Z5800 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u107 Z2230 107),(R Z7193 u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3089 124),(R (R Z7681 u64 64) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4868 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1615 87),(R Z6308 u82 82),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7328 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,(R Z7850 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z1101,Z5298,Z1101,Z1101⟩,⟨Z1889,(R Z6882 u64 64),Z1889,Z1889⟩,⟨(R u124 Z2672 124),(R (R Z7428 u82 82) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1319 26),Z5710,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2080,(R (R Z7000 u64 64) u70 70),Z2080,Z2080⟩,⟨(R Z2864 u64 64),(R Z7567 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4715 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1496,(R (R Z5845 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u43 Z2249 43),(R (R Z7237 u64 64) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3105,Z7710,Z3105,Z3105⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1652,(R Z6448 u64 64),Z1652,Z1652⟩,⟨(R u49 Z2491 49),(R (R Z7346 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R Z5371 u62 62) u126 126),(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨Z1970,(R (R (R Z6921 u16 16) u70 70) u80 80),Z1970,Z1970⟩,⟨Z2750,(R Z7448 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z331,(R (R Z4364 u62 62) u126 126),Z331,Z331⟩,⟨Z1383,Z5743,Z1383,Z1383⟩,⟨Z2098,(R Z7032 u70 70),Z2098,Z2098⟩,⟨(R Z2891 u88 88),Z7621,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z611,(R Z4773 u8 8),Z611,Z611⟩,⟨(R u26 Z1524 26),(R Z6028 u64 64),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2309 45),(R Z7264 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3241,(R Z7758 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z986,Z4991,Z986,Z986⟩,⟨Z1743,Z6540,Z1743,Z1743⟩,⟨(R u113 Z2519 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3546⟩⟩,⟨⟨⟨Z156,Z3884,Z156,Z156⟩,⟨(R (R u87 Z1196 87) u88 88),Z5404,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2017,(R (R Z6940 u70 70) u82 82),Z2017,Z2017⟩,⟨Z2787,(R (R Z7473 u64 64) u82 82),Z2787,Z2787⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4568,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1407,Z5769,Z1407,Z1407⟩,⟨Z2202,(R Z7136 u64 64),Z2202,Z2202⟩,⟨(R u43 Z3018 43),(R Z7653 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4838 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R (R (R Z6236 u16 16) u80 80) u82 82),Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R (R (R Z7299 u16 16) u80 80) u82 82),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3308 124),(R Z7811 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1005,(R (R Z5056 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R (R Z6730 u64 64) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1072 87),(R (R Z5275 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1873,(R Z6819 u88 88),Z1873,Z1873⟩,⟨Z2628,(R Z7413 u82 82),Z2628,Z2628⟩⟩,⟨⟨Z190,(R (R Z4116 u62 62) u126 126),Z190,Z190⟩,⟨Z1306,Z5662,Z1306,Z1306⟩,⟨Z2055,(R (R Z6974 u70 70) u88 88),Z2055,Z2055⟩,⟨Z2834,(R (R Z7511 u64 64) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4666 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u124 Z1449 124),(R (R Z5812 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2235 107),(R Z7197 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3093 124),(R (R Z7686 u64 64) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4875 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1621,(R Z6316 u82 82),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7334 u16 16) u80 80) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5308 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u109 Z1924 109),(R Z6897 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R (R Z7432 u82 82) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4284,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1323 26),Z5716,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2085,(R Z7006 u70 70),Z2085,Z2085⟩,⟨Z2869,(R Z7574 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4730 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1500,Z5856,Z1500,Z1500⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7242,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3147 109),(R Z7722 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z936,Z4928,Z936,Z936⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z6462 u88 88),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),Z5378,(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1983,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1983,Z1983⟩,⟨Z2764,(R (R Z7452 u64 64) u82 82),Z2764,Z2764⟩⟩,⟨⟨Z335,Z4496,Z335,Z335⟩,⟨Z1389,(R (R Z5752 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7053 u16 16) u80 80) u82 82),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7633 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,(R Z4779 u8 8),Z615,Z615⟩,⟨(R u78 Z1553 78),(R (R Z6044 u70 70) u82 82),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2313 109),Z7278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3252,(R Z7768 u64 64),Z3252,Z3252⟩⟩,⟨⟨Z992,Z5002,Z992,Z992⟩,⟨Z1769,Z6562,Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3569⟩⟩,⟨⟨⟨Z173,Z3930,Z173,Z173⟩,⟨Z1212,(R (R Z5413 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2025,(R (R (R Z6945 u64 64) u70 70) u82 82),Z2025,Z2025⟩,⟨(R Z2809 u23 23),(R Z7477 u82 82),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4584 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5778,Z1411,Z1411⟩,⟨(R u43 Z2212 43),(R (R (R Z7173 u16 16) u80 80) u82 82),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7659 u64 64) u88 88),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4848 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1603 87),(R (R Z6254 u16 16) u80 80),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2330 45),(R (R (R Z7303 u16 16) u80 80) u82 82),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z7819,Z3319,Z3319⟩⟩,⟨⟨Z1009,Z5203,Z1009,Z1009⟩,⟨(R u107 Z1827 107),(R (R Z6771 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2574 u82 82),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z2574 u82 82),(R Z2574 u82 82)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1084 87),Z5281,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1880,(R (R Z6828 u64 64) u88 88),Z1880,Z1880⟩,⟨Z2651,(R Z7419 u82 82),Z2651,Z2651⟩⟩,⟨⟨Z194,Z4214,Z194,Z194⟩,⟨(R u26 Z1311 26),(R (R Z5678 u62 62) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2063,(R (R Z6980 u70 70) u88 88),Z2063,Z2063⟩,⟨Z2844,Z7534,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4688 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),(R (R Z5821 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2239 107),(R (R Z7201 u64 64) u82 82),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3097 124),Z7691,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z776,(R (R (R Z4881 u8 8) u62 62) u126 126),Z776,Z776⟩,⟨Z1630,(R Z6330 u82 82),Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7338 u16 16) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,Z5353,Z1109,Z1109⟩,⟨(R u109 Z1936 109),(R Z6910 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R Z7436 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4308 u62 62) u126 126),Z300,Z300⟩,⟨(R u26 Z1327 26),Z5721,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2090,(R (R Z7015 u64 64) u70 70),Z2090,Z2090⟩,⟨Z2877,Z7593,Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),(R Z4742 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1513,(R (R Z5868 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u107 Z2275 107),Z7249,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨(R u87 Z967 87),Z4932,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1677 u80 80) u88 88),Z6494,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1188 87),(R (R Z5388 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1993 u70 70),(R (R Z6932 u70 70) u82 82),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2776,(R (R Z7460 u64 64) u82 82),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z342 87),Z4520,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1394,Z5756,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7070 u82 82) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7644 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z631 45),(R Z4788 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1573,(R Z6066 u70 70),Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z7288,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3261,(R Z7781 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z996,(R (R Z5027 u62 62) u126 126),Z996,Z996⟩,⟨Z1774,(R Z6652 u64 64),Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R (R Z7374 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3578⟩⟩,⟨⟨⟨Z178,(R Z4032 u8 8),Z178,Z178⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z5471 u62 62) u126 126),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2038,(R (R Z6958 u64 64) u70 70),Z2038,Z2038⟩,⟨Z2815,(R Z7484 u82 82),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z449 65),Z4600,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1415 26),Z5785,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),(R (R Z7180 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),(R (R Z7666 u64 64) u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4857 u8 8) u62 62) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u87 Z1607 87),(R (R Z6264 u16 16) u80 80),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2357 109),(R (R (R Z7308 u16 16) u80 80) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,Z7835,Z3324,Z3324⟩⟩,⟨⟨Z1025,(R (R Z5220 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1837,(R Z6779 u82 82),Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1097,(R (R Z5290 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1885,Z6851,Z1885,Z1885⟩,⟨(R u124 Z2665 124),(R (R Z7424 u82 82) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z231 65),Z4236,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1315 26),(R (R Z5700 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2076,(R (R Z6991 u64 64) u70 70),Z2076,Z2076⟩,⟨Z2853,Z7552,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4703 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1489,(R (R Z5833 u62 62) u126 126),Z1489,Z1489⟩,⟨(R u43 Z2243 43),(R Z7228 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3101 124),Z7700,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6342 u82 82),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z5363,Z1113,Z1113⟩,⟨Z1959,(R (R Z6916 u64 64) u70 70),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7443 u64 64) u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z4356,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1360,Z5734,Z1360,Z1360⟩,⟨Z2094,(R Z7023 u70 70),Z2094,Z2094⟩,⟨Z2887,(R Z7604 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z599,(R Z4747 u8 8),Z599,Z599⟩,⟨Z1517,(R Z5984 u88 88),Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z7255,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3236 u64 64),(R Z7747 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4943,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6526,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1192 87),Z5397,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2002,(R (R Z6936 u70 70) u82 82),Z2002,Z2002⟩,⟨Z2783,(R Z7466 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4548 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1399,Z5763,Z1399,Z1399⟩,⟨Z2177,(R Z7109 u88 88),Z2177,Z2177⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7648 u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4794 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1579,Z6202,Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R (R (R (R Z7295 u16 16) u80 80) u82 82) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3296 124),(R Z7793 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1001,Z5046,Z1001,Z1001⟩,⟨Z1780,(R Z6708 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩⟩,⟨⟨⟨Z182,Z4060,Z182,Z182⟩,⟨(R u26 Z1255 26),(R (R Z5497 u62 62) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2046,(R Z6962 u70 70),Z2046,Z2046⟩,⟨(R u87 Z2820 87),(R (R Z7488 u64 64) u82 82),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4616 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1424 26),Z5792,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2226 107),(R Z7189 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3082 124),(R Z7673 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z724,(R Z4863 u8 8),Z724,Z724⟩,⟨Z1611,(R (R Z6301 u82 82) u88 88),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7314 u16 16) u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3337,(R Z7841 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),(R (R Z5256 u62 62) u126 126),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1856,(R Z6786 u82 82),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z7402 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29333 ok29333)
