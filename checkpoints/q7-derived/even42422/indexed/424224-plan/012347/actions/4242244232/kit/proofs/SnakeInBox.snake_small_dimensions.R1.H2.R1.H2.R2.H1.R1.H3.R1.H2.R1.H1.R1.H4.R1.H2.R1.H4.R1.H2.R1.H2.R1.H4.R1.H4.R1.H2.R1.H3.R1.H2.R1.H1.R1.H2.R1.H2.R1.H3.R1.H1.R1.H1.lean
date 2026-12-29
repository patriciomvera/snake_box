import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26329 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 7259544870211600) (lf 3589) (lf 3589)) (node (lf 21650813585) (lf 16789062871048) (lf 21650813585) (lf 21650813585)) (node (lf 66944671) (lf 12942099642410) (lf 66944671) (lf 66944671)) (lf 118479)) (node (node (lf 27017941639) (lf 24469072926) (lf 27017941639) (lf 27017941639)) (node (lf 14105727525) (lf 6626088192068620) (lf 14105727525) (lf 14105727525)) (lf 5984022775292528652) (lf 130811)) (node (node (lf 27829019279) (lf 27701320776) (lf 27829019279) (lf 27829019279)) (node (lf 6589012521) (lf 6274108103346196) (lf 6589012521) (lf 6589012521)) (lf 126687) (lf 198961)) (node (node (lf 77335) (lf 55394352) (lf 77335) (lf 77335)) (node (lf 8470687271) (lf 13494292351036) (lf 8470687271) (lf 8470687271)) (lf 58043085) (lf 205711))) (node (node (node (lf 83595) (lf 7895062595801104) (lf 83595) (lf 83595)) (node (lf 91811) (lf 11700585649160) (lf 91811) (lf 91811)) (node (lf 30789702341) (lf 25253935152) (lf 30789702341) (lf 30789702341)) (lf 31779413)) (node (node (lf 7048439728771718) (lf 26887622696) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 5372023466279846922) (lf 18817769484) (lf 5372023466279846922) (lf 5372023466279846922)) (lf 54367887) (lf 201607)) (node (node (lf 6581132809) (lf 34146942036) (lf 6581132809) (lf 6581132809)) (node (lf 32662973107) (lf 12251952079892) (lf 32662973107) (lf 32662973107)) (lf 59093717) (lf 197951)) (node (node (lf 7656975881) (lf 29973585956) (lf 7656975881) (lf 7656975881)) (node (lf 16255315497) (lf 6626366291203108) (lf 16255315497) (lf 16255315497)) (lf 30257297568) (lf 213375))) (node (node (node (lf 51712645) (lf 30104666136) (lf 51712645) (lf 51712645)) (node (lf 8034429470852228) (lf 16785836384264) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 60658375) (lf 16792815695928) (lf 60658375) (lf 60658375)) (lf 16868812368052)) (node (node (lf 6047408653) (lf 28499290156) (lf 6047408653) (lf 6047408653)) (node (lf 8200149517) (lf 16786373255180) (lf 8200149517) (lf 8200149517)) (lf 124627) (lf 205077)) (node (node (lf 19498866824) (lf 29966258184) (lf 19498866824) (lf 19498866824)) (node (lf 7126927893) (lf 22053675044) (lf 7126927893) (lf 7126927893)) (lf 42523) (lf 215373)) (node (node (lf 8141339) (lf 58486832) (lf 8141339) (lf 8141339)) (node (lf 50161323) (lf 16789594468388) (lf 50161323) (lf 50161323)) (lf 16661043315874) (lf 45172268))) (node (node (node (lf 52240007) (lf 47212572) (lf 52240007) (lf 52240007)) (node (lf 8104385361822854) (lf 11703822603276) (lf 8104385361822854) (lf 8104385361822854)) (lf 29043821764) (lf 31780409)) (node (node (lf 73231) (lf 26890768436) (lf 73231) (lf 73231)) (node (lf 8468586023) (lf 16786641674254) (lf 8468586023) (lf 8468586023)) (lf 61017) (lf 220447)) (node (node (lf 4973805503337735172) (lf 16797519636492) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 24340417173) (lf 13491876431914) (lf 24340417173) (lf 24340417173)) (lf 104091) (lf 210267)) (node (node (lf 10069194215795726) (lf 9638992943112) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 16013853) (lf 22307434534) (lf 16013853) (lf 16013853)) (lf 126695) (lf 58820192)))) (node (node (node (node (lf 34315) (lf 23391656976) (lf 34315) (lf 34315)) (node (lf 21650550928) (lf 11288262494216) (lf 21650550928) (lf 21650550928)) (node (lf 17480430476446) (lf 13491861751850) (lf 17480430476446) (lf 17480430476446)) (lf 106159)) (node (node (lf 27015844485) (lf 28495620126) (lf 27015844485) (lf 27015844485)) (node (lf 7663276553) (lf 6274519346467852) (lf 7663276553) (lf 7663276553)) (lf 53843653) (lf 59965)) (node (node (lf 27824823943) (lf 34143796296) (lf 27824823943) (lf 27824823943)) (node (lf 10699422554935312) (lf 11289879398420) (lf 10699422554935312) (lf 10699422554935312)) (lf 126615) (lf 199987)) (node (node (lf 40185491) (lf 29979918396) (lf 40185491) (lf 40185491)) (node (lf 25683644055) (lf 25543364670) (lf 25683644055) (lf 25683644055)) (lf 65119) (lf 203659))) (node (node (node (lf 68101) (lf 17062862796824) (lf 68101) (lf 68101)) (node (lf 5263725831013024772) (lf 18274607112) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 30791801541) (lf 26333972528) (lf 30791801541) (lf 30791801541)) (lf 6705586425683814452)) (node (node (lf 11278859) (lf 30108860456) (lf 11278859) (lf 11278859)) (node (lf 45438603) (lf 8597237677450252) (lf 45438603) (lf 45438603)) (lf 13040393805) (lf 222127)) (node (node (lf 10876099081) (lf 8953903038656608) (lf 10876099081) (lf 10876099081)) (node (lf 48064147) (lf 13488899518484) (lf 48064147) (lf 48064147)) (lf 59093705) (lf 198981)) (node (node (lf 9857679021583380) (lf 29974093862) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16255308313) (lf 22026412068) (lf 16255308313) (lf 16255308313)) (lf 54887) (lf 221567))) (node (node (node (lf 43330181) (lf 12528165338140) (lf 43330181) (lf 43330181)) (node (lf 5299825684777029154) (lf 9776968768524) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 102985) (lf 32779587640) (lf 102985) (lf 102985)) (lf 33353271)) (node (node (lf 4829408839209325572) (lf 24204830766) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 45438629) (lf 21512089614) (lf 45438629) (lf 45438629)) (lf 6128983214411523140) (lf 217369)) (node (node (lf 13380115) (lf 29972568076) (lf 13380115) (lf 13380115)) (node (lf 8202250773) (lf 13491071125540) (lf 8202250773) (lf 8202250773)) (lf 114397) (lf 215375)) (node (node (lf 79507) (lf 29980392496) (lf 79507) (lf 79507)) (node (lf 47011483) (lf 8597928093448228) (lf 47011483) (lf 47011483)) (lf 27576869) (lf 51210292))) (node (node (node (lf 70153) (lf 52465692) (lf 70153) (lf 70153)) (node (lf 6587436581) (lf 13490529011724) (lf 6587436581) (lf 6587436581)) (lf 29043821704) (lf 16271069753)) (node (node (lf 10611335695) (lf 30112006196) (lf 10611335695) (lf 10611335695)) (node (lf 10629947433176078) (lf 12938347837454) (lf 10629947433176078) (lf 10629947433176078)) (lf 36375) (lf 204069)) (node (node (lf 28628560531) (lf 15347297571854) (lf 28628560531) (lf 28628560531)) (node (lf 32932981413) (lf 41971760) (lf 32932981413) (lf 32932981413)) (lf 25475669) (lf 211297)) (node (node (lf 5155429569463331854) (lf 9639001331720) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 97855) (lf 8598065800838182) (lf 97855) (lf 97855)) (lf 60657319) (lf 66684542)))) (node (node (node (node (lf 75397) (lf 8738250581634064) (lf 75397) (lf 75397)) (node (lf 30107054224) (lf 11288275077128) (lf 30107054224) (lf 30107054224)) (node (lf 104131) (lf 23911752752) (lf 104131) (lf 104131)) (lf 124531)) (node (node (lf 22722978441) (lf 23129511976) (lf 22722978441) (lf 22722978441)) (node (lf 22726658697) (lf 11701128811532) (lf 22726658697) (lf 22726658697)) (lf 58038925) (lf 33353279)) (node (node (lf 7259957204161670) (lf 33339535436) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 20897309675536) (lf 11702187873300) (lf 20897309675536) (lf 20897309675536)) (lf 23374409) (lf 214327)) (node (node (lf 41758355) (lf 58540136) (lf 41758355) (lf 41758355)) (node (lf 16930540709014) (lf 32791128168) (lf 16930540709014) (lf 16930540709014)) (lf 130783) (lf 199555))) (node (node (node (lf 9705989) (lf 23393754136) (lf 9705989) (lf 9705989)) (node (lf 30781297317) (lf 18274611208) (lf 30781297317) (lf 30781297317)) (node (lf 8036082504795268) (lf 23918047282) (lf 8036082504795268) (lf 8036082504795268)) (lf 33484557013)) (node (node (lf 44898955) (lf 6345167264046124) (lf 44898955) (lf 44898955)) (node (lf 6588487205) (lf 16786373242892) (lf 6588487205) (lf 6588487205)) (lf 13040393745) (lf 206093)) (node (node (lf 9575649051678728) (lf 15346759126024) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 92725) (lf 12939146852372) (lf 92725) (lf 92725)) (lf 56988313) (lf 209221)) (node (node (lf 21649239689) (lf 28364533802) (lf 21649239689) (lf 21649239689)) (node (lf 50166451) (lf 16789594464292) (lf 50166451) (lf 50166451)) (lf 118501) (lf 42807320))) (node (node (node (lf 69127) (lf 14589757504540) (lf 69127) (lf 69127)) (node (lf 23532490375) (lf 9776977157132) (lf 23532490375) (lf 23532490375)) (node (lf 14114132549) (lf 25260236860) (lf 14114132549) (lf 14114132549)) (lf 65400503)) (node (node (lf 27552717445) (lf 27426068526) (lf 27552717445) (lf 27552717445)) (node (lf 49633957) (lf 6625951021549582) (lf 49633957) (lf 49633957)) (lf 32941386389) (lf 215325)) (node (node (lf 7400970914441363) (lf 14522663326732) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15718443541) (lf 22322110502) (lf 15718443541) (lf 15718443541)) (lf 113307) (lf 212309)) (node (node (lf 8194894349) (lf 58499120) (lf 8194894349) (lf 8194894349)) (node (lf 17205419926682) (lf 6626366559638566) (lf 17205419926682) (lf 17205419926682)) (lf 125669) (lf 52528712))) (node (node (node (lf 9808654857) (lf 58769436) (lf 9808654857) (lf 9808654857)) (node (lf 7663276583) (lf 11288797267980) (lf 7663276583) (lf 7663276583)) (lf 54368971) (lf 33484826840)) (node (node (lf 21378702987) (lf 26891292726) (lf 21378702987) (lf 21378702987)) (node (lf 25681548943) (lf 21513658388) (lf 25681548943) (lf 25681548943)) (lf 114393) (lf 200999)) (node (node (lf 28635902613) (lf 29972572180) (lf 28635902613) (lf 28635902613)) (node (lf 16792832795812) (lf 32791128112) (lf 16792832795812) (lf 16792832795812)) (lf 24422989) (lf 220075)) (node (node (lf 25677872783) (lf 6624438387743752) (lf 25677872783) (lf 25677872783)) (node (lf 17062190623) (lf 12942094393386) (lf 17062190623) (lf 17062190623)) (lf 6489412817325690920) (lf 37763088)))) (node (node (node (node (lf 75399) (lf 28491950096) (lf 75399) (lf 75399)) (node (lf 26147) (lf 11425707740168) (lf 26147) (lf 26147)) (node (lf 5840188786643076100) (lf 21000240) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 64349875)) (node (node (lf 5921439234722948) (lf 7259960408300584) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 44387464) (lf 12938067861516) (lf 44387464) (lf 44387464)) (lf 6020121941324106766) (lf 65121)) (node (node (lf 74257) (lf 33340059726) (lf 74257) (lf 74257)) (node (lf 10774259140945442) (lf 12939141603348) (lf 10774259140945442) (lf 10774259140945442)) (lf 25473561) (lf 205113)) (node (node (lf 48049799) (lf 29973569572) (lf 48049799) (lf 48049799)) (node (lf 7664855593) (lf 11429472128036) (lf 7664855593) (lf 7664855593)) (lf 30257033889) (lf 215421))) (node (node (node (lf 18106885) (lf 26883428376) (lf 18106885) (lf 18106885)) (node (lf 30783396517) (lf 12937542531080) (lf 30783396517) (lf 30783396517)) (node (lf 20746823) (lf 23918059570) (lf 20746823) (lf 20746823)) (lf 17075377129684)) (node (node (lf 53288587) (lf 24472742956) (lf 53288587) (lf 53288587)) (node (lf 6051088909) (lf 8597924872222732) (lf 6051088909) (lf 6051088909)) (lf 13040390673) (lf 216337)) (node (node (lf 21647138441) (lf 29966233608) (lf 21647138441) (lf 21647138441)) (node (lf 15718443571) (lf 13488902670356) (lf 15718443571) (lf 15718443571)) (lf 63069) (lf 216393)) (node (node (lf 14864921996436) (lf 28364546090) (lf 14864921996436) (lf 14864921996436)) (node (lf 49637019) (lf 8597240898675748) (lf 49637019) (lf 49637019)) (lf 124647) (lf 34142485532))) (node (node (node (lf 37556871) (lf 17477328719900) (lf 37556871) (lf 37556871)) (node (lf 31052357287) (lf 10189285632012) (lf 31052357287) (lf 31052357287)) (node (lf 5912387943877872708) (lf 26333978692) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 66973367)) (node (node (lf 7189451020506244) (lf 33331671086) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 89647) (lf 11701390955534) (lf 89647) (lf 89647)) (lf 8600134121530516) (lf 213279)) (node (node (lf 11416121877) (lf 15349712975884) (lf 11416121877) (lf 11416121877)) (node (lf 15717386773) (lf 22322139174) (lf 15717386773) (lf 15717386773)) (lf 108235) (lf 221525)) (node (node (lf 9998691925767180) (lf 29979877436) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 96829) (lf 22307430438) (lf 96829) (lf 96829)) (lf 64342693) (lf 54101582))) (node (node (node (lf 4758337233298133508) (lf 22590017566) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14107824679) (lf 11288805656588) (lf 14107824679) (lf 14107824679)) (lf 105037) (lf 65400024)) (node (node (lf 23526186631) (lf 30112530486) (lf 23526186631) (lf 23526186631)) (node (lf 50159271) (lf 21513674772) (lf 50159271) (lf 50159271)) (lf 108231) (lf 197931)) (node (node (lf 14592728181394) (lf 29973626916) (lf 14592728181394) (lf 14592728181394)) (node (lf 93751) (lf 25274906680) (lf 93751) (lf 93751)) (lf 24418845) (lf 201065)) (node (node (lf 7824008820896918) (lf 21510516744) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 50163359) (lf 16790399770666) (lf 50163359) (lf 50163359)) (lf 117421) (lf 6133644954980368))))) (node (node (node (node (node (lf 5639) (lf 7892863572529168) (lf 5639) (lf 5639)) (node (lf 30241275545) (lf 5851894024521736) (lf 30241275545) (lf 30241275545)) (node (lf 25683648159) (lf 12942105933866) (lf 25683648159) (lf 25683648159)) (lf 118447)) (node (node (lf 27022135943) (lf 26885001246) (lf 27022135943) (lf 27022135943)) (node (lf 7661177353) (lf 6907563170876428) (lf 7661177353) (lf 7661177353)) (lf 11686719445829644) (lf 128755)) (node (node (lf 23529856651) (lf 28506630216) (lf 23529856651) (lf 23529856651)) (node (lf 6589012497) (lf 11289873106964) (lf 6589012497) (lf 6589012497)) (lf 114327) (lf 201009)) (node (node (lf 8139287) (lf 58540080) (lf 8139287) (lf 8139287)) (node (lf 15988453943) (lf 25274916924) (lf 15988453943) (lf 15988453943)) (lf 30122813644) (lf 218023))) (node (node (node (lf 99979) (lf 8740312165951504) (lf 99979) (lf 99979)) (node (lf 84517) (lf 18268315656) (lf 84517) (lf 84517)) (node (lf 30791799493) (lf 25260226608) (lf 30791799493) (lf 30791799493)) (lf 31779381)) (node (node (lf 7048439728771716) (lf 27424495656) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10492233063875594) (lf 16786373238796) (lf 10492233063875594) (lf 10492233063875594)) (lf 54365839) (lf 203659)) (node (node (lf 10876100105) (lf 33344778336) (lf 10876100105) (lf 10876100105)) (node (lf 47539859) (lf 8597238751192084) (lf 47539859) (lf 47539859)) (lf 56994505) (lf 201023)) (node (node (lf 7656974857) (lf 29973598244) (lf 7656974857) (lf 7656974857)) (node (lf 16255315481) (lf 11704343745572) (lf 16255315481) (lf 16255315481)) (lf 30257295520) (lf 215423))) (node (node (node (lf 39131781) (lf 33325903896) (lf 39131781) (lf 39131781)) (node (lf 85543) (lf 11014211902476) (lf 85543) (lf 85543)) (node (lf 52792967) (lf 16793084132408) (lf 52792967) (lf 52792967)) (lf 17075373451444)) (node (node (lf 10342375949) (lf 30109909036) (lf 10342375949) (lf 10342375949)) (node (lf 8199096845) (lf 6624851509913614) (lf 8199096845) (lf 8199096845)) (lf 108179) (lf 211225)) (node (node (lf 21512920204) (lf 9776977943564) (lf 21512920204) (lf 21512920204)) (node (lf 15717393957) (lf 12254120535076) (lf 15717393957) (lf 15717393957)) (lf 38427) (lf 216397)) (node (node (lf 41760403) (lf 25254721584) (lf 41760403) (lf 41760403)) (node (lf 50161307) (lf 6909078220601380) (lf 50161307) (lf 50161307)) (lf 117349) (lf 51206188))) (node (node (node (lf 43855495) (lf 17066620905500) (lf 43855495) (lf 43855495)) (node (lf 8104935117636742) (lf 21511561228) (lf 8104935117636742) (lf 8104935117636742)) (lf 14870436743304) (lf 16271594041)) (node (node (lf 4165213707) (lf 27427641396) (lf 4165213707) (lf 4165213707)) (node (lf 6589009423) (lf 19079917582) (lf 6589009423) (lf 6589009423)) (lf 45591) (lf 198949)) (node (node (lf 4974933052512019460) (lf 29972569102) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 32930883237) (lf 22858997802) (lf 32930883237) (lf 32930883237)) (lf 128667) (lf 212315)) (node (node (lf 10069198377858070) (lf 9638995040264) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 21723555584028) (lf 6909078489036838) (lf 21723555584028) (lf 21723555584028)) (lf 118471) (lf 65095288)))) (node (node (node (node (lf 4650039322884967428) (lf 24196966416) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30107057304) (lf 6625950216243208) (lf 30107057304) (lf 30107057304)) (node (lf 35395) (lf 22844317738) (lf 35395) (lf 35395)) (lf 66965167)) (node (node (lf 22722974341) (lf 30106239006) (lf 22722974341) (lf 22722974341)) (node (lf 14107828777) (lf 11701116228620) (lf 14107828777) (lf 14107828777)) (lf 53843597) (lf 47677)) (node (node (lf 27829026447) (lf 27702369356) (lf 27829026447) (lf 27829026447)) (node (lf 20897309677608) (lf 8596276678510612) (lf 20897309677608) (lf 20897309677608)) (lf 8670640303869078) (lf 202035)) (node (node (lf 41759383) (lf 29980442686) (lf 41759383) (lf 41759383)) (node (lf 33201942183) (lf 26348658756) (lf 33201942183) (lf 33201942183)) (lf 48671) (lf 213369))) (node (node (node (lf 9703941) (lf 21246262296) (lf 9703941) (lf 9703941)) (node (lf 5263726380768838660) (lf 18280898568) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 30791797381) (lf 27303984) (lf 30791797381) (lf 30791797381)) (lf 33484564181)) (node (node (lf 11279883) (lf 33330098216) (lf 11279883) (lf 11279883)) (node (lf 45962891) (lf 12938067865612) (lf 45962891) (lf 45962891)) (lf 10892384785) (lf 206089)) (node (node (lf 10884489741) (lf 15343269451784) (lf 10884489741) (lf 10884489741)) (node (lf 63794867) (lf 19885223956) (lf 63794867) (lf 63794867)) (lf 65389273) (lf 200005)) (node (node (lf 5047131659050690568) (lf 28364529706) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 10981448363298840) (lf 12941289087012) (lf 10981448363298840) (lf 10981448363298840)) (lf 58983) (lf 11566787350544))) (node (node (node (lf 51718789) (lf 41434140) (lf 51718789) (lf 51718789)) (node (lf 5299825134215644166) (lf 6272595201104908) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 9816541705) (lf 8598068753628220) (lf 9816541705) (lf 9816541705)) (lf 65400563)) (node (node (lf 4830535838627795972) (lf 24473267246) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 49633963) (lf 12940773718030) (lf 49633963) (lf 49633963)) (lf 6128138514200037396) (lf 220441)) (node (node (lf 39660179) (lf 14521858017292) (lf 39660179) (lf 39660179)) (node (lf 15719494197) (lf 22053691428) (lf 15719494197) (lf 15719494197)) (lf 113363) (lf 216399)) (node (node (lf 79499) (lf 28371355696) (lf 79499) (lf 79499)) (node (lf 65889963) (lf 13491050154020) (lf 65889963) (lf 65889963)) (lf 30722629) (lf 47793718))) (node (node (node (lf 5509489161) (lf 53516316) (lf 5509489161) (lf 5509489161)) (node (lf 7661178405) (lf 21511577612) (lf 7661178405) (lf 7661178405)) (lf 29043820680) (lf 31773241)) (node (node (lf 10615529999) (lf 33333243956) (lf 10615529999) (lf 10615529999)) (node (lf 25681548967) (lf 13075780500494) (lf 25681548967) (lf 25681548967)) (lf 60951) (lf 207141)) (node (node (lf 28635900563) (lf 29967802382) (lf 28635900563) (lf 28635900563)) (node (lf 32932981397) (lf 25274906672) (lf 32932981397) (lf 32932981397)) (lf 25475661) (lf 213345)) (node (node (lf 21650814607) (lf 11014210853896) (lf 21650814607) (lf 21650814607)) (node (lf 8470158879) (lf 22307446822) (lf 8470158879) (lf 8470158879)) (lf 16267907625) (lf 15420854419534)))) (node (node (node (node (lf 83589) (lf 26881331216) (lf 83589) (lf 83589)) (node (lf 18979) (lf 11425699351560) (lf 18979) (lf 18979)) (node (lf 100933) (lf 23918044208) (lf 100933) (lf 100933)) (lf 30729779)) (node (node (lf 27017945737) (lf 7470929203451944) (lf 27017945737) (lf 27017945737)) (node (lf 22726396040) (lf 8596687921632268) (lf 22726396040) (lf 22726396040)) (lf 15145852569740) (lf 13449173917023294)) (node (node (lf 7259959083474570) (lf 34144844876) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 20897309151248) (lf 6626364143719444) (lf 20897309151248) (lf 20897309151248)) (lf 31765077) (lf 220471)) (node (node (lf 48049811) (lf 32807665780) (lf 48049811) (lf 48049811)) (node (lf 16929599868054) (lf 11429457447972) (lf 16929599868054) (lf 16929599868054)) (lf 114335) (lf 201607))) (node (node (node (lf 18094597) (lf 24199063576) (lf 18094597) (lf 18094597)) (node (lf 24337795717) (lf 18280902664) (lf 24337795717) (lf 24337795717)) (node (lf 8036632260609156) (lf 16791473516594) (lf 8036632260609156) (lf 8036632260609156)) (lf 33484556981)) (node (node (lf 53287563) (lf 23398997036) (lf 53287563) (lf 53287563)) (node (lf 8200149547) (lf 6909074999375884) (lf 8200149547) (lf 8200149547)) (lf 13040392777) (lf 206095)) (node (node (lf 9575653213215756) (lf 14522662278152) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8202250803) (lf 8597925945964564) (lf 8202250803) (lf 8202250803)) (lf 65385113) (lf 211273)) (node (node (lf 21649238665) (lf 14525087119402) (lf 21649238665) (lf 21649238665)) (node (lf 50166443) (lf 12254093272100) (lf 50166443) (lf 50166443)) (lf 124645) (lf 51195928))) (node (node (node (lf 3936775) (lf 17063668104220) (lf 3936775) (lf 3936775)) (node (lf 31050257063) (lf 9776983448588) (lf 31050257063) (lf 31050257063)) (node (lf 10890807817) (lf 16792815706172) (lf 10890807817) (lf 10890807817)) (lf 66973427)) (node (node (lf 27560059533) (lf 27694505006) (lf 27560059533) (lf 27560059533)) (node (lf 45435533) (lf 6626088460504078) (lf 45435533) (lf 45435533)) (lf 32939281045) (lf 217373)) (node (node (lf 76309) (lf 28356665356) (lf 76309) (lf 76309)) (node (lf 8201194005) (lf 22322114598) (lf 8201194005) (lf 8201194005)) (lf 114379) (lf 214357)) (node (node (lf 9996488740972556) (lf 58511408) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17205419922586) (lf 22294847526) (lf 17205419922586) (lf 17205419922586)) (lf 117445) (lf 53560908))) (node (node (node (lf 4757210232804084740) (lf 65073180) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6587436553) (lf 6274107029604364) (lf 6587436553) (lf 6587436553)) (lf 53843595) (lf 65400052)) (node (node (lf 23526186635) (lf 27428165686) (lf 23526186635) (lf 23526186635)) (node (lf 50159275) (lf 12253580518420) (lf 50159275) (lf 50159275)) (lf 111303) (lf 202023)) (node (node (lf 28635900549) (lf 14522665423892) (lf 28635900549) (lf 28635900549)) (node (lf 16792832795796) (lf 23932727346) (lf 16792832795796) (lf 16792832795796)) (lf 47701) (lf 221537)) (node (node (lf 25677346447) (lf 9776440286216) (lf 25677346447) (lf 25677346447)) (node (lf 21861263498270) (lf 13491852304426) (lf 21861263498270) (lf 21861263498270)) (lf 12674634408824872) (lf 14175560022032)))) (node (node (node (node (lf 83591) (lf 30102568976) (lf 83591) (lf 83591)) (node (lf 84643) (lf 11425714031624) (lf 84643) (lf 84643)) (node (lf 5840189336398889988) (lf 27291696) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 64874163)) (node (node (lf 7047339141565572) (lf 7893279110618152) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 44386440) (lf 13075507339276) (lf 44386440) (lf 44386440)) (lf 11758050666648590) (lf 33354337)) (node (node (lf 2285640201) (lf 34145369166) (lf 2285640201) (lf 2285640201)) (node (lf 5516420680164066322) (lf 12251945788436) (lf 5516420680164066322) (lf 5516420680164066322)) (lf 31765065) (lf 198973)) (node (node (lf 6414433838244998) (lf 29973573668) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664855577) (lf 11704335356964) (lf 7664855577) (lf 7664855577)) (lf 30257297624) (lf 219517))) (node (node (node (lf 37032581) (lf 27420301336) (lf 37032581) (lf 37032581)) (node (lf 8034429471640226) (lf 13074975194120) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 27038279) (lf 16791473541170) (lf 27038279) (lf 27038279)) (lf 17075377129652)) (node (node (lf 53302923) (lf 26888671276) (lf 53302923) (lf 53302923)) (node (lf 8199099917) (lf 13075512065036) (lf 8199099917) (lf 8199099917)) (lf 43603) (lf 220433)) (node (node (lf 21647137417) (lf 28355633160) (lf 21647137417) (lf 21647137417)) (node (lf 8201201189) (lf 16787446997012) (lf 8201201189) (lf 8201201189)) (lf 47643) (lf 221513)) (node (node (lf 14863981684872) (lf 28364558378) (lf 14863981684872) (lf 14863981684872)) (node (lf 65895091) (lf 12941289091108) (lf 65895091) (lf 65895091)) (lf 118467) (lf 42810398))) (node (node (node (lf 43848327) (lf 45111324) (lf 43848327) (lf 43848327)) (node (lf 31052353159) (lf 6624851241478156) (lf 31052353159) (lf 31052353159)) (node (lf 5911824443228325896) (lf 16793889448004) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 64868023)) (node (node (lf 14041896524426) (lf 34136980526) (lf 14041896524426) (lf 14041896524426)) (node (lf 6589011495) (lf 19073622030) (lf 6589011495) (lf 6589011495)) (lf 8599858840176788) (lf 215327)) (node (node (lf 11415071237) (lf 28356681740) (lf 11415071237) (lf 11415071237)) (node (lf 25414690469) (lf 22858981418) (lf 25414690469) (lf 25414690469)) (lf 128723) (lf 210263)) (node (node (lf 5119330265992800268) (lf 5005819820644360) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8201198109) (lf 16789862899750) (lf 8201198109) (lf 8201198109)) (lf 60132005) (lf 55658068))) (node (node (node (lf 20573393543) (lf 23126890526) (lf 20573393543) (lf 20573393543)) (node (lf 14103629321) (lf 11288811948044) (lf 14103629321) (lf 14103629321)) (lf 10354461197) (lf 65399000)) (node (node (lf 27821153927) (lf 33333768246) (lf 27821153927) (lf 27821153927)) (node (lf 45960847) (lf 21513687060) (lf 45960847) (lf 45960847)) (lf 126675) (lf 199979)) (node (node (lf 7471476828873860) (lf 29974151206) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8470687283) (lf 41984056) (lf 8470687283) (lf 8470687283)) (lf 47645) (lf 202089)) (node (node (lf 7824008820896910) (lf 12940772145160) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 66944695) (lf 12254911161386) (lf 66944695) (lf 66944695)) (lf 105133) (lf 22586347536))))) (node (node (node (node (node (lf 9735) (lf 6133919832889360) (lf 9735) (lf 9735)) (node (lf 30241275537) (lf 5992631513925640) (lf 30241275537) (lf 30241275537)) (node (lf 34275683999) (lf 8597928898754602) (lf 34275683999) (lf 34275683999)) (lf 130767)) (node (node (lf 20573393541) (lf 27421874206) (lf 20573393541) (lf 20573393541)) (node (lf 14107824677) (lf 11426244611084) (lf 14107824677) (lf 14107824677)) (lf 11687544482993164) (lf 63037)) (node (node (lf 27824823947) (lf 30117249096) (lf 27824823947) (lf 27824823947)) (node (lf 6589010449) (lf 6625951826855956) (lf 6589010449) (lf 6589010449)) (lf 126663) (lf 203057)) (node (node (lf 14430743) (lf 58540088) (lf 14430743) (lf 14430743)) (node (lf 5588619561984085014) (lf 25274929212) (lf 5588619561984085014) (lf 5588619561984085014)) (lf 49759) (lf 199029))) (node (node (node (lf 99987) (lf 10878086297624) (lf 99987) (lf 99987)) (node (lf 5262036981152760836) (lf 12937530990600) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 28641168005) (lf 16792815695920) (lf 28641168005) (lf 28641168005)) (lf 16271059509)) (node (node (lf 71179) (lf 27692932136) (lf 71179) (lf 71179)) (node (lf 45963947) (lf 12250872046604) (lf 45963947) (lf 45963947)) (lf 15283559959694) (lf 204035)) (node (node (lf 10884489743) (lf 34150087776) (lf 10884489743) (lf 10884489743)) (node (lf 63793843) (lf 12939141607444) (lf 63793843) (lf 63793843)) (lf 65385173) (lf 209815)) (node (node (lf 9855475836790792) (lf 14522670142502) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 7664325145) (lf 11704350037028) (lf 7664325145) (lf 7664325145)) (lf 52837) (lf 217471))) (node (node (node (lf 43326085) (lf 34131213336) (lf 43326085) (lf 43326085)) (node (lf 7394316839) (lf 5780013988191244) (lf 7394316839) (lf 7394316839)) (node (lf 54365831) (lf 26333972536) (lf 54365831) (lf 54365831)) (lf 126583)) (node (node (lf 10346570253) (lf 33331146796) (lf 10346570253) (lf 10346570253)) (node (lf 25412589221) (lf 10189562456078) (lf 25412589221) (lf 25412589221)) (lf 109141) (lf 213273)) (node (node (lf 21512920200) (lf 15343538936844) (lf 21512920200) (lf 21512920200)) (node (lf 15717393941) (lf 22053679140) (lf 15717393941) (lf 15717393941)) (lf 63003) (lf 210255)) (node (node (lf 41760395) (lf 28369254448) (lf 41760395) (lf 41760395)) (node (lf 50157211) (lf 12941294336036) (lf 50157211) (lf 50157211)) (lf 30724709) (lf 45696558))) (node (node (node (lf 52252295) (lf 47737884) (lf 52252295) (lf 52252295)) (node (lf 8104935922943110) (lf 21511565324) (lf 8104935922943110) (lf 8104935922943110)) (lf 27029768328) (lf 31779433)) (node (node (lf 4165213703) (lf 27696077876) (lf 4165213703) (lf 4165213703)) (node (lf 8468585999) (lf 6909075267811342) (lf 8468585999) (lf 8468585999)) (lf 42567) (lf 199973)) (node (node (lf 4974933053048890372) (lf 15346760698894) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32930883221) (lf 22859010090) (lf 32930883221) (lf 32930883221)) (lf 8811378329097370) (lf 215387)) (node (node (lf 10069198377858062) (lf 6624300948789256) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 49638061) (lf 12941562771494) (lf 49638061) (lf 49638061)) (lf 118439) (lf 65111672)))) (node (node (node (node (lf 69253) (lf 8738113142679568) (lf 69253) (lf 69253)) (node (lf 30107057296) (lf 6907425195051016) (lf 30107057296) (lf 30107057296)) (node (lf 101059) (lf 16790399799338) (lf 101059) (lf 101059)) (lf 66952879)) (node (node (lf 27017941637) (lf 33327476766) (lf 27017941637) (lf 27017941637)) (node (lf 14105727497) (lf 6626363069977612) (lf 14105727497) (lf 14105727497)) (lf 58038981) (lf 26129806178364)) (node (node (lf 6132957785691270) (lf 28507678796) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 10699422554935312) (lf 11427312061460) (lf 10699422554935312) (lf 10699422554935312)) (lf 111193) (lf 205107)) (node (node (lf 40185479) (lf 29982015556) (lf 40185479) (lf 40185479)) (node (lf 13081309170838) (lf 41996368) (lf 13081309170838) (lf 13081309170838)) (lf 115423) (lf 214393))) (node (node (node (lf 18092549) (lf 22588444696) (lf 18092549) (lf 18092549)) (node (lf 24338846373) (lf 12250341467144) (lf 24338846373) (lf 24338846373)) (node (lf 8036632798268098) (lf 12943168139314) (lf 8036632798268098) (lf 8036632798268098)) (lf 33484564149)) (node (node (lf 37558923) (lf 34135407656) (lf 37558923) (lf 37558923)) (node (lf 11980319310986) (lf 18811482124) (lf 11980319310986) (lf 11980319310986)) (lf 13040393801) (lf 208137)) (node (node (lf 10884489737) (lf 29972566024) (lf 10884489737) (lf 10884489737)) (node (lf 63792787) (lf 16787446984724) (lf 63792787) (lf 63792787)) (lf 59093657) (lf 204101)) (node (node (lf 9857679021583368) (lf 29975142442) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 10985778093516840) (lf 22032703524) (lf 10985778093516840) (lf 10985778093516840)) (lf 58987) (lf 42803216))) (node (node (node (lf 51726981) (lf 13765120637980) (lf 51726981) (lf 51726981)) (node (lf 5299825683971458054) (lf 9776970865676) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 10890808841) (lf 13494271379516) (lf 10890808841) (lf 10890808841)) (lf 66974455)) (node (node (lf 23257750155) (lf 7471617203530798) (lf 23257750155) (lf 23257750155)) (node (lf 45438605) (lf 21512101902) (lf 45438605) (lf 45438605)) (lf 6128983214411523092) (lf 211229)) (node (node (lf 40708755) (lf 15346491738124) (lf 40708755) (lf 40708755)) (node (lf 7664323093) (lf 22053703716) (lf 7664323093) (lf 7664323093)) (lf 113355) (lf 221519)) (node (node (lf 3899402765) (lf 29981968432) (lf 3899402765) (lf 3899402765)) (node (lf 13081980261530) (lf 13491056445476) (lf 13081980261530) (lf 13081980261530)) (lf 30722597) (lf 51211318))) (node (node (node (lf 9804456457) (lf 54041628) (lf 9804456457) (lf 9804456457)) (node (lf 5513169417) (lf 21511589900) (lf 5513169417) (lf 5513169417)) (lf 104011) (lf 31765049)) (node (node (lf 10615537167) (lf 34138553396) (lf 10615537167) (lf 10615537167)) (node (lf 23533014671) (lf 16786641690638) (lf 23533014671) (lf 23533014671)) (lf 6165082517612825622) (lf 208165)) (node (node (lf 24333593221) (lf 19080716302) (lf 24333593221) (lf 24333593221)) (node (lf 32930876053) (lf 41984048) (lf 32930876053) (lf 32930876053)) (lf 49757) (lf 215393)) (node (node (lf 25677872795) (lf 5991119685426184) (lf 25677872795) (lf 25677872795)) (node (lf 17062194735) (lf 12254897004586) (lf 17062194735) (lf 17062194735)) (lf 12674634408839208) (lf 20438855696)))) (node (node (node (node (lf 99973) (lf 27418204176) (lf 99973) (lf 99973)) (node (lf 20003) (lf 11425701448712) (lf 20003) (lf 20003)) (node (lf 11428729413) (lf 16791473513520) (lf 11428729413) (lf 11428729413)) (lf 64875251)) (node (node (lf 27022140041) (lf 8737566608087080) (lf 27022140041) (lf 27022140041)) (node (lf 44387492) (lf 12250870472716) (lf 44387492) (lf 44387492)) (lf 106063) (lf 17557085600958)) (node (node (lf 7259959083474566) (lf 28508203086) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 91699) (lf 12251944214548) (lf 91699) (lf 91699)) (lf 23374361) (lf 198969)) (node (node (lf 41758343) (lf 14522669618212) (lf 41758343) (lf 41758343)) (node (lf 16930540702870) (lf 11429459545124) (lf 16930540702870) (lf 16930540702870)) (lf 115297) (lf 211325))) (node (node (node (lf 9710085) (lf 7049264343574552) (lf 9710085) (lf 9710085)) (node (lf 30783394469) (lf 6909074462504968) (lf 30783394469) (lf 30783394469)) (node (lf 8036632797480068) (lf 8597929972496434) (lf 8036632797480068) (lf 8036632797480068)) (lf 33484548789)) (node (node (lf 40705675) (lf 8737704583912492) (lf 40705675) (lf 40705675)) (node (lf 6588487181) (lf 12938073110540) (lf 6588487181) (lf 6588487181)) (lf 10891858449) (lf 211217)) (node (node (lf 19499129481) (lf 15347295998984) (lf 19499129481) (lf 19499129481)) (node (lf 7664330277) (lf 13076585806868) (lf 7664330277) (lf 7664330277)) (lf 8741146621743256) (lf 213321)) (node (node (lf 29167530633) (lf 14525355555882) (lf 29167530633) (lf 29167530633)) (node (lf 50166427) (lf 6626916047021092) (lf 50166427) (lf 50166427)) (lf 117443) (lf 83484))) (node (node (node (lf 10228231) (lf 44060700) (lf 10228231) (lf 10228231)) (node (lf 24606232199) (lf 8594763776269324) (lf 24606232199) (lf 24606232199)) (node (lf 14112033289) (lf 16792815718460) (lf 14112033289) (lf 14112033289)) (lf 64874167)) (node (node (lf 11839114384516) (lf 28499814446) (lf 11839114384516) (lf 11839114384516)) (node (lf 49633933) (lf 11701382566926) (lf 49633933) (lf 49633933)) (lf 8600134121530564) (lf 220445)) (node (node (lf 3898878469) (lf 29967278092) (lf 3898878469) (lf 3898878469)) (node (lf 15719492133) (lf 12941583743014) (lf 15719492133) (lf 15719492133)) (lf 128735) (lf 217429)) (node (node (lf 9998687764228108) (lf 32807643184) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17205148865690) (lf 12941557522470) (lf 17205148865690) (lf 17205148865690)) (lf 117413) (lf 53577292))) (node (node (node (lf 4758337232222555140) (lf 66649116) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14105727527) (lf 11288799365132) (lf 14105727527) (lf 14105727527)) (lf 54367883) (lf 33484826840)) (node (node (lf 27821153931) (lf 27696602166) (lf 27821153931) (lf 27821153931)) (node (lf 45962895) (lf 21513662484) (lf 45962895) (lf 45962895)) (lf 126681) (lf 207143)) (node (node (lf 12389946041476) (lf 29969375252) (lf 12389946041476) (lf 12389946041476)) (node (lf 16791892478100) (lf 23932739634) (lf 16791892478100) (lf 16791892478100)) (lf 24422941) (lf 197987)) (node (node (lf 25677344399) (lf 10188757149704) (lf 25677344399) (lf 25677344399)) (node (lf 21869721578526) (lf 22838009898) (lf 21869721578526) (lf 21869721578526)) (lf 12674634408300584) (lf 5921851526102032)))) (node (node (node (node (lf 99975) (lf 33323806736) (lf 99975) (lf 99975)) (node (lf 85667) (lf 11700577260552) (lf 85667) (lf 85667)) (node (lf 5840189336935760900) (lf 32779563056) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 8813030826419378)) (node (node (lf 7048438653193348) (lf 24203257896) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 10488109895271434) (lf 13487825772556) (lf 10488109895271434) (lf 10488109895271434)) (lf 11758050666646542) (lf 62049)) (node (node (lf 6581132813) (lf 30120394836) (lf 6581132813) (lf 6581132813)) (node (lf 10774258872239122) (lf 6626913899537428) (lf 10774258872239122) (lf 10774258872239122)) (lf 23368217) (lf 203069)) (node (node (lf 78361) (lf 14525085546532) (lf 78361) (lf 78361)) (node (lf 16255315509) (lf 6274522567693348) (lf 16255315509) (lf 16255315509)) (lf 15491736383648) (lf 210303))) (node (node (node (lf 39129733) (lf 27688737816) (lf 39129733) (lf 39129733)) (node (lf 8033879178167428) (lf 13487292057608) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 19172871) (lf 13494268229688) (lf 19172871) (lf 19172871)) (lf 17075377121460)) (node (node (lf 7118946179815563) (lf 27425544236) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8200149541) (lf 13487828928524) (lf 8200149541) (lf 8200149541)) (lf 109267) (lf 198933)) (node (node (lf 11014615144584) (lf 18278555656) (lf 11014615144584) (lf 11014615144584)) (node (lf 8201201173) (lf 11429486808100) (lf 8201201173) (lf 8201201173)) (lf 48667) (lf 211277)) (node (node (lf 14864921996424) (lf 29975171114) (lf 14864921996424) (lf 14864921996424)) (node (lf 49632923) (lf 22032707620) (lf 49632923) (lf 49632923)) (lf 124611) (lf 51199006))) (node (node (node (lf 52236935) (lf 45636636) (lf 52236935) (lf 52236935)) (node (lf 6415535501558918) (lf 10189294020620) (lf 6415535501558918) (lf 6415535501558918)) (lf 5912387943877872648) (lf 8953906156129462)) (node (node (lf 14041895736452) (lf 7895478939196462) (lf 14041895736452) (lf 14041895736452)) (node (lf 8468586027) (lf 12938336296974) (lf 8468586027) (lf 8468586027)) (lf 8600133718083732) (lf 217375)) (node (node (lf 11422413333) (lf 29967294476) (lf 11422413333) (lf 11422413333)) (node (lf 25414690453) (lf 22858985514) (lf 25414690453) (lf 25414690453)) (lf 108187) (lf 213335)) (node (node (lf 9998691925764108) (lf 11013942417416) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16017965) (lf 12254361707558) (lf 16017965) (lf 16017965)) (lf 118375) (lf 55674452))) (node (node (node (lf 22720877191) (lf 23395327006) (lf 22720877191) (lf 22720877191)) (node (lf 7663276581) (lf 8596275604768780) (lf 7663276581) (lf 7663276581)) (lf 10891856397) (lf 65147)) (node (node (lf 23529857679) (lf 34139077686) (lf 23529857679) (lf 23529857679)) (node (lf 50159247) (lf 16789066016788) (lf 50159247) (lf 50159247)) (lf 108183) (lf 203051)) (node (node (lf 14592727393412) (lf 28364587050) (lf 14592727393412) (lf 14592727393412)) (node (lf 7664854567) (lf 41996344) (lf 7664854567) (lf 7664854567)) (lf 59095765) (lf 207209)) (node (node (lf 7824008820894862) (lf 21510529032) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 50159263) (lf 12942094397482) (lf 50159263) (lf 50159263)) (lf 59873452) (lf 7048438636105744))))) (node (node (node (node (node (lf 9739) (lf 23123220496) (lf 9739) (lf 9739)) (node (lf 30241272465) (lf 11288260397064) (lf 30241272465) (lf 30241272465)) (node (lf 34275679903) (lf 13491855460394) (lf 34275679903) (lf 34275679903)) (lf 130735)) (node (node (lf 22720877189) (lf 27690310686) (lf 22720877189) (lf 22720877189)) (node (lf 14103628297) (lf 11701114131468) (lf 14103628297) (lf 14103628297)) (lf 11687544482990092) (lf 32303677)) (node (node (lf 23529856647) (lf 33338486856) (lf 23529856647) (lf 23529856647)) (node (lf 6588486161) (lf 6907426805663764) (lf 6588486161) (lf 6588486161)) (lf 102039) (lf 197939)) (node (node (lf 14433815) (lf 28369305660) (lf 14433815) (lf 14433815)) (node (lf 25683650215) (lf 25543352382) (lf 25683650215) (lf 25683650215)) (lf 48719) (lf 205173))) (node (node (node (lf 6836920372497540) (lf 39860248) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5263726381306497570) (lf 13487288901640) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 30788651653) (lf 26327681072) (lf 30788651653) (lf 30788651653)) (lf 30714421)) (node (node (lf 3938827) (lf 28498241576) (lf 3938827) (lf 3938827)) (node (lf 23533541003) (lf 12250884629516) (lf 23533541003) (lf 23533541003)) (lf 10892384841) (lf 205711)) (node (node (lf 6581131785) (lf 34156379256) (lf 6581131785) (lf 6581131785)) (node (lf 32662447763) (lf 13076581085204) (lf 32662447763) (lf 32662447763)) (lf 56994457) (lf 222127)) (node (node (lf 9857674860046344) (lf 15347303863334) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16255314457) (lf 12254091698212) (lf 16255314457) (lf 16255314457)) (lf 54885) (lf 219519))) (node (node (node (lf 51714693) (lf 8740313239693336) (lf 51714693) (lf 51714693)) (node (lf 5298136284355380230) (lf 5991120222297100) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8106588688450694) (lf 27303992) (lf 8106588688450694) (lf 8106588688450694)) (lf 31780407)) (node (node (lf 10346576397) (lf 34136456236) (lf 10346576397) (lf 10346576397)) (node (lf 23264578189) (lf 21512085518) (lf 23264578189) (lf 23264578189)) (lf 15725791765) (lf 214297)) (node (node (lf 21512919176) (lf 28361955340) (lf 21512919176) (lf 21512919176)) (node (lf 8202250789) (lf 12941315307556) (lf 8202250789) (lf 8202250789)) (lf 6237280849675981850) (lf 213327)) (node (node (lf 81563) (lf 29979867184) (lf 81563) (lf 81563)) (node (lf 65896107) (lf 12941300627492) (lf 65896107) (lf 65896107)) (lf 27576901) (lf 51207214))) (node (node (node (lf 6977933276680327) (lf 17066889341980) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 86569) (lf 12940773193740) (lf 86569) (lf 86569)) (lf 14870436743304) (lf 31779385)) (node (node (lf 6316368399) (lf 28501387316) (lf 6316368399) (lf 6316368399)) (node (lf 6319525391) (lf 12938341545998) (lf 6319525391) (lf 6319525391)) (lf 60999) (lf 202021)) (node (node (lf 24333593235) (lf 14522663851022) (lf 24333593235) (lf 24333593235)) (node (lf 25414683285) (lf 23932724272) (lf 25414683285) (lf 25414683285)) (lf 113245) (lf 207763)) (node (node (lf 10069198377856014) (lf 6905775927597064) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 49637548) (lf 12941569062950) (lf 49637548) (lf 49637548)) (lf 64868007) (lf 66668158)))) (node (node (node (node (lf 71301) (lf 24465402896) (lf 71301) (lf 71301)) (node (lf 15414813339792) (lf 11288268785672) (lf 15414813339792) (lf 15414813339792)) (node (lf 102083) (lf 23905461296) (lf 102083) (lf 102083)) (lf 34151701678)) (node (node (lf 27022135941) (lf 34132786206) (lf 27022135941) (lf 27022135941)) (node (lf 14107824649) (lf 6907838048785420) (lf 14107824649) (lf 14107824649)) (lf 53840525) (lf 130687)) (node (node (lf 7258857692533894) (lf 30118297676) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20897309677584) (lf 6626089265810452) (lf 20897309677584) (lf 20897309677584)) (lf 25473621) (lf 210231)) (node (node (lf 48050839) (lf 41985616) (lf 48050839) (lf 48050839)) (node (lf 16930540709030) (lf 32791128144) (lf 16930540709030) (lf 16930540709030)) (lf 114383) (lf 215971))) (node (node (node (lf 5511685) (lf 23125317656) (lf 5511685) (lf 5511685)) (node (lf 23264053893) (lf 12937530994696) (lf 23264053893) (lf 23264053893)) (node (lf 7473132551373956) (lf 23911755826) (lf 7473132551373956) (lf 7473132551373956)) (lf 32947153589)) (node (node (lf 40704651) (lf 8739490753450024) (lf 40704651) (lf 40704651)) (node (lf 88621) (lf 18817773580) (lf 88621) (lf 88621)) (lf 10892382737) (lf 198925)) (node (node (lf 9573450028423176) (lf 15346490689544) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 8527149196461202) (lf 6909076073117716) (lf 8527149196461202) (lf 8527149196461202)) (lf 65385161) (lf 206149)) (node (node (lf 9857679021582344) (lf 14523744937002) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 10985778092986392) (lf 22038994980) (lf 10985778092986392) (lf 10985778092986392)) (lf 6381115388755739682) (lf 51191824))) (node (node (node (lf 6907426824589445) (lf 14177439071260) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 24607806119) (lf 6624438924614668) (lf 24607806119) (lf 24607806119)) (node (lf 14112034313) (lf 13494277670972) (lf 14112034313) (lf 14112034313)) (lf 65400551)) (node (node (lf 23257750149) (lf 26889195566) (lf 23257750149) (lf 23257750149)) (node (lf 25412586125) (lf 21512114190) (lf 25412586125) (lf 25412586125)) (lf 32940337813) (lf 212253)) (node (node (lf 47000211) (lf 15346760174604) (lf 47000211) (lf 47000211)) (node (lf 15718443557) (lf 16789606033444) (lf 15718443557) (lf 15718443557)) (lf 128733) (lf 211285)) (node (node (lf 8194897429) (lf 21798960) (lf 8194897429) (lf 8194897429)) (node (lf 17205419926698) (lf 22039011364) (lf 17205419926698) (lf 17205419926698)) (lf 26511909) (lf 52512328))) (node (node (node (lf 9808650761) (lf 55617564) (lf 9808650761) (lf 9808650761)) (node (lf 14103629349) (lf 5992632050796556) (lf 14103629349) (lf 14103629349)) (lf 20748875) (lf 6777679273082794040)) (node (node (lf 4866635141830415366) (lf 8740316997789748) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 45962919) (lf 11291507836948) (lf 45962919) (lf 45962919)) (lf 111315) (lf 197927)) (node (node (lf 28628560517) (lf 29967831054) (lf 28628560517) (lf 28628560517)) (node (lf 12943601780884) (lf 41996336) (lf 12943601780884) (lf 12943601780884)) (lf 25475613) (lf 217441)) (node (node (lf 21650812559) (lf 9776431897608) (lf 21650812559) (lf 21650812559)) (node (lf 17062194719) (lf 22831718442) (lf 17062194719) (lf 17062194719)) (lf 12673603213496360) (lf 11976528377872)))) (node (node (node (node (lf 71303) (lf 27686640656) (lf 71303) (lf 71303)) (node (lf 22051) (lf 6626087655197704) (lf 22051) (lf 22051)) (node (lf 13578312261) (lf 25248690224) (lf 13578312261) (lf 13578312261)) (lf 65923827)) (node (node (lf 27022144137) (lf 23397948456) (lf 27022144137) (lf 27022144137)) (node (lf 22726396040) (lf 18805186572) (lf 22726396040) (lf 22726396040)) (lf 11758050666648646) (lf 65145)) (node (node (lf 7259959083209862) (lf 30118821966) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10770135703634962) (lf 19878928404) (lf 10770135703634962) (lf 10770135703634962)) (lf 25473609) (lf 201017)) (node (node (lf 48053911) (lf 28362956836) (lf 48053911) (lf 48053911)) (node (lf 8668436843023510) (lf 6626091413294116) (lf 8668436843023510) (lf 8668436843023510)) (lf 12391577405141072) (lf 213919))) (node (node (node (lf 18098693) (lf 24467500056) (lf 18098693) (lf 18098693)) (node (lf 24338844293) (lf 12937536239624) (lf 24338844293) (lf 24338844293)) (node (lf 101959) (lf 13492935493682) (lf 101959) (lf 101959)) (lf 32943483573)) (node (node (lf 44899979) (lf 24204306476) (lf 44899979) (lf 44899979)) (node (lf 8199099941) (lf 12938079401996) (lf 8199099941) (lf 8199099941)) (lf 13040392721) (lf 213265)) (node (node (lf 21647138445) (lf 29966229512) (lf 21647138445) (lf 21647138445)) (node (lf 7664330261) (lf 8598063384919060) (lf 7664330261) (lf 7664330261)) (lf 47691) (lf 214345)) (node (node (lf 7610840062175368) (lf 14526160865322) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 49637035) (lf 12254099563556) (lf 49637035) (lf 49637035)) (lf 117411) (lf 99868))) (node (node (node (lf 10231303) (lf 15415736553500) (lf 10231303) (lf 10231303)) (node (lf 31052354215) (lf 5991532539160588) (lf 31052354215) (lf 31052354215)) (node (lf 14114132489) (lf 13494539814974) (lf 14114132489) (lf 14114132489)) (lf 66973415)) (node (node (lf 14038137640068) (lf 30110433326) (lf 14038137640068) (lf 14038137640068)) (node (lf 12942525941900) (lf 6626363338413070) (lf 12942525941900) (lf 12942525941900)) (lf 7755433910044820) (lf 210207)) (node (node (lf 7121154581) (lf 14525079255052) (lf 7121154581) (lf 7121154581)) (node (lf 15719492117) (lf 22322126886) (lf 15719492117) (lf 15719492117)) (lf 114331) (lf 218453)) (node (node (lf 9998691925767188) (lf 58511416) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 17205417301146) (lf 22301138982) (lf 17205417301146) (lf 17205417301146)) (lf 64342725) (lf 54085198))) (node (node (node (lf 4758337233298133510) (lf 17070915889180) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7661178377) (lf 6625950753114124) (lf 7661178377) (lf 7661178377)) (lf 14183645938826) (lf 33484826840)) (node (node (lf 21378702983) (lf 28501911606) (lf 21378702983) (lf 21378702983)) (node (lf 25681546895) (lf 12940775290900) (lf 25681546895) (lf 25681546895)) (lf 111255) (lf 208167)) (node (node (lf 14588969297028) (lf 28363014180) (lf 14588969297028) (lf 14588969297028)) (node (lf 16792832788628) (lf 16791485081650) (lf 16792832788628) (lf 16792832788628)) (lf 47693) (lf 199017)) (node (node (lf 7821947101064334) (lf 21510512648) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50163375) (lf 22844301354) (lf 50163375) (lf 50163375)) (lf 117453) (lf 21244165136)))) (node (node (node (node (lf 75403) (lf 34129116176) (lf 75403) (lf 75403)) (node (lf 87715) (lf 6626362533106696) (lf 87715) (lf 87715)) (node (lf 28642218693) (lf 13494268229680) (lf 28642218693) (lf 28642218693)) (lf 125557)) (node (node (lf 7048439726935172) (lf 24471694376) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 10492233332577826) (lf 18811478028) (lf 10492233332577826) (lf 10492233332577826)) (lf 11758050531118094) (lf 199555)) (node (node (lf 10876100109) (lf 33341632596) (lf 10876100109) (lf 10876100109)) (node (lf 48065203) (lf 6908388878345236) (lf 48065203) (lf 48065203)) (lf 31765017) (lf 205117)) (node (node (lf 7656975893) (lf 15349719267364) (lf 7656975893) (lf 7656975893)) (node (lf 7664849433) (lf 11704337454116) (lf 7664849433) (lf 7664849433)) (lf 15491736383648) (lf 211867))) (node (node (node (lf 43324037) (lf 28494047256) (lf 43324037) (lf 43324037)) (node (lf 8034428933981316) (lf 18280914952) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 54366919) (lf 25260226616) (lf 54366919) (lf 54366919)) (lf 8742593090398388)) (node (node (lf 72205) (lf 27693980716) (lf 72205) (lf 72205)) (node (lf 6588484109) (lf 18817785868) (lf 6588484109) (lf 6588484109)) (lf 108227) (lf 202005)) (node (node (lf 11014615144584) (lf 29966245896) (lf 11014615144584) (lf 11014615144584)) (node (lf 15719492147) (lf 11704364717092) (lf 15719492147) (lf 15719492147)) (lf 42571) (lf 212301)) (node (node (lf 79387) (lf 16795916888106) (lf 79387) (lf 79387)) (node (lf 65895083) (lf 22038999076) (lf 65895083) (lf 65895083)) (lf 124579) (lf 44123688))) (node (node (node (lf 43851399) (lf 14179586563100) (lf 43851399) (lf 43851399)) (node (lf 8104935923207842) (lf 11291505739788) (lf 8104935923207842) (lf 8104935923207842)) (lf 5912387943877871624) (lf 127609)) (node (node (lf 14041896524420) (lf 24474840116) (lf 14041896524420) (lf 14041896524420)) (node (lf 6589011471) (lf 19079913486) (lf 6589011471) (lf 6589011471)) (lf 45639) (lf 218399)) (node (node (lf 11422415381) (lf 29967306764) (lf 11422415381) (lf 11422415381)) (node (lf 32932981427) (lf 12942120613930) (lf 32932981427) (lf 32932981427)) (lf 128715) (lf 214359)) (node (node (lf 81439) (lf 5990982246471688) (lf 81439) (lf 81439)) (node (lf 16017949) (lf 12254374290470) (lf 16017949) (lf 16017949)) (lf 27577895) (lf 58803808))) (node (node (node (lf 22722974343) (lf 24200636446) (lf 22722974343) (lf 22722974343)) (node (lf 6587435529) (lf 11426238319628) (lf 6587435529) (lf 6587435529)) (lf 11687544482993220) (lf 66975475)) (node (node (lf 27824824975) (lf 27432884296) (lf 27824824975) (lf 27824824975)) (node (lf 13080233331854) (lf 11289871009812) (lf 13080233331854) (lf 13080233331854)) (lf 114375) (lf 216367)) (node (node (lf 14592728181380) (lf 29975199786) (lf 14592728181380) (lf 14592728181380)) (node (lf 7664854551) (lf 32791128120) (lf 7664854551) (lf 7664854551)) (lf 59095757) (lf 209257)) (node (node (lf 7824008685366414) (lf 21510541320) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 66944687) (lf 6909079025907754) (lf 66944687) (lf 66944687)) (lf 130791) (lf 7189176125509648))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x799b1005cbaa15782c2133995251484360b2946e16085664f494420228162120855a16c847651e996a205879652086da1b193ea518945a10c8292671943217585da51d93e61bd862e3838e123868d3e3508d4e3808e4635286221f981c60728015671c4320b084ce65486fa18b8e123508de2655d9ca17994751e5c55e0b2946e514856651085824f4946249d816210d855a02284820b084ce654927e6718d3e3778e0e655945a1e58792191878251d99ca50c84a201388222b289222fe59cb16c842a1c0848e02b85ea4f9595710c8c266558631671d4520588436022855a16c82c21338e0206a8232188596b01b93ea1b6996911dc08a24781b90b2c55e11d93ea0b2805e01b93d251e891e2fe59571bd86fa51d85d650c42cb15784764fa995210d82ca4f4808a12086d21ad948251694626558bfa23c891e51e8b960b1879d655c98a263947a244c81a20ec91e21a479f2058b9626388390b2c55e11d93ea0b294821b487cd11dc43602486ce12042cb157945215a944210d995249d927e0b284821ad945a518847651e8bfa24689121e74e5324689122b24d7b34f8e0e18d4477157881667142cb514856a5109952026995651e945a2058b962638432309829218e8e0e34f8d7a39482ca06388390b0d95251484360b0855e657947a2058baa11e8476014808a02493d24fa856a160944251b99561b4945a5209462671cbfa2e5898e23c82c620e59933c88e0d354cd52365512765a946d0b0d12651b82c265acd12520512b20688693c3c0ca2854e5b3968f023c351270b09482514927666486ce4fa9462671859e657947a51f898e1458cd2449996a44a59c766494621ad945a1b393ea0b0948265493d201785a2657947a2058b9626382c620e88f2360cbaa2fe42c70a48c2610c8e523968d3e3538e0e3608f0e18d8c521d182c5664cbaa10d85a211d42c310d8bb266482c251b86d216284750b0d99216482c166bc0be1304d7f3c98e050b0cbb2654843611d847a1b686c6014808a4fa946251693d20e884320a487c638d8e3a34f8d463838d7e66082c21cf9121664cbb26548436510842e66499ae11d847a1b686d202293ea51b997e4f459af16993d2168946e664944210b995266b86da65f93e9664d44251498f616f999202f93e566bc5a64f485a251b944210b8bb2654843611f801a02493ea65f999310d85b263d8bca13059536549991669cf223775953198842e10c944251699a65189952118858a51b86921a593ea5208c3215487821e5879266b59535188432516842e510866210d99524fa80921208bb2520876e1a5946d669c42e510866210d8baa1648475664c66266484362ea847611f85a2024946e66993e9379cd4637959b310d99b1664d992516866210d9462199866e19c946e4fa94820248bb21688481670c99e2698a16232999720780c22518bc62235993198843666593ea024999266ccbaa120599351899b2510855e66593ea1338662514843667098be30c94821a5946e16787624f494760549991670d9b251099b66688df234f8e0215784ce1859451668d9a251459b7510945263d85ba1c3947566cd9964fa858a51b84621e087961e4855266d8c3266c59bf18599bb3778f2238059b751b866266b99b3520869651859af10d98be0a7809249d927e12d88222b289a20be44b72e0804e12d8b820138cb666ac3321ca5997665995251059a71a49461655c08a4f494521609955667cc3231d5997665999e51859a366685a64f4599f1a485a251b599751886921a8946e6659481666c15215a8539665c4ce198945210d8bb2120808a4f48762054856a51d999316e853a663cdf234f8e02185598b37899873c98df5660c29218b597f0e8815215d87c614e996638d597b3c88e2965dc81a0268bb62185973262898e51e996f206809a2ed886565aca4a26d59673c88df1658c02e1564d633b38d61657c4360268bb611e595b3c48dcd654d95251859571db946d654c69219b946e1db9459653c16e156594b2be8a422ce594710b80ae1738495650cd6a64fcf3e36b422b2768db63c78ebd089c22600b822964ecc321b18c7d411c7421d4906d406d01a313904564dc0aa2ef849564cc1762b2592f2f28c1d39ccf0639c58f750c945216d94414e6cb1a63d53974e69396285592b1ea99273418b81648d8d20ff991f0e2804d235c88222184c9232c8d627988c9646c81a2698bae21a59172988375644ca620de4beb3cb8ea12f9cbea2d28be5643c38a05e590b2ba8996641c3aa640cea63c78da163fcade0ea8b2e3678f2e3b558fb237890163cca522c698f22a68b3563dc8e225258f321f8b1a25258ef2c68afe2cd58eb34085ea1e958e7509944613c9455638c35a637cdae3cf8d85636ca660de58d736f8ee23d3479f1de877e2b2479b1e78ac61e658d30c883860ff58cf17d84c9632c38e0fc58c728289ea04b88cd630d08647d873647541670c383c5057c15e0598ac962fc29e19758bb1098451) (ReplayFast.packedGroup 6 0xfc445301c84511dbcb0220f89ad1d5c162177855918ecbd22f38a1514fcd020a4ccb234a41c7001945a004941e109927649f9452071855e158857e15e94424f4946e058877a1df8c2214f93ea01a86820a487561db84563718f22383863a3098b52520476f49f9276514801250781c6158944215e946e157877a15f93d21df8c222e18bf91d5d452004941e140947d14fc08606e41c7071945216c8012507946213e8b5e14f41c700181c6516453f004941e109844a113805201c806a0188b9a51e93ea4f49482247991906fcd7e37240075188012507945213e8442001947614f94421db946e1a3857a06f8dc63728dce3c88f263c48e4238b8e3a1f1877216c85c217294324f98bca05b80be63386f21d5875a28f877634b87e91ddd3fa4f9927a0ef83820c1821a0f0826e36b93d23cf83a2361834d1dcc012507945214f94421db946e15e81be3728f26381946213e861514fd462514800651d801250784fa15885ba14f946e2d781bd14fc00651d945216e8012507856251884fa109927649f87761dc879614f8dc63728f223c98df2381999a18493d208c8c2216a81b51e5d452004941e158946213e842649d927e198869a1a793ea520883a1e584523718f2237c999a4f48c2216a8b532e88bf91e5c012507927649f8e1514fc1be51b9462004941e51484fa3778e1106fd462004941e51484fa1a38795001c7821d89462004941e51484fa51b868e51085621e58dc63c8842606f85b217c800650c41bf5188012507946e1a39452510856213e87963728f263bc8dc63c88df214f8b4e2d49462004941e51484fa06f947d14fd452004941e51085621108426151853e05598f666d8d4106fccd62f641b706d801e06f4e1b2998375385cb9e51e80963949919384c0125078426113844a2e6883a5204df72f299621324ddf004941e10986be1ae94824fa8b9a01a845535ecc362854d432f293e602f84c91d5d462004941e1a386f21d54797004941e10987952d2c0ae173842637784962d28b521138d4235e4ddf1098dde3788f223c98dc637d844e2d38d791e5c71611287965204dfb3c08e3d35ec1561738541352cafa26c4d472978ced350d9663714d3f0068219339cece3974c2324589222b24887221804d2f8c8162638835175c5be05585d52d7cdca35f861520ec012507805201c806a51e93ea269829e0be47972e88012507805201c806a018947a4fa93d220689a620e47171098b9a1aa844d1bdc14e08e8191001cdf2377853e14e8b520018495175c42615885390b0ca4628541c7004941e19a9461005c096646401351482c20718016133998e07185d600441c70718d4266d945a1e5944251485ba51d87161c486f216f93e60b08012116846251f946210b8016133995249d927e1bd8b5a18c8e0e16885a634f946e4f48e2a38d875a1f18cbe33483a252093ea6708c851bdc1c635099b651686f20b08012116846251f9462510842e00584ce65485a64f481521518df237e8d3e3518e2a385875a18c8cbe3348c2231d9481004c016654916e0048b5207186f635086f266d945a2d78e111bdc0122d48b4e0b0947e518801613394521858e0a3518cd63bd8bd9004c796004946e402912651d870e3508e45004cd4a0048b562d282c251f9462071944210b84ce65486b61b386d251693ea520829233486f635086f218d8e0e34f8eee3c299722f946f71e5946251f86d25208cd21ad945a00586f651d85f245a8b8b33989ea33d46f70b09462071944210b801613399521bd853e1d6997a37c40130b094520049476071944216e8e19004d96a51b8762516801235086f23528b5f071944210b99521b386d24fa94820a48c2635e8be1004c79665a946e1d8945a005995200485f2458401351f81c6510842e00586ce1b493ea5208c262e28be234f8df23ba85420048b5d2f8c2c2518947e3348b8a13399523bb8f0a2f89973314889265c596b0b0879651f946200584ce5148d4a40286c65208b8a334912651d870e35086162f699573828f123bd4d431e581c6510945210d8d41449c1c6510945216e8e45402cd4a1ec8e12391c2c251481c65108e1b10b8016133998e14f4e130b0846a11987960719442005945210d85be4f98bca02f8f8664a8d4f0e583920134d4b005995245b4d4316f93e62f280be63347e710b997d1e5c5320b045d7071944210b99a1071c592005945235081c651d87e650c85d61e547e7164801651487e6350c16205b93d20a093e608e900d1f9d46200582c213394521e585b266f99551e5c59210d8559071c79634f8dde164946200582c21339452071816205b93d20a093e608e85ca40299ca1779431071c79634f8dde0b081c6164946200584ce10d855a672943212791721bd945a1ad86c6449479716480160b084ce5148436380879618585b2156479700582c21339452058816e4f493e6172823a18441c707182c21778531071c59210d855a16481c50b2c3921e841cb10a86fa18c41c7)) (q (ReplayFast.packedGroup 6 0x2c28b2d26aca462c089a96a6ca6669747732c987711e7c06e1e759af10e99ad1d5c43e1d5593b2ec9939235c43a235448310d848111fc43611f485b2068859219c81a2194c3b2608c390a8c9860a8447b10d8479131c43a13144cb10e84c92cecb1a2ce44c310e84c112fc43a12f44bb10e84b926ec97a26e49af25e89ad26dc97a26d48ef20888ed217c81a21748632068861252cb1e252488f207888d197c44219758bf11098bd6a5c31e63643fb2c983f90fbcb260fb58cb2c998c90fccb260fc43f72c983f534acb2234a5a93294916567ec7f267e544332994416a3ca5263b58d32c998d16a2d27a2e243ff2c983fd6a1c3c22a189311ddc30a28c8b0a0d6945a1dd5a8301d81313cec80a3ce5a7f0c2870969ec99669dcafa2cd5a6b2c7887e2855a6734c918d694c6a21ac9775518cea643d4ea32928ea114fca2e326853d3c8c3720de82d26724ea72c98f2133dc73e0c28e15265c3562658ea621aca5e3e198ee33d8cf228288c22348bae0208869459cb1a5184b472c68a5e2d14ea70d589964618a5e3a8cd323c5918d265d1820d5917626589ea29591862888af634c853e463499746091760d591224598ea641782b22bd899620a98ee45e49970388a2225d89963a88f2e362834a1cf9a5e45c4f373139a753a2ce8a3cd4ea745d835646091662bd9972103900e63b917a20a896a0618ea63c78e813a9ca2225d8ea6264998f30f8b893a0caf63a0890d38bc87263e88b638b8e7d459d18645d91660d559530c78375459caf634c918e3268a2214f4f173268cf114fcb222c28d0214f9a5234a91724598c0a200917e43d895a07683820c38b2e36b83c10d5d1224629a7a4178f160d591822909a690d5c35645d8a5269a43571d480e22f583553c5da662c8853e654435728f82b26778f163a889d63cb8d8a0d5595369b91224629a7a41787522bd91720c2998e2cd8afa6549181663d18a45c8c8e69e9a6e699912241787522c891762f58f1666391813c5ca3e31099de3c58cdd677ca3e2bd99dd69ed18a69e8a5a69a5a7b4629a6e4489a6638f8afe45e8b2214f91721d08b46103900e06d8186302917e255955969dcaf61ef9a4569cc3166525a6f4629a6b34e9185699d18a34b918d39dc406397483b2c6840620e4e6f2c583060f14e4f3c78e6d365cd9622d8e4e39d4dab3938da9698cda23638349697cca233c4b432c6840a2d042932c9880a0a44e671568e65696c9762655a5706183b1694c7fe34a5a4f21c88b9692c55a35a59f72bc99f5383caea3835a470af8e0d690cc9a33a5a3f0af83ad68ecdb6388870935fc7f635f5a3705f8281059cb161f7816568ccb2214f5a2f25d82a62665a1f2588c0a45f4ee32c587d60594eaf2bc9a1d3a2cee23ab4d773938d75156cf3e3a2435f10f85590d2c35e271834968ac7da6824a732a28a720eb49c327189c21c25a2725d8a260af8c4a2ba899926ac97a26a5a230618956099476f25e876d687c1860ee5a1b3278ce134dcd364634d7f18f8d7d685cb223268d29684c1fa108597b28a9979683c3162c984020fb837a0dc81e268358e75ec851e6395a0f0b399c9682c48a1c25a073d28dff3c18dfd680c2b20eb49b325e89b1653caf60ab94824f9835163acd021fd838e67e87a663a994d677c9760ac99dd67fc2e60b5804d67ecb260cb838e0ff59f706183a967cc8e22b2471f0af8aea3128e0d1c6c71a284871d67bcaea0ac830638559eb0c78a4e0dc59e72a78aa21e859e325d99df3108999397cb2639759db2bd8a3e31092752cfcb1a2cf4f3b2a88a923ce59d71fd8e69674c12664459cf2c68b413c5cbea3c559cb04280f601359c725d882a2644e1f3cf8e1d2cfca5a2cf59c321c8eb73cf8eb627659b73298cae2e04b372c68a522cd59a33d28e973c18e95663cafa2cd597f03683594f1c18603693c565ec2b20d459732c68b4565ac30a1d199632ba99530ac8c42385594b2c9880263249b30b889b1646c63e1b958f72608ac9637cca233a54830ab87be0eb547f274834d51dc0da0d34d4b25e8d49370ce4e37054632bf8b39388cf1e388545b3b68d8f3c78d8d402cc9e3258b8136bd00a36b545333f8b81510c98233f8c3950cc97a26c49ab20f89a9507c97a26a53eb0eb93e73678d8949fc3820c18d420f141476378351050c1420068145305cc162e0527b3168c662e052770ac8e0f25d8e0d45ac63e1e651632ff8b81449ca660dc500b3cf8ed13cec32e0fc4ddf2998ddd3c8c38a07883ed385ca2a25d8e15389ce4e3894f133288f0b2978cf13bdcf3e3ce4eeb328832e39ac63e1c84e5f1fc832e6324e472928e432be8e3f2c68b3514fc7f614f4e3b21f88d138dcea238bcf2e39a4e2b3c78ea5385c99a0d48e133a88f2e3624e0f2668df33a98f1e36883ad377c31e0dc4dcf3188b8136fcee236f4d9f3cb8d9d35fc31e32c8721350c3ae2e6cdae3cf8d9920ec31663247eb2c699491e5cc9a1dfcc6a1deca4a33a477728c8b2d1dcc38a) (ReplayFast.packedGroup 6 0x6b281a20d595f20cf918a1d1874e45c916e42d98b23b48eda64f8d8e12690f60c1827e034834d126c2e63e08f8634d433f0aa81a2417918628c90b662c8eda363833e0d383430c2830645c8e5e43d433f06891864178a320aa9aca321918242d834262c8ed264f80d209f90f62c2835639791721cd916e2928c6a660931e0cf8eb63228ced0cfd17622797190aad05e4618a322c29aca06883560d1833e4fe812a45d88761d1874e42d98b20aa8ed21268e0a08c84ce18996d9126d31e133995a379844a5a585225c696ae331849a21e8eb521dc356068905e6b283460a993fa04a91760438c86460918628c84ce4628a4a2b68b2e3b68e4e42d966a0ab8b0245b8c6a26d882665d886222d88be5a58b8621d9aa71138dda3928bd93c1cbae2184c87461905e28c9ad63219aca2b48b2e3b58bea6ac4c87461918a6b58ad26a9905d09fc3823c183c205f81c209f4c7b3218b6631e5adb29599716b5d05e0ac90b506fd8ba06f86256b4c8de24c5acf2a189316b2c1a25bd5ab70c882a1694ce3622d59ab2f284c951fcaf20ac997a20a947d34dcd360cb880a32c99aa3c781e267f41a342d81a2462905e6949ab610290f60c19aca6b0ca3e0ac99de384ce120d35a5341780d26b083460d09ab66949acb6b1918166ac4aa66a5a5342d840a43d83822bd81a2462905e6778e9e3ac993e36a9a516b0d0b641781a24629ac24609ab66b1cafa2908e3d6b0caf60ac99de3108bea3858ed60c198b243d840a4615ab746181a268a5ab333389996abc09a2ed848168acd3a462599b237892d62ccade6a741a30688a4a62c9aad63fc63e1c658b342d81a26ad98b24178b2a28c9a9e1058ed23b6855a3639a2a0d389d266698fd68ad05e42d81a26ad9a9e3b68e4e28c98b229283560a982ae59a916e2a68b0231a89b6209998245d997622d86ea21b8872001917e09c8949660c12a6a188d163fda2a41758b341798fe4618a3262c58ff39181a162cd98242d81a26ad80d229283564179a9e3b58e7e63f98b20d0830a45c8ca2595853633b809231a8c6212058b30d590b606899822ca84164179ab66a78ed639f98fe3b68d8e034835214d9ac245d99766ac889622798b16acdab66a78ed21568a4a6ac916e31a8cee3269a656b0ca4a6afc8d26aeca0a33c5a47025886163fdab60348a4a0d5905e0a982ae45b8c6a26d853663f9975660d0b60689ab6034905e660917628e9a456adca4a2b79aad691c1a22929a466abce424615a4741781a2034998245d8b2a6a784163b4855a6919ab60c29aad6adc1a2660917642d8b2a1059a464179a9e3b68d8e3b4855a2c0966a0d49ab26aa916d6acc7366abd17266699f96aacc6a2e25a4721b887245f81fe2388949660c83e232566b29282a60ab998250c547f3849a59068c1a242d905e46082b22ba8a2a0d5966a45e9a4604a917620a9a5a3aa8eb239c8d5251f88b559ad66a42d905e46082b22ba9aa728a9a9e3b58bea6638999068d18203481a269191796a1ca0a33b5a4742d905e0ac8aea28a9a466968e9e3ac8bea64f8daa3b58b2e461840a43d83820c19a530f083aa68dc1c268d5a47209882a232917568ac30a67e9171068c1a259ad1861c1ca5663b41a303490b641791820ac8aea28a89762c28b2a6a784163b48ed63b68bea3639a5a20988ca45d889668a81a209b99fa45c830a65e8eb61c18c92463880263482ee59a5a2b42d905e0ac8a2a2ba9a9e3b58bea69680d220988ca45d889642d905e2ba9a9e3b4855a2ca84160a0999b07081fe24e917d642c46a1199129265c87e23047771cf877514fcc0a6994357642917642d899614f8355660cc6a45b453f2bd8a4a390918634c853e463593701e808226b5923214941d642d0b626583562928f823e1990a2fe883e26a88c231588822e0590b2e88ba63388a0a23058ff2328e3a209883e45f917a237895223f43270c9804d633c8fe24b94831568e79373cc56373527f2c39a853c8ca4e3c852772998f153cfcaea6914f2f2c5927d3c9caea49d42c719c82c511dc5a611d4f1f2c999213c6c9766424f072c298fd3c0cc9268a47e72bd948116ec5ba1f94eff1ab9a51114cb9e1144df710f8df510cc4326604ecf13d993510bc42e6664ecb10190950f2cb160f2448f10a848d20cc43a633463710c863518cc43218c462f10c862d125c42a125449310a8491150c42e150453b10b8539151c42e1514817205883120dc81620d444f109844d24ccb0e24c499b25d8999264c97626443d32c583d10f0cb160f043cf2c583cd349cb12349493f2c3893d24ecb0e24e492f2c3892d24dcb0e24d44571098455112c4261124e573c98e55372cf263724e873c18e8535ccf0635c49db3c789d93b1cf1e3c64ebf3cb8ebd39fcf2e39f4ec33cf8ec1392ce4a3bf4e633928e61359cece3594d573b38d5538ccf0238c4a8f3b28a8d3b0cec22a34ebf3b18a8d276cebe2764ebb3ae89d9126cbbe10a84996a8c30e0f1cb160f15a9f28c8b2f))) (q (q (ReplayFast.packedGroup 6 0x2c581d221c89da29f8931516d45a36c5c5330c8c772e88c75712d41e7129431713d432507829e712c0960ba5c472a78aa21e95c4300681ad70fc18625a826170ecac20ff476f291876d70dc08602389ad189c8722378626349591f70683fa0fd832a6475c3304380fa0135bcf0229bcd70bc15a0884ea33a8997970ad9b634a5c270e383f5708cbae2335c1f04a88c936bcdae6a75c1b0e183220fc5ab70e19ab56ffc2ae6ff5c172e481bd704cbde03a8efb3558ef9703c16201d81ad702c952701c8de24d54e30ae94e1700c54a1e65bff2ba8e150aac32a0aa41470ac8a2a0e08145424c30a0c190916fecafe6735bf704a9bf329488d16fbc38239b5b8f28f80da3225b8b0ae9b895cdc8ee2b2550f6e383d153bc1da56e54e32b98e15051c30e0519aa1537d4de53b94e25f8858654354ef158857e15e9519538c56e15c9531537d4de5d594e215d9735537d4ee53785825d054ef15a856653b57f3612954615d97f16fac0926f9cbb21205be30c1814639b5bdf02591296f6cae22665bd72b489996f4cae2242849a2665bcf2ea9bcd389ce263ac5bcf16984816f2c1fe0fb5bc720a9a59466c7de1f891996e2cae66e25bc320a9b516efc59a0d75bbb15287a5661d9863815bb752193d6093958d6ecdb822305baf1cd994d0d4c2ae0d45bab36783b10bfd3ea0d342f30bf80220bc5ba729788c16e2c30a3139b896e8ca566375b9f3b08d996e6c08a06a5b9705b804d6e4c5de0d75b8f4f489396e2c73638543531cd83516e1ce1e3615b8302091296dfc8222b25b7b2ec8c716dac1da0f05ae32b48b2d69ec82a626518b28483fd461c7d607383cd460c08a120517b2e88b8145dc63e43dcd021e84cc70748cc624d50b70748261403c1d20f0486b3988dd9068c1a24618a5a65c91866b181a246190b66da917a103900e061918221a9176288882a25a8af23a08e2a6b8899121ad186068840e40390b66da917a061840643d83822968b3669e812e2be88ca234918221a88266c0918a0a98a263c65b772e988616dcca1234a5b6f20a82be3c65b6b06891866d9ca5a63b5b4b34a87d26d28939059c3820595b6307083ed6d7c3820f15b5b2238a156d5c1d23215b532b898fa12689916d3c82a5345b4b3a68dc20f25b4731382be1ef96656d0cd9a64f855a390ce420f05b3f20a95796cecb7231d5b372eb88596ccc15a06a5b2f3a98f216cac3820eb40ff03f831a3865b272378ec16c8cc9630e5b1f023885d463cbae219518746181a234e8d324629276463599b21c99996c6ca6633c41f707d804d6c5cba62195b130ff9b0f081820e013483302f883124bc8a222a892d6c2cdae2cb5b071958c396c0c9e628383756bfcbb644a591704b99153b7ce963b75afb0c58379417d05e2665a2b696905f2fa8ed62cb4e432748931331ca860f041a33318e4206887ea460434302d8529068d0b641781a24038e4268a91760369afa46283426b05afb3318e426b65a2b3318e420cf545b36783a93a8d45a62c4cc74619a2a4618cc63a891816bdc30a1d199796bcc80a0fc4cc742d905e0ac91862b78a3233198b23b58bea6b889996bbc8262405aeb0238861331c1a2331900d6b9cd8e3e15ae330f8c422e291896b7c8720749ade3e14e1338489996b7ce4e22e5ad739388b56b2cae60ae8c4e2665abf20982a626b5ab3274835969bce863695a6702c813568dc8026875a2f04d80320ba5a1f3408d29660cd2a1f483ce24d93d33a58db945cc2ba3854f8330f9a2d390cf82068900e41790b6104998245e81b60619ac646082b245c886a4628d2e390918d45cd18245e81a2403905e45d80da25a882a4f494ba55e807a2174e432bd8a522cd8e422a791820a482b231091720c28746385598342d81a2403905e2bf8b864628d2e38f8b364638a4245d91820369ac20c29a3245c566b25d88d2232886e2098eba2fa8991518c38e0ff531f01e813549fc03e0ba517f2dc8c7122fc8be38dce36264516f15689393e1cdb63a4927d3e0c1a2108494325088ed379c87e2524d372eb9129331da1e6994c8b0c287460d64c8721c893124bc01214d453f020885d0d5cba233b43332838949068ccc645e81a20d58332417853e1fa91823219176253917e6b6918a42d99de3a7993e24b828a0a180d20439ac206e83020c19461321c12a0a3828a232808e05681b90ccc53e10290f642d838241783063228afa460833232191890ccccc62d48b890c9c3320c94cc714f8afe673853e2bf840a43d90b6322c53e2e1918a0e0905e0c18e3e2909182321d9de6b08b0a3a780d264f9a360f04b872958e3d2c2caf60ac9906677492f07081fe43d889f0c183820f0453f14f9a6d21ecb9a0f0453f461887a14f917d21ec1a20d5895a45d812a21dca5e6af4627668892d126ce863aa42ab0c8804d09fc38e0fb41a3068827e1fa91826b595f26b6918a0aa8afe45e8c425c780165c5882a45d833f29499710aac1a2673827f0aa8c86460905e4618a32) (ReplayFast.packedGroup 6 0x2a9caa62d29332141926d2d2c51213e925d2a9d3824cd84fe49c421f34c9245028c7ca2d280a22ab8aaa15287aa110864642c86c608792824b19cc24c88aa64af52c74b180a1051c73e05153232c88b1a4a2cfd234c8fc12a9caae2a982764a2530b2c9909644490560ac92e14bdd11220a91052d2c7ca2d252eb2f284bd12ec0be12e52c74c885164c252834ba92c64a052eb14685124eb52df40f8d3240d52d346981d240452571f791952d2cb4a4958aae2aa87a54b1c516146927149ad1b634b91b1498d1ae34c91b52d2cb4a495c59242cd34602850af02d84c12d7c0b612e421f087938d1c5d8d634945cb42c8d3242b421f34493a9028d262495926a1f280a205f85ae08787164c1863e1e0931617085ca4bd83ba4b1421f1f280a205f926a16b926215786621c5855208747172c68b264af8416184c12214d421f2c78b264bc930672e8dca381861208c824e1c5821e2d75257498926a1f280a205f8b222c685ae10f925649292d234b92454b4cb1a3f086e249e92cb2f28529495cb222c78d3248d87ca49a92564af8ada4b28d3a49352cb1b786e20a98c3e31a92424178536256812a48452572c88b1a2c992564aed11e34c9115495c7ca2ab8b1e2aa8a022c68a064b28d3248b87aa1e8854a4ae925646b52cb2c78aae2aa8a022c88a0648d87aa1e8854a4ae91b6495c72607692564b152c343a8d3243852bf2c68b2610652bb2ab8aaa2c88b26204854a1ea529f2ab8aaa2808b222818b261e88726204528b09c99ca153817949ac45a498cb222c6925b4568d3245452571769cb52d7cb1a2c9823210692591c5cb1a2c9823208e841a4b145d72f284c1028c7ca72f92c215786622c78b221c585d6015844a3718dda37299a63928e062d792624af8b9202885b23078bba49592b9498d2c272f8716175866215780561128dca381859a2d7525722b8bdd2d7c5ae4d48b1e2c985b24a2815a08b822602f826e4bd85b64bf45d71c59cbe4b086622c78b2649585ae17585b24a2815a2d7822e49a80be16d92614a2c5b22c78b2264b928a4b485b64b2528b16f85c64d345d715785d52d7cb1e2c99289175cb1e2c98b5e4de9282175928a4b745d71858e0265985d54a2c15a4ba4b5f2e48b5e11352571c59cbe157866216692564af8b921138dc6669935a028c0a24a785de73540a32c78b262ef849602880ae4a2816e17a822d4d6cb1e2c88b2616c992e4a785c64a2816e02c822d4d4c55e18552eb09a821d4b5c23206b49a72699bdd2d2cb222c99cca20447174e59cbe15786624aa938e4e492ea4d687163768e4a7368b1e2c88b2664b8c1e4e993522ee8b922f793a22d288ae4b5926e09a8225736c5f217e93522d292d54e5caae2aa87d21e992eb16692a91c5c42627f8a0228189e2114844a1c5939601a93aa24780164ba5cbf4b0929a72f853673681222c68b2610692f172fcb1e2c68b26454914a4bc841a0699cbe4515cdb2c68b2610592f1735cb1e2c8992d72fc9524d052c316485a64b09cbe1168b1e2c68b26105841a04992ba454914a25691414b0dcbe2c68a062c989e24b086ce73452c31699cd64b08d124ac5cd72ab8aaa1b187a9734c3761055ccf2ab8aaa1ea5ccb2ab8aaa7325ca331a9ca16b8ca1e6b85ccb18f87a9731d15245289524514def3928ded087c0b20874fff2548ffd730cb1a2c9841572fc5a64a459af2f299ad72ec0621125cb72c78b2605b80be08b53474d193ae4e085024cd5cb31a4869a5e453474d193a614293314d1c4fa145934572bd782624850260e5cab140850e5115ca72978a6604f5c5f05b85da0d759bb03280be252597701898b9617d976218808214d4e6302b8e6158dc5ea0d74e632ef85c618699ba1254d5b3988d59150c15216d854119ec67a58d86a65d9467b19e86765815167296840e45947132848d2a2f285f21c484c9595cc32197561358496565de8682617576f01d826a71756431a6866e5d3561358496421a6976d584c66a19b9611728ca6663750b725590b5727c99a64099f56dcd24a445994a2009b71726c29a05a804d725c0be66a41cb30981c9724dc925df973213b9421724dc92135850650d5c9351984da5f05c8f009804206a552b54a850213a851a501552b54a850e137942554ad52a5035c8b5d885865515c870588d3f34f81ad720dc82601978e1589845720dc82159857a5d25c835d7856e5fb54f753d978e55b857e61154f7720954215e94f5720c586160975d71fc01a00c82ed71ec4de13a975571dc3d605a821971ccbaa11e505f287905d71bccd65555bab33597f93b9cd763b957db17784bd5ced4c215b94bd591dbaa36c552b13d9725544d51254a97721a8960154ac69e1a69645544d86658d86b25d954e754494e615895291c7ca261c7551315c856a5d3483354497da15f97390edcaf206383b50eecbca20c43a70e98a760ee5c6b24d8a6e2cb4a7f29f89d9719c212082804d718c08e717c15a06b5c5b1f083b1715cdba3a58db6)) (q (ReplayFast.packedGroup 6 0x2588c5761d4424585d830ac899975fc15e06e48f723d88b175ec966467512b2e9912975dc29e6e4c0920be51771fd917618f879a0e59b921c65d732798949551c2ce5515d6f0708289750c63e7505d6b110843e1e65d6721c894e22d5d634d69161682c30e1f59a09757cba62e8941d68ec30e1f58ee21229a39756ce9a37083c1179c9ee27a872218f91921799139755c7e24675aef2379aed754c30e0f458e30c198e20f0590b04a990a7075d4f02c804d3c6c18620a8f19752c3823c655470e495456c5db162495d332bc818e0ec5cf773d83c926ec7ca74c485331b885226e5d473178c39750c7ee74e5d3f02f821974ec7ca7005ce320a9ce26665d3770d81ad666c94e66659e32b999e16b5dad63b65cff2099cfd6d0c1d22379b420ec5d331529c4574bc9526b45ce37389d2574ac82a7495d0f2379d0d749ca262b88991746dd1a2b251bb3028c0e46e5d2304b8e39708ca6204b845a6c0933e70886ed747d9360dd485b2e98859746d93223b5d1725598f9744d9262b25d0f25589316d5c96a2379b55352ca423525d0b294887e23148872078885741c74e1d191bd6fcc86e6fc5d0335a826563fc49e63f5cff0a989fd6ecc87e2949bb269e5cfb2e988c173dd9420995cf34848de648d5cef23788b173ac6ee2e8933d4b1c7aa4b187a5739c12a2345ce33a58ea96cecb626ce46a762086a65e0467b19e977661686825925cdf2dd8b7a32e99d5736c01a06c5cd30569cc9733c31e1ca5ccb02c82196bfc09a6bf5cc3024847d72fc45a1bb4f07056821930dcb6232e4a6f30d8cb9243ca423528f0627f465310d843e16b44b7110865212d49072418a6e2435cb711685ad72cc9ea27b8725678ca266785cab2ea847d724c9ea27b8721278c9e22b25c730759c0507dc0d20a241eb07a81f56fac9566605bdf2ec847d6f1d93e4615bbf2e88c710b0cb1e21f82c10d0c34214d5ba731e96590d0c34204d5b2b062890964ccb2234099321e95af310d86dd179c9ea27b85e56b2c01a007821969eca5238e53d323781d20f093d224c58ff1fb98fd695cc4631091cd68ac45a14959d7207897e285590b6428535551c64667554b3551898e52c59d70c482a1672c44210e872538dd83e612898e58c48b325d8ae23af40f338d88b103bc0ee00080f1633c7fa70958cb1fe98c95f6ccb2329865d58dc3fa0fd89ee2a88b3954ac32e20183f9538cb3a27989ee2528ac20fb53b32b89bc5398c4ea39853af31394e14eacaf269543530c283514c9ca3e4c952571f89255150c56a150505f1429ca9072c6720724ad32b4905d4e9c6a272c51870c3918545dc7f645d4c8b28f8c894e8cade6ca53172c893154e5cbca5f6471303187114e4ca56690538f0cb9af1114ca2a6b24427109845137dc5de37d53832878ad268a49ff29089fd4dec6da6fa535b19294410b0c97a0b053532b2894305c89414d3ccb2675534323798cd4cfc6ee1b78c3231c53273238746337532310083160de8ea6672531b34e8fc94c5c97e2078a663268a154c4ca422be941d4c2d512596866a585530754a9c914bfc78a2b252e30ae9659497ccb249752bf60f95ca16f97fd4aac94e69e529f206881e6e9529329289ad49bca6625f881e328925f0c78a15449c3164494f270cd8a153b3d5e61a195dd2a9cfaa20a8fb92a4c1ea23a894927fcafa26b45e712787ee1ca45571ff9a1d12bca2a3c940cf05b9635028c0a206880ce49c84ae1558ece09d8aa512bc0a206880ce2c68b2612b841a3b344af02881a203392721798b1a4548b1e45289fe27884ae25691422a481262344a0745690f21f7913d244c08e2e98911179c0a206880ce3b380a206880ce179925e49b8a0627892be0de525f2c68b261078ecd179c0a206880ce17985352a4cb1a2c984163b34a030438535179c2763b3455703380a206892be3b344af4aa9341119cc062e040cf4cf85e6033926e49740cf1b09cce2808aaa1b086da30e933e11a84362ab8b222c987a203380461558b824a784ae20440cf03386c22aa8aae1e885e64cf80a20d785e24af926e0a040cf1b08aaa2ab87a217992be4cf846610d8b1a2c9827609b816203384160b3932201345e702881a24c193124a485664bf81626ef8a921b085e52a4d30602881a24c4929215992fe05884764c69bbe2a489e226b92e21b185e7179934d4b8c9e228183724c292e202881a24c1931215992fe2c886e64c9878218f898e4c592421f791ed4d3caae2aa87a14cfc0a20688baa11e808a024807e49792934c1931216092914cdd156310914d4ccc01a007822d12ac1626ef40cf27f8b222818b26033933212a88114bcc44210f87a93b3d3064c4857a4bc442b10a8ecd4ccc9fe28184a203352c718f88114acc0b604c52ab4e8857a4ec529b0229c714a0c526448527349c92aa4ac857a4a6527349c9332160933d49cc57e161938d49bcb1a2c9841a0488415497cb1a2818b262789cd142cc07e11e4b4b3758d5603944c72f284c5) (ReplayFast.packedGroup 6 0x20a8e2d7c0c0962175eff1039ad96dec38228a9b7976cc30a76c4b1f2c08b1d7becaf61ef9a217bdc3823cd48bf0378ae222f5deb2ba9de9543c3825435b432bc9b41653c3820c1994d7bcc9ea63b516331591612b5cad62cb52ab224885a4aa4efb02988aa03a8efa2f959473358be537bcbbe2f78dee6514be301b8be17bbc13600b81a97bac15e06a5ee70209b755c8d72259f85865af572315d85725a356ff7b996fe33597217b9ccce33296f97b8c56a5af54c353385665304d831578d817b7dd9e2f95edb15781b56f9c6d26f958db04898d921adb0e3c748372e7883621a84257afdebe4ec538f4e38ac60a45ed7108841a0c594617b4c0da25782617b3c2aa2855ecb0628905797c30e32487de797493b21c895e24e49c33a38e922fa8e2227089996cac8de6ca5ec734c91d97b0c7fa20e5a5b0ac9a597afce9e15699997aecc9a6875eb72908c6a3385eb32ba9d81698c2ae69883a542dc1867648d6a42d5eaf1fe94617aac07604d9ea700b81ad0eacaea0ac83a97a8dc7e4c75e9f2bc81867455e9b0e3831610083f109fc316100827d7a5ca666835e931038e597a3c89220a896a5359b1e5c55bc328d8c426f0411704583757a2c1ce7a149b331a89b17a1c7e20f25e830a999f56d0c38206189566d05e7f7648d99716c1827165e7b0488375633c1fa6335e7729788d10dec3160de46db2ec86d91c6c44210e871977bcb8e77b5e730e38d0220087a529fcdba3a58db62c588720768a7e24f591304b9911782c60a7825e6f5379e6b16b81a1799c0360108221798c44210f87ad797dc560f45d9b53182364fb525f2c8925d406d01a3109031695da5648f8c4e47558ab0a99d993bac7f23ba5767328877d592cb9a68f438b0e283ed3bfccd662a46a75928efe1a946ab1aa976519fc67e19d585b61686721a79769616d7761a1985962accce62a48bf25a882a22f550f21c895e074950d68fcaea68f5e5b1009a71795c4063965a973779a9601e82f9794c7c274c49cb36c8dba3af8e96272893d793c45a14a5df32c58e923a689da3709df10dec406296837a0fe4f3b1018a5a3ce8b3939acca239a5e4b03284c1791cc9a68d5e432958f150dec37a0fc5e3f18f87ad78ecbee2e05ad728b88722569ad62cb490f2be99362435e370cb9a130fc9a120ff569f16c85b616f96a666b9591396ca5a65c4c532638be23968c511a2c6821a2969d78cd1ae34e91b178bc95e48b5e2b00b801e04e5e2708f94c5788de2201a80725975e23582806e5e15e1f2e48455786c4d61155e172b183fd784c1da0f3c30e0f3597f28e997d783cad625b9a9d3d0cebe3d08d2577fc0b270b5d030e183ed331c1d23319d01764c55a64f838276458bf1b298bd730c03200f82213b9cee60995c9b14d852a02d84c96d6db5a77f598b200838e6878a1203383fd356cb8e22a80ee356881514ec53a66284910dec37a0dc80b201e9c99395c98625e82f91b6c6da730442b2e3842a2058e563785d1b68982be3ac8daa0e95c97007822161ac8020e38d022c89d19462d3524624cdf3108cdd619c40a0cf577366a9c960ca83fd26cca4e26c467719d977261a868e619467719d979219a988119dc66619d9781782c48a174405f01783a20645e0702b85c61255e035d4977e13a972977fd6825a285165a65607581868a5e05b5b6d6850213e96f96d6d6de14296d1692c63a6d65a230ab8f2d24dc8de25581d624d9a4a688429b0a682e977ec97a2608c8177dc4060c5827d682cc8e1d09a09538c1fe538840a2a68aa22528a0e0fb5df32a083d1765c3ce0f289d22758a862a2893e6688d256b3c9626b39c6a3b49d950fec31610183f977bc8aa205564b592965a1aa9605683da0e0e193216dec2b26f846e76de86e577ac2b23cb5de73e599cb0c78ca26725de334c91f9777cd324905ddb34c9211765c3ce0f289c67654cc7156993e3315c6b36e9c6a3a589be24e59233188a4a64854e310294e16f5ca1e6f55b0732a9b054ecca224ec5c9f2ba9c9d715c95e715462725386256ebc30a6eb48bf28888bd51fca2a51f5b6f2889b6d384ca2a3844e2f2538e2d775c9ce3495dd31b19dcf30c8c816aec9e66ae5d5b0749d5a24d5acf2589acd772c8822305dc70ae8ad1770cc9e33c44a7129853176fcba232044b719584b556fd4a209395bd76ec986260865d76dcd324934f031cf8f0176cc0d676c4777038877576cc73e0d65cb71529cb576bc03a011881e08689496b3c55a64f81d20f383ca2749acd741c3060f3473b74190661ce906d76ac2762325da72f08cb9744c3020dd5b7f25f9b7d6dedb7a1b75af31109af12c7c97a2c788e23009d1167ccb1e67c5da32c788e23008bee63d5d9f3958ef1331c1d233189d224e47ff1ff9c29766c0d26544edf2c78c0263d4a7734a87d271a83ca29d8a862cb8ede24d5d132fb9d1163dcb8264998f5765ca762cb5d932378e430748e4171acdba64f8e963b49c69763c7d60e09aa1635d8d60f45d8b)))) (q (q (q (ReplayFast.packedGroup 6 0xd18b4a7864d671008285077cdea35981dd6cfcba277e525332f8d2e49459c728899c5087c21e493585b25a9b3d086c16e086547b25a9479585d23e4e9cd2e49046a734b922519fc6a658593a6582869e599467719f985a19d46ab4888d3a487467f19f86a9585c6a64e9868e1a596156ddc8926dd52ff1e392fd74ac29e0bb54b352c953915cdd6615c975215a973d15cc57e15c97dd43dc38e43d5cdf6cd8ce1734cc4274a5c270d99ea64c747ff34087fd10ac05a10a4d5b0168d59337ca263374b7b2bb8b7920dc07220d5a5b28a9a59243ca422435acf0749acd6dfc26a7344be328a9eb12e5cb962f858e720898e54a6c5a64a6417705d88ed6cac1760d759232c099216c2cc0a0115b0718181a14f4c9564f459af2bb890964cc39664c58e776b80455eccb9a4ea57a73279b195c9cb622dc8c9e7c38c815b9cade6c2550f0e09c5912cc4b21ca43c70c383c550dc0766cc542b3419b053ecc5f666b4f9313984e27c744ef13b8f92639851614494353e4c4ee50a97a614697c113bc4ee3e484e613a94653e4c4ee51184f660d44ef13884f213b945531ccf9231c9e0213884f25d74f933e49f0a13e850a5ec4f935ca9726145973131cc4d21379f5d2dec9566ca4b6b1a096e50cdd1123109119012c12238640470cd8cbe4c683360118f6e3ec8fc26b18f666538f9232f802a2de804a2da8c720bb8fba31093a267b87b21d1950d3eccfc23ec80463db8a5a7a48f5e7cd98ee3ea5ae728989762c388726b94f9b2968411240c74667b40472408fc23de80467378d020a440470cd8f7a7098f9a01159632849a353e6c3023d98f9a3db87466588fba2be9b7e3409f81011cf7a011803a737880265294621029f89737df820cd5c273de8b260cd8cbe0c59c2674e8a5a39d9cdd74ec9023f05c273de8902200883a3f059d7323830a3ad591b74e89ba62f89ad543d91a3e653cf7b59c252ddc8020e385562849a11240cd3a0cd439b6668e8e39f8af22378b0e20a9ebe22c839a24043374f38f7a3f28b762958b1a3ec9f123f48c9a7ae99d60cd87d24a783027bf8f6e3e8950e3d75f132dd9f722be8fba25d8ace3db83823ec8b0e33e8afe3ea88de2a38e2a3f2929e7c48fa27bf8aa62889a5a3d95f733f28b862dd5f133ec8f5e2dd8fca1c18faa7cd8f6d760ca2a2ba8db22fa9f7276054d30e083c91c5c7de324871605953cf7e68fca2dd881a00a804600e87064a781ae3d78faa3e88f6e06194d21018f667c481360368aa64f354d33d78faa061881a1fa8aa65344b772dd8fc17e6cb763f29f463f05f97145850a5034ef728b999a1568ef52ddcb763f25f931088e5d29ccd0e29c52932c092912ddcb767e38f8f32685552ddcb763078f8e7e48b2a3269b1a1054f8f0119f9200e822e3ec929e7e58f7a56681da3e35f973ec895a3e85f937919f8f34c8fd16dac3060e09b697e2cc0e0885f8760097ea15e9745674c4020c599d17e0cd2e3f45f7f2bf8b41785c40a1fa560727f937a4c4551300a88220118afe63b9a8e2909b162fd81a9202c80a0a4832e785530b4c2951219c86865814ef73b48ad5275cef62758d251aac6767df86aa6165f7f19d86966165b0b6c29b5d5b9c69a5b94f7334c8f717ddc4067dd5f7b39e88fd7ddcafe2cf58db10098d94c5c3164c54ad72548ad57dccc3e4e45f13206802a01289fe7c493110cdda3268d83357d5ca4e26b5b7f2c9838e6df57832939f554c2d5124c2866e1a09781675cb1a29599d53cfca223138f3d2aacab62aa8a153b9cc424e84b2f3b98b2d494df7276d9251653ca3e1d3994d7dccd3a4925f6f2fc8b817daca563385dd32ec9dd1710cb0e2378ec27cc53bb08e93b970bc15a7109c2d30dcc2a30d8c71725c2fa0069c95759d52e53a85625455cdb0569cda70b4e6721c882a2379d6639989317d9ce862405a5321c882a0389a51636c3166365f632ef85397d7c4d660d5e3f3289f5163ad9fa0e38d0263a80ce78f87cd7d6dafe14b5f570b889b5632c31610098c97d4ca5633c5f4f31a8d496b7c1c267e50b725590b565fc0da28d83066b78cd665f5f4b0ac9ebd694caea28e9a526965f471029ad97d0ccfa189cc921f686257cfc3823cf5f3b2889e5f0749e5d2a0dc562768a824035d5b0e088de2559d5979fc38279f99f5692ca562cd8f0a2be8b8a2829a4951dca3a51d5ae73ad8e9e74a597f074895e21c83066b9997d7cdcaee237895676481867ccce7a242547f0c1947d03ccaee03c559f335959d7cbcc427385f2b10e843614a5a032ba9a017c9c7d277a5b830f88225692c8c279d8bae6e047131c48f0f3c39a4903cca2220a894e21c80f14e8c38212b43c70e093a22e683c55eed72a1a097b962fcc3262f5f233278c9645e53e74f9834d3c0c30a3c05f1f511942a134941168bc07a68b5f1b2b783826c28ee177bc05a77b5f1704884197c4cc6a0ba433700e804a0cd99d57c3ca4a33c5f0b5f085025e95e131f59e115f8d7aa56e85ce5f85f07) (ReplayFast.packedGroup 6 0xd1c7fa6c442fb16581a10b1c592068421f10f898225f8baa2e040a713a80a5065c7ca06840ef2f285f213240eb14890ad039c3e2105406f11b81a1019c5a2068400b002932a03b80ea4df81964db806e4a880664dd8b8e4d8821e03986ce1ad92e64d7898e0b184d9087c00a2ea9329039c00a4ca80ee039807e168848103ac98225e89f62778bb21b48cf231f406f03a800a4ca80e601f80ee1679be64df9376065936e2e386621b386b64d892e64d78cd201b8c261358c51065d376002932a039807e03b935610d897a27d89fa277996e2ed9372087859e74e918211e9be64b386b6148812a4df8cee0928195087c97a002932a65b80e64dc8bb64dd807e03b935627d89fa27792a209585a26ab847a6f986b6148812a4df8cee065d3624d787264d28cd21be9021039d362002932a277897a27c821e49982fa4dd800a4ca80ee06592e60d189de27e837627c936e23388aa41a86a203942fb4dd9266002932a03b81964b9834627789fa0dd897a27c89f61b4937e33b8cd2423898e4db821f234996d065c97a26180921b382f903bc00a4ca80ee06586c64df8d124d941cb1f081a1065cab62ae87a9064c45a06840ef002932a25e89866e4936603a92a24d892e61a483a243040eb0029bce4ca40a72ef9e05025c08244a40872e484de2ef8bdd01ac8920504057494821d014c8aa10a400b4d880524be800a4d2805649980b64d584fa123806a4d9857a4dd8b921138dd6358843a25f897a2618086020912a244804e4dc88f24a8814a0958195021c056499935601a936615e9376111936e79a800a4d280b64d584fa123806a4d9857a2e4844e3748e3201d827637a92e6021889204d833a03b40874d584fa123806a4d9857a2e4844e3758ce6002934a10e898225f8b964df8bca45e40574dd935613e806a4d9857a111897a0348536448805616b88aa244936d01ad2fa4d584fa123897a021809607282764b9806a029855e06d88f224493724db8b9e1158dd633988162289375029c1ca4b9806a13e848e1128dda39280a64dd84fa65140a707292e601a848e13e844a3748e32002934a02d807609d889204d833a10c4097021935613e848e1119266029937614d805622b9371015c05612384fa1128dd6355800a4d280963ec92cd029c05625e855e244936e4dc8b9e22984563758ce6355881602588f24b3826e06d4097029824203a40874a88062123935613e857e1128dd238c937603b93764d584fa021844625e898627c89f6277833a064926614d83464b986d60bb937e33b8096334936e23388aa45741934a8800a4d2843a2ae8ab225f897a26180b606485c24db8082013817a09c849240c45c34a884fa15f8836135c8a24dc419307292e6018848e13e857e1128dd63588086002934a0ac86f64b3827206480824db898e4df86be27d89fa0ee85f61c883e26b24193018848e13e857e1128dd6358800a4d280b610e897e261804e0528192124c2564dc4087123897a27d89de02192e612493766cf937e33b8cd247782b24314493021935613e92e601a848e4dd9e1e3748e3210cd37603bccd61d74087123897a0bc833a26182fa01e926614180964db8b9e02192a201884563758d564d5824e10c80ed123c6621a780e76cf937d021c086395400b170800a1a3866a4d987624d7400b0028b924dd400b1358de23758d56463936e01c80e64a8800a1be935e110862a74e926602a848e1218446124462b1358de24b385c200286fa4d787624d98dca381935615e85c6185400b03992a2378918e4db80723758d56371999266985c21358486111800a49980aa499936e12384934d58526499936e27c89de4dc88c6229825a3fe448f08c80ea10cc8a64dc400b10c935618a84921238b5600280ae18d92ce4d7844274e462b17192ce6df83e24be443316c848e02b85fa4b340e73788dd238c84d61b2937e03986f23338759039d2fa03985c23788dc666484321ec84461b28986260862a4d7865e1bb807a25e8b491b2c5c23788dc666480e63748432161862a4d78dfa1b292e60e887c51b2c97a261807a1b282f918ac7b22ae8ab618a87a910cd3664be81ca4b987624d786fa10c44db1e788fa4dc41cb25e898601e8b49039cde2463936e01c8dd63558dc666484d6121897a49980aa4da84da03992e60ce92820bc86d61ae937e072935d4a0c17e111936616185ae4a0536b0939355463d18e4a884d64dc936a020809649992e602a8252136536b3768e4a2ac897a2a593762ef8bde2249b16217518f3768e4a135937625e808e2ef8bde2f68892334918e4df4de375384d625e9cb9170c4d6121897a27d89fa1ca936a1708de23729d6672ecb9e4db89124a89cba15f9355759c5c23788dca27d89fa121872a4da9d4f7868053014805601a92664b98dea4be536b198866a76e935d170d36a1c084d675385c21245d4f2ef9375170c5c24d55d3b01d897e261815a7534deb25e89862d2c3660bb49e327789e1136c4da015869a)) (q (ReplayFast.packedGroup 6 0x6cdc8022fc8b956cbc2f26e95aef2038db968bdaee27f490f68b890d6c9c95679f5b0f01d9c254f4c3824f45ad32559d915b9cd025b94c7f3418c7d50dc26a50d5a5b2ba9a596adcbfe30280462e0591b75099194aac8f24aa58eb1fc98e96acc98a7a359d728f99d50e6c94e0e64f3f1ef8f3d6a9c94e6f0550f2bd950d4eedbb676682424ee5a8732d9a85221c8862345a970579d351dbc76e1b589a96a1ccaa2e043970e588e663d480f3a59985170c80e17046bb1ae86be3525a731919ab5692c3166cb5a2368c8055661c8de66159d35af85b65aa59c710892e5170c5c270a516310487e9233c7d27ae446f32688ce11b9161661c94e321597f1f49a21634dcc2634596310187e9648d9222e049b70b482de6c3484b21289b53c8d9ca49b8f21448d6be5a39122068595310e843e17f4df32ba8df10fbc3ee2ce4e67288894e39959472c39b253e0cf821b8591f2989d21638c8da2d558d77c59951633c12679d584b4028cf160ecc9e3259f6d60adb362e2472b5ee87291f1c1861f1581f1019ad9602cbf606847c71f183a55fec706692532307f827d2acc3162c98a6610093222ac83866f257f35ee87255f4c34e09483a93e0cf821b757bb285863a792536b1f29cb5377c38e1fe9bb92f4c21658a4ab30c58a66328936a3779a9667489860a78ab12aacd4e0c7863e551872601390ae1548bd22aa87a937ccdf24ec422b3248b12059830e08a57b30e387fa68457a321c894e1569ad13c6ca223c657931019a715e2c9ea2849e795dfcb627264f0f04b8f0d045c2da045538f102938d5d8c98a3139ba54d3c32e4d3574f0d7801e11e574302c87595cdda362008a1251856e7200838e1eb562f01d9e2a06b43e70f9962d596c1d678256437399c1e04a88d67d64c1b2ee9aa529dc1da2568a75305cc1a0118c150fbcaa20fb562f2c19351585c80e20e459758b923e46a961644493a6165907e0c1838228f8c0a68c922a47b9b6a07687d6323874636c8db668e9be26388d9e388914e11380d21c291ce12196424869a2a79481a1590cc0a48a9a8e29f9205585c596585962e46a8fba3ed8c0a48a88024b99a1e2e5840a27a903263b921a24d8bf26c1562f303961524ec1d624e562b0c59ead586c8024f355ff10298cd568c7f278d55271169c9953ec48a5f454e725595d522dca5622d48832208c1d50cc8d614c53d70069ea54dfcabe2b087a14ddddb26e18f01320cb8a3258c814dcc1d221c895e6d2536f1d09a394dacb26672926e7a553672a78abe249536309396d14d7c07604d4bb32ec8ced358cd62136927677753573c29f222e24d63358935668c92414d5cd1e777534b0858045358cb2a35884167779e46136532b6629e71358cd624b99ddd4bec1820e94d634be907e1368fba7779eba3028bfe1f490de3ed911248a927a358895a23392054bed07e28c90de47b911247383826eb52e7658994925fcd0225f52cf257997d25fc38e2c9880225f9a3505dc1764bf52a329684060c5836d16bd0c241991c647491c247382b2374444f16b844e41352832e2805549fd13e1cd9059499d7ba58652534228d3242051df7779239463d18e477857a15f9571477dc8a612518f5e4976216094f9457c97a70d9d7d158df86457856e158515f457978932ecc2a32e48335398831462c01a00b81b902ac0aa2ef9c11460d44a15b94393bed5a25d585be5d0481f1ea8ac22078d4d016c05a3be4823208881d45fca9a2a88179457df861599759158d802158984144ad12644a856e15e96b544ad682159967d449d68e5af912315896d50b2c6460b250f72799a85423c0ce3049b2a252506b2b899c5408d0225dd97fa158982d408d0225f7857a5cf502315b85665d4481f207894a011446730480461194ffb2c39ced38cc9665b94dfb5fc8dfa55c856a6024dfb1608566549402300f802206e4deb17197a1378db0e64746833788dea58b86826074deb1a6866a58a4de35d4964257f4dd70d9807a0ba4dd320a89664e04dc7096824256f45a32d8917d0a6c5a20a69735152c54a0684d630c18a325b94d5718e90ad339d6965bd866a5ba4c7f1928c39318cc6214185125d74c6360d84fe5df4c535ec8165309cbea2f84b973409c292d5c94a07098d63494b4b7309c952adc2a67444ab33c3872527ec35e6ca83962b249f70e0871d25fc9f6462467325f867260a866a5d846731a786725d3497f60e97521a1981d233ca5e69048b72e29f2233c483710191251f1d9024ec479f28e8e4e3639ab222d475f20090f51b1c6c66f7475b05b82211bdc6f6092825a4f546f74fb824656346cf5b693fa09394d51b2d05a44f874645546a32928a1518dd986186462b31b9431170ccfe30545af0af82ae41f45a3007927d167cd3a421459748e84db34e923d135cd3a47d44934758d3a474446f292846d123cc4e4e8446f3188ce1115cd3a438444f0ae90dd112c74e0ae8c4a59643330cc83fd111dac60bc443353781a110ad44a13d9845) (ReplayFast.packedGroup 6 0x27e803e4ca8b023c9481f0218bfe10d9b0a2ea945266d8b8216484e651c8b8a1de9dd22074e6361095ce6288e625f245cf2c88b064bf9eb9014c5ce0144f2729a8f255afc26a77f56ab5aa96d616d96bd565c41e5c195965b556336749e79587de36610551b420874647c546b105828550fdaf249e533b628946e22a98991dfded64ce9edd06cc18669840bb50f96d502bc0ba230408702b877e0218bf22fd80564a2926274f946a02c961e10d85a61649ece60e8f0a33c985e29292aa78197c616d97fd021c77e02b80ce51a808610d8baa01f99b2015928a2e2984a4de8c6a2998a5e4779a6609c92c27079251021c1a279b9c82158815a09a807606c9e1e23c891e5ea975660f88a2021550354085b6546477f02b85fa17a8c12011877e2fc805658c8436119983a1de8b8a774879958cc0ae51a877e2fd85ea5db9e6d51ac42a14c92591dfcc120118c0602b85ea16c877e51a843601f99b2572da8a51c546b50d9e6d1dfcc120118c0602b877e10d8baa6eb900a6a29b1a6f39d3a4b781fa105828d4aadeb254c4deb51a989e22b98991dfc42a14b925902bc82258784362ea877e16985922fd80561399d3e4029262119877a6bf8f0a02b9e06572477f5878baa10d8822015900a37a9262139835e0079b1a66c8b8a1df937a47792c249482b24aa4deb015961e10d88223018dea01f9a8a66c4deb015961e10d88223019a8a6f38de9587c52a7bc52ab587963102bd1de7539e064aa983e55997c66279db202b43230c89d017b5ded65275f0309d91257bcd72e4965eef303835d7b7d5ba08f98417b5d5320929569565c24a565533b095823a573457f4ce938a15f92ad16bc44e16b5d9b7b59ede6109d9a51b5edf09482565125ed754c9d9a4f25ecf01f8baa10d847a7298b4f60e8cf110ac42a2d397a97acd83e23e98412d3c42a2d3542f02285a66cc4b4f2d3942d52dd4b6559898e55c55af15a95ad74edd3a51295320949841069de6e06991217abd20a253922d7a9cba22e25e975c894cd71edb063fd572f5cb97aa71e98453c1c26e02f83e23c15e6b3ec8281016d44a56e982e60f9846335805977bd3e25124deb0a09ded125c49637a944977bd9be4b75d2368c83b95ddda9a5dd5b936a697a613259bf7489b91163c1621639b9938cca2e38c57e313994730158c0e78c4deb79a9841171c8aa7b79ded029c5c666f80a5139cdea5f841ab15781a910ac42a13a84e651c5e8f6c2928978bca4a297996d5e3c44e41948832979e7638e88814e5da324e5577733c8a5e050563b58e897278b563b4808962482560b58296395dacc5a6ad563b62788ae51a560b22888a651c4c1b2e48cbe1988c1a49e545f505976a19b9609505c66a1a69639141c5065e394161479775141d45e141850a51c545f61f850e5175e7f77084c91a8c97a1a85e7b10596d5767dd9e3c49c996e4db9254c5e6b09195b9587d586171961d0dac36a0d88a151decc561de5d3b7669d39792c94e43657cf6fe8f9a63b572f5cb84d213a978d5cbd72e14097cd78dd80216d97c978adb06183912d5c9d7262e25e1f4b79b064985e1b47c91d26e29239782ca5e7705e07753882a4775e0375391de7af922e77ecd3248d5dbb405901e6e28fd976cd56608e95c976bcb267b35d9f7099a9a7264df768c8df51c4cc0a0118bfe2c89ab666d94522608711569da36089543f5c284ea5aa4deb37a95ae16d95a537ac5be37a53e34f885be50f5d9b096824e55a5d9340f9d7f34b9039125c49651b824a4f85c9b14a8bca7265c2770985354acc07e4ac5d674549d5734e9155150c16e1505d4f776920974fd22634c921d115c4564395d3b4f282560045d2374893ca08e93e174dd0e634b90e9748c242093949d2d3c51a13997cd218d03a205cd3a40d40872e780722059d9e02145db2248861150c5da74f4497096824257341df2d38541053c5b612540af05380a602b81dd6bacba66ba5d134419d564845cef47c91ae12291514d6cbfe49e935a7db4fd72538fd572ec55e06c5cb707590d94b4cfda41c80de4164fe73f992d207381da40b4fe73fb910e07590f93f7d0be3f981da3f750bf07381d242f5c973f881d24365c8b4398c424374e432378e414bdd2f64424e432c58ebe36c8e8e3905c6f3fb8186442568f15f968d70ac0767bb5c2701d8341707c2b257b5c132d98bf96f9db4248a5be3471882a4705bdf060818e40a4d43350889d153c54e13185fd6a5c97a6a55bcb6d09231035c0d63fd80e240940d703680d64504a031178a016f0c1d66614cb7061914512cccb612c5bbb60b857e5dd59eb22b98410e1c3220e19a11635ca4e63599e9118c4620685bb728d8a7d46ec1ce07491b96ebcc0e0155ba701181fe2085b93512823656e58c70e3834555bc826631534b71b956d239c01e23952a32ba8af2486471b6d092190dec8061c6837914fc53e7c092a10fec2b237c437b0fe934a0de5b7f25f9ef268d5b4b10292e5616c18661648e72399b15))) (q (q (ReplayFast.packedGroup 6 0x3b592de4949e0e4744087016802e79b9c5e157843a08c9d22021928a02945937819d3d039c0e614d805a50b8591039c5362e29ea600b843a0399bce3168bca6ad928a45e45af6979e7d164c0e614d805a00b83ba7668876697902678b842b5829339039c53600b805a02f816a6e48b8a0ee828e6978a4a77480e6724416b01685f600b405b05a842a00b85922d79a2200b816a10a859242b8bce2d7805a5dd459305a802e148842a0169c9a164886278c80561df8c0a20284aa565812e58e984260085be573459300b816a10a8522726805a767877e68c92dd0d5cb622fe416b016835600b842a1648bca13080ca4ba805a6a6849679d85c640490264e5880a77b816a22b841e5c14593016835600b8bca164842a016843a2089a8a6f39d9d164d9be10a805a00b843a2f2886240488226a285c616481a237d94de2ea9aae2fe88f216b459366f805a21885c6326882200b8bca10e9f6e1de85360168bf6208842a404886200b843a1649afe4d5816a4af892e40945c7208802e2f2842a016888275385c6787944a67a9845171dd4e00b843a2fd983a7db9d3e1de9e062168de916bddee05a84ce23292be24b85c634e904105ac16a611442b10a9bad141cbaa1698bf9128c5a606d442b00b842a128805a02d85de1319a9a6a092b279b44a3016802e10a8b8a14884a210e85de2089f2279b9b1a3c2935d139cbf206d442b0168c0e12592dd0d5c496218405b016842a4a6802e2f2835642b8506759805a00b8bca0d590ae0a292ea6a684e62028415139c42a016802e2f2835642b929a14192590d5c5b251c802e17c85de3038bca208805a10a929a10e925a14180b601d84c67298ca20d58ce22e08c321e6448301f828110ac05a00b8bca208828202d90ae30385de79b9ece01541a77ab8966254920102ed20a34e920d029cbf60159d3e60e9f0e7814087559978662781a660f405b133802e0218c0e0169c9a14d812a04880a651c842a0688df67c080b910ac80a303802e208823210e855e2fc8bf62e587127b9870e29a946a761899e12a9e223be92be79e80fb2e781bd029c05a14d812204a80863039c9a202802e2f2882210e9a8a2e2917a31580fa0688df602940fb2fd946a09d82f216b95ed016c02e0218b222f28822133823210e8baa14880fa6ad8b9651482820a2845a6a289821d58bfa51c88f22478c224af805a0f693e2105833a356816b57485be601408700b8bca208843a05a992e0159a8a2e29ea64029aba33c9b1a03e917a30c8c562528a9227b85362b0808670c41a70189c1505ac02e2f2882210e85b230485de51c9a8a7a9900a33c9b1a3c28a4a03e853679b82760699d3e16b9e0103ec5226f3828102ed4de148828100fc01e00f8c6a0bb40a71059125021c2f20a8402f0218c0e302802e02e80a603e8bf22fb9cd903ec0863028c0e02e80a65af802e14c9e6603e972e12a9b0a2e59b825aa912d029c0fa5cb808630380ba12a802e30284e605a8ff244d9132258984257398a215880a65f2416b14a80fb02180ba00b9b0a2ff8b2210d8baa02285a66ad94522fe89822489ee902ec02e0218c0a30380fa02e9e6e5d080ba5cb877e14a816902ec086302802e30384366c28baa02e99b656943e7255896e48b40bb1df808610d8baa2ff9b0a03e807e00b8c0e02e84826a2886103ec02e0219b0a3028c0e766842a03e852e79b8f5605a95a60338bf266d416b0218c0e00b8ff23029002401816a4ca9c7a53b8fe905ac55e2fd8ffe39840fb00b80866c28c0a30384362ea99b65698baa10a9d9a00b808630385323fc84e6164974d02ec592139901100bc08630380fa05a802e4a684aa09a972e173402f05a80863028c0e00b80b209c80ba0f99e6d02ec0fa05a80866c2802e02c9ece09c80ba759402f05a80fa021864e79b972e2079eee00b801e7599ca63c5481f193972e03e82320218c0a1578bf67318e61193c16a03e80866c28bfe10d8baa01f847a11f859213995c905ac0fa0218c0a303842a05a929a12a864e09b912e58791222fd9cc5193c086303816a12a842a03e85cf139912d05ac42a03e80866c28bfe3028c0e0a0828e05a9e6e10f80ce05b8bf22fd9f6e23b99b62609d661de85cd05ac4362ea8b960f8933211e847e4d69d6503ec08630380fa12a853209a812a09d816a44884aa13982321578bf63c98e6105ac08630380fa12a853209a84e66c28bfe10d95ca6f340fb0218c0a303881e05a852e79b80fa09c83e705b92e608b416b20780866c28bfe10d8baa66d94526ad898214c812a04880fa0438272665816a03399b26a2947258c81e270c9dae1939d4629a416b2ea8bf6164985e05a94721aa961e4aa88fa540416b2ea8bf6164808610d9ab62609b0a2e58bfe51499b63028c0e2c88b8a1de9dd20f9816923ec8fa5c04f274689d7a46b416b08b816a1ea481f14a80863028bfe0a0812a03e888e04381226c28c0e2c884362ea8b8266d9452260881e66c8bfa6a297e268c9eee) (ReplayFast.packedGroup 2 0x483896a488402f00b805a3ec8086016802e7488055021c16a00b805a02f80e61489b9216b8a5e021826a709408700b805a0398b8a02f816a16b8a4a29789ea30f9b9214884ce10e9e6e717855e2fd80960219a664c7854200a9a3674f9d4e477859241a989e61e97865978bea306869a)) (ReplayFast.packedGroup 0 0x29ca5a6be408716590dd016d03a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,24060665864),(2,55399466),(4,22181617672),(5,32936921749),(8,27425580685),(11,58816572),(15,8777769255250571),(17,105667),(18,8772542816397457),(20,1894190603199847945),(21,66711776),(22,8739769932640337),(23,4830008073718340106),(25,49629740),(26,11565311005257),(27,24336730668),(33,33341648980),(37,28507736713),(40,58554549),(41,15483398861448),(42,970258039749507813892),(43,14870436188807),(46,33344819272),(51,45176463),(53,13766481687049),(58,15828877396617),(59,25683381894),(60,4088545417140809),(62,1244720560422002692),(63,17133872687239),(69,7612285319457925),(80,13766483845257),(81,1533409089457764889),(83,5299825340776992262),(87,8811378329066123),(89,19670830431773),(93,4006951489757085355),(100,24337795628),(101,49637932),(104,88108),(105,15420864111181),(106,9914565593133),(108,711282484719254774280),(109,27425579149),(111,1803166914215944196),(113,23523794952),(114,45120029),(119,10491890137583117),(122,3735817411837107844),(125,21512920073),(134,6133853018201734),(135,30925477541),(137,14179607584911),(138,2290930479854796317),(159,21380801166),(164,34291150495),(166,605513308098645467255089796),(168,12252775786643),(170,6836922120737924),(176,16933634019990),(177,44911148),(178,17205419928211),(188,28501422229),(190,49632812),(191,435270455049298007042056),(200,21516592782),(201,6838365632402564),(204,7297071899817102),(205,17070925867550),(207,59085472),(208,7048510060961924),(209,1792492405704369972356),(210,19248976242696),(212,9857678894709273),(213,60659884),(215,23399061130),(218,4439367421643797129),(222,15486490066585),(225,7894379578339475),(226,11016496290955),(229,2125490677413214504075),(230,4298345173783069),(233,19524392069132),(234,9998206727893516),(237,5118802502559740948),(238,47795855),(240,19657937923086),(241,1749582217047980564),(242,19662099985422),(243,19662106279438),(244,10066995192540174),(249,15420832913937),(251,7931348643556494),(252,13078217176214),(253,13078217176206),(254,1533938094539289625),(255,13078081645710),(265,20075359784997),(266,13494286062140),(267,20484992816653),(268,12942391724172),(273,30246252693),(274,8595173534886425),(275,28494031381),(276,45656336921),(277,65126428),(280,30780246572),(281,32540548770),(283,8989154673525922),(285,26484218506),(286,15691170269828),(287,15692244011652),(288,11358212528261),(291,2994801917835801),(292,33344809012),(293,12938356226065),(294,174925),(296,27423744141),(297,31050257032),(298,45700749),(299,4087236378506265),(300,15899748556438),(301,4114121709656544388),(302,12530342776463),(303,15829952975015),(304,15828877659782),(305,24471752326),(306,15829952974470),(309,33333756470),(310,33341620820),(313,30789410957),(315,43585577),(321,53561997),(334,941758346789254090250),(335,4060712797184802457),(336,11773486375055),(337,20492642702858),(338,45962796),(339,1755725476707304019590),(341,66972847),(342,211791),(344,12942121672749),(348,11704359481389),(351,7436843820808237),(355,22994559117),(356,8952252181090373),(357,17070924277789),(359,33325892120),(360,33350340308),(366,1137056932795525645),(368,8987709007545503),(370,17484855922716),(373,23398010502),(374,15695472822345),(377,7648090019355688),(388,22725866129),(393,2292126543291641391),(394,8072368540183188),(395,21035421296146),(396,21043474884659),(397,10523500694491152),(398,8142874722520726),(404,25278367372),(407,16654588274322),(412,16791486097968),(413,16792832002101),(414,6626916070092853),(415,16792828323893),(416,12254117390896),(418,8596278272615957),(424,8777843493670038),(425,34144842316),(426,33344821324),(430,15490520279731),(433,16860340898436),(434,8738253811249704),(435,11013942452241),(438,32927468181),(441,4476100042206569620),(445,11014210888209),(449,65389261),(452,8987711966891682),(453,8743762542109),(454,1959032770033302125073),(455,4263158245243418),(458,1163753641889991977685142),(462,12531143864889),(470,7259960828305030),(471,34274895007),(475,14664815966901),(476,13078217174155),(477,1750639125022396953),(478,33484826325),(479,12938357274641),(485,34290903733),(486,25550742698),(487,7586881547922321928),(497,1533938094539286545),(505,19523452548121),(506,59091616),(511,17554119155362),(515,29216401035790),(517,30102581776),(520,99982),(524,6274522591290413),(525,17141390455444),(526,30248877721),(530,8599858837792901),(532,8072368135432852),(534,28507738309),(535,14595962014340),(536,33344790544),(537,15696547383940),(538,917894696594267584400516),(541,65376904),(542,19589218446350),(544,17488220085384),(545,3898193289025228932),(547,15833181032070),(551,19657938711054),(556,7516303142908367898),(557,33479296162),(559,2093335253306593809),(562,52791432),(563,66974271),(565,13839371951271),(569,7755157955745931),(571,27702433418),(573,3848347209169083053069),(576,2183829455355263513),(577,22825623914508),(579,2079102966554844799113),(580,55675533),(588,11757088458443790),(589,2784863249512977),(590,22962927590929),(591,22962927864846),(592,53581455),(594,27836124302),(607,34283296927),(612,11970670340647492),(613,29045396164),(614,11970670340647444),(617,16866927020693),(618,32805067465),(619,15147331848340),(620,17140733536921),(621,1968079205579958332047),(622,15212553264813),(624,1583064343237208938662932),(626,2649308844859268281358),(629,28398221556759),(630,7588219999861902358),(632,17209454072986),(637,4263158245244445),(638,4511425704490522795),(639,30254925972),(640,23264043653),(641,8949360045358632),(667,8953906152959155),(668,19532870859284),(669,1206513731101948584943135),(671,2649236575264832241174),(672,1018473647945519507741355025),(675,7570346339377648666),(676,27835048587),(681,14595960640069),(682,40943980073260655994982166831546305668),(684,2300445528026483864209),(685,14863977950741),(692,7984500744212),(693,24202298039885),(706,4263154077413900),(711,7508523752178842),(715,896327513966534466572),(717,59095241),(718,30256771232),(719,30256742553),(720,30256742033),(721,33479299744),(722,3826312857559310479),(723,17140191681186),(724,64329900),(725,501451035869788665234076694),(727,12530342776457),(730,12253555608085),(733,17553577295512),(734,22825489685009),(737,65389276),(738,127732),(741,17554119163042),(742,147229),(748,17144227410085),(756,27829026457),(760,23380213643801),(761,24755145314344),(762,213845),(773,17556007116450),(776,8811376985584781),(777,28671613352473),(781,8953906156906678),(782,17212950832818),(788,1172757472211851555857),(792,22038991369),(796,43599913),(797,33350345908),(798,33350330548),(799,33081648821),(800,17144361363636),(801,11757088458445326),(802,19257708261896),(813,7189162154533389),(814,8953906156915894),(817,2820185056354828),(823,13237654827084344),(825,12254120550453),(829,2092913037880341012),(841,26267917806654),(842,34291182782),(845,16864779537028),(847,3681070253720017546),(848,849632184013104097294),(849,33484826825),(850,32808217236),(851,13353362459780),(852,221977),(853,2051487102957728377993),(856,55624276),(857,10946970197132),(860,217873),(861,221969),(862,4385324640052536982),(863,34273585817),(864,53561901),(867,215833),(869,5065147713282672648),(871,213789),(874,221981),(875,19735533101081),(879,219935),(880,221983),(881,9776969032201),(882,201509),(883,8777775847933090),(884,6677217972756),(885,12391154001033),(887,17205148080799),(888,1792763079285815452804),(889,27836125838),(891,1895035234288684559),(892,1533938094539289620),(894,8597928905074733),(895,217903),(899,2092772301059929108),(900,2092913033848825864),(901,2092913038010362900),(902,17131724417160),(903,211767),(904,215863),(905,174903),(906,215893),(907,850138279326084241416),(908,1750110876922034710),(909,4402422312391178288),(910,29045396104),(911,59095256),(912,576978741138354081641489),(913,65389269),(914,208745),(915,215881),(916,8811376985606810),(917,28367202948),(918,59064473),(919,48054431),(921,2996110820121608),(922,17136699140758),(923,19662099985433),(924,217929),(925,30247042713),(927,213837),(928,14782944188054028),(929,217933),(930,195413),(933,217935),(936,1750392832129249814),(937,11016496292491),(939,9997661133613073),(941,7444104811786046486),(942,7498148007314492438),(943,7516303143849202714),(944,7444245549811274778),(945,215929),(946,15483531443228),(947,3212344186721561108),(951,4115037674116039834),(952,19661164658202),(953,4263158239476249),(954,33468279455),(957,13039868489),(959,16792817006649),(960,10915890115400217),(961,6732194714558093),(962,65400009),(963,595841864648237879512083593),(964,65376951),(965,66974424),(966,1533938090377750545),(967,1792762621681473227908),(968,1177920686343361721344650),(971,1659510221278818836),(973,6058736368154),(974,17553713610393),(975,5850967325210),(976,600867923725629537156122),(988,34142470684),(992,3139339580075857195093),(993,7568867561991580686),(995,66974383),(996,5851894027407911),(998,15491049798800),(1004,44125839),(1013,4042484460955146825),(1015,7259957174745103),(1017,14179607584783),(1022,14680278366460442),(1026,17144361354402),(1027,10068163423644689),(1030,8740317004098064),(1032,12942121660461),(1041,12527377609257),(1047,18281157157),(1050,23380213668425),(1059,27835062443),(1060,12528158519831),(1067,15828877659785),(1068,15691170269833),(1069,2784860963086856),(1071,7259942007349775),(1085,65398983),(1098,12942121713709),(1111,2309849961116707412109),(1112,15490512138384),(1113,30252806801),(1114,13081981577898),(1115,28391902055438),(1116,2092913038017704470),(1117,17548747565740),(1118,16868812883106),(1119,15209858668683),(1120,3392697615340816904),(1121,19661164658193),(1122,27425577607),(1123,8597928099768365),(1126,3825468013987003935),(1134,8987420938478095),(1143,34150131796),(1172,34150101016),(1173,12530331975199),(1174,34150109224),(1175,8986886527348377),(1176,34150112302),(1177,3212414830327654950),(1178,34156403758),(1179,17140997254809),(1180,15349719308333),(1181,66974361),(1182,8777775842945698),(1183,6415121008323112),(1184,66709728),(1188,17139791923348),(1190,44124813),(1191,65376963),(1192,28507683357),(1198,34150104094),(1200,66699292),(1201,2347246724112060071066),(1202,60641956),(1203,4262747667444241),(1204,7048439728713737),(1205,14037734197265),(1207,34150096912),(1208,4400728506265266713),(1209,66928799),(1212,33603798682),(1213,7473132541086238),(1214,9996490889242641),(1217,22323204137),(1218,16791486146613),(1220,32808217284),(1221,17556937981593),(1222,65111649),(1224,27824829073),(1225,13237654558633497),(1229,17070928489000),(1231,4475607460997318804),(1232,3242470413732932),(1233,58542121),(1234,12938083858444),(1235,34273585823),(1236,4511425704498377871),(1237,33473004706),(1238,8989152118135458),(1240,11002636933641),(1241,33742489740),(1242,12461758829196),(1243,2183897761444019738),(1244,2356472129819516875793),(1245,2290928621338243601),(1246,32928516757),(1247,27296102578),(1248,6677218756628),(1251,17553713610385),(1252,34290919649),(1254,15489719176334),(1256,4087236379032089),(1257,34146939476),(1258,9997661133616145),(1259,5848685621782),(1260,23376050819604),(1262,11014211964945),(1265,1293724757577654612497),(1267,15418705911950),(1268,1425851493431651345),(1269,27418237575),(1273,10033596720490504),(1274,9893138809500692),(1285,3392979916565015077),(1287,16797136956100),(1290,64087735),(1292,7085758439051912),(1293,23123008137),(1295,4494221231590042260),(1296,34289608370),(1302,10104240880494604),(1303,3392981027888591413),(1304,25543126158),(1309,9856644067895313),(1310,3535612483677987336),(1311,1533938094002944537),(1312,171853),(1324,4402419562538360844),(1325,2254040223951671818252),(1328,3392699276957342220),(1332,19662099986958),(1335,12942121703469),(1336,30253334161),(1337,3427737336827879950),(1341,12941310087213),(1342,2253931361294928862761),(1347,19522379332113),(1348,30252828304),(1350,7893826725527609),(1353,8104936864307881),(1354,12599194369678),(1361,47526547),(1371,17000732897861),(1383,11014206943758),(1384,7893898542003352),(1387,1737061390985903479821),(1391,5005812305239049),(1407,30244945553),(1409,15490522110117),(1412,12254117404725),(1413,17553711513241),(1414,17553573093518),(1418,23529861774),(1419,7191378387868297),(1421,15487425658510),(1424,1996074603893636027025),(1425,10104245042033676),(1426,10103764011989530),(1429,16860746704530),(1430,5443132183260451345),(1434,523206406244960497693665814),(1443,3392488159987390989),(1447,5921977156263467),(1465,34272269471),(1471,64045177),(1480,6626366317419021),(1481,65392308),(1485,66928270),(1486,3068228997557279244),(1496,4473914199233292820),(1497,33476144821),(1498,8989158975564450),(1500,6697561039388314),(1503,15761233498788),(1504,16796192172697),(1506,16996433733777),(1507,14592728117269),(1508,34284584601),(1512,28391767314958),(1513,65392281),(1516,15416692650134),(1518,2272956331814239162006),(1523,30252809360),(1524,352252385969729494486747719697),(1526,17556665624210),(1532,1163753641889510270259350),(1534,65389257),(1538,105004),(1543,33479278233),(1546,17139657445573),(1550,17144352430754),(1554,17141808071842),(1558,3535753771460344337),(1559,15695473642153),(1561,30251761297),(1562,4601426640569989279),(1578,14868008937993),(1580,24202295917081),(1582,10280714513697284),(1583,32931145365),(1584,8738255421894713),(1585,3500961729890296964),(1586,23529861777),(1587,17138179453585),(1588,7261060746520208),(1589,4042732135767421588),(1590,17133874262673),(1591,33484288183),(1592,501431491454226884990874646),(1593,26218151056),(1594,17548073583775),(1595,59093197),(1596,30253355662),(1597,2125490677412811850906),(1598,5984022775561750540),(1599,24609382057),(1600,174877),(1601,12004196973291532),(1602,7473132681384593),(1603,7118946850904203),(1604,13835339641494),(1605,13835337804948),(1606,2263624766873289449133),(1607,27835847321),(1608,4494115681028375714),(1609,17279518606498),(1610,2125489690048142591130),(1611,34145393831),(1612,8987161403160715),(1613,15147331818117),(1614,17075369240229),(1615,211743),(1616,147217),(1617,7444245411029359130),(1618,34267545238),(1619,8322178365977),(1620,25547327118),(1621,185137),(1622,203557),(1623,26486067365),(1624,30254907033),(1625,199467),(1626,8326479624729),(1627,28506688165),(1628,59093152),(1629,10280714513697293),(1630,9857472864203286),(1631,3443991207833516569),(1632,1206513730503195102030862),(1633,22962928652814),(1634,34270697119),(1635,127605),(1636,199475),(1637,52530831),(1638,44849470025),(1639,17075373435059),(1640,196431),(1641,199463),(1642,24473325190),(1643,22825623917580),(1644,24204364420),(1646,27836108423),(1648,3811381663634458186262),(1649,17553573097616),(1650,33468270233),(1651,59095200),(1653,7444210364093853209),(1654,4263158238950425),(1655,23380884732441),(1656,45665790484),(1657,29712021682),(1659,4087235842161177),(1660,8811239547181722),(1661,9997656972077073),(1662,48053902),(1663,3843905110712587398),(1664,9998210889430041),(1665,196399),(1666,10915477798539807),(1667,3897948306243662481),(1668,4041922344110338198),(1669,34291184318),(1670,33484295896),(1671,66972862),(1672,65126583),(1673,23380884744733),(1674,12461489343624),(1675,1569904773301517074340364),(1676,130743),(1677,66972831),(1678,2127673134846066202),(1679,9998210895723034),(1680,34290919640),(1681,15695473642133),(1682,3843903804776723089),(1683,5912387943879447048),(1684,785430559880017885721),(1685,33341663349),(1686,23376048437785),(1687,65384631),(1688,1082837881437034504),(1689,7047339143139972),(1690,8670227180917398),(1691,170781),(1692,24335165587),(1693,59091657),(1694,30253355656),(1695,5588619561984085017),(1697,17004363345570),(1698,17142070733474),(1699,59087561),(1700,30252831392),(1701,2309849961116707397773),(1702,65367705),(1703,24202299088921),(1704,19662106279450),(1705,4263160801694220),(1706,65383093),(1707,26488166565),(1708,3680572646977970700),(1709,34289076386),(1710,127687),(1711,15147331783189),(1712,4263154077150216),(1713,115413),(1714,11978433175173),(1715,6676408712721),(1716,14536584854256145),(1717,3419216906848264),(1718,65389216),(1719,48053775),(1720,47270111824),(1721,1118157802722487996950),(1722,27432946317),(1723,19733113246222),(1725,9859950664497689),(1727,28507736741),(1728,26749511816),(1729,23098318353),(1730,130755),(1731,3681985254224108169),(1732,917894696594268122326148),(1733,3970640873626081412),(1734,65399961),(1735,14595962014349),(1736,17213353486002),(1737,2784860963088401),(1738,27291900075),(1739,4475042307171708948),(1740,11839114910340),(1741,17549550240927),(1742,33350340276),(1743,64333492),(1744,2784864855931409),(1745,8597925937834525),(1746,34284584593),(1747,3536461239548154380),(1748,1071499419523797518348),(1749,11757019470249489),(1750,43073577),(1751,19662099986966),(1752,11016497343503),(1753,59087513),(1754,10068165572442649),(1755,1533938093599765516),(1756,8811507692912670),(1757,27432126537),(1758,2994939759442457),(1759,34284615839),(1761,159513),(1762,11422951961),(1763,9859949053882897),(1765,3500820990655270020),(1766,11841933744778),(1767,5138402540597580826),(1768,33484292791),(1769,51199633),(1770,6626360531646506),(1771,65126575),(1772,8037527227046089),(1773,2649291673991523352086),(1774,6625940014651917),(1775,33350345940),(1776,11757019470257681),(1777,28388538203665),(1778,2291111458657049262609),(1779,47270541),(1780,1071499419523528271884),(1781,23380216818196),(1782,11970669802986004),(1783,14038112418317),(1784,7191379982977588),(1785,1959068798692882135569),(1786,617735029999551124986143246),(1787,19662099986969),(1788,30251749447),(1789,15488912020113),(1790,59087520),(1791,2092664754139312662),(1792,13081980264109),(1793,22963063396878),(1794,22965345098254),(1795,14041762306697),(1796,63805612),(1797,1893238906763354116),(1798,25543392915),(1800,1173105870144709073384084),(1802,7048714606680713),(1803,7262022815260301),(1804,3500750621911618697),(1805,15147331820165),(1806,13975596903566),(1807,4902630611648519176),(1808,1126911603785847813132),(1809,29712021674),(1810,4403268670215762066),(1811,4403268670215775896),(1812,33350314163),(1813,2649236575264828042257),(1814,9998689912501265),(1816,14045251968653),(1817,3735817413582200452),(1818,19735529954830),(1819,7188488918678029),(1820,11757088459218449),(1821,6133165420781190),(1823,28494080647),(1824,12942121685037),(1825,3681071148952526477),(1826,33341631004),(1827,23128252557),(1828,29175148210),(1829,14175547701263),(1830,24473326244),(1831,1071499419310914807825),(1832,17139786148505),(1833,8775843361131652),(1834,24203315844),(1835,16789594468393),(1836,29173310630),(1837,14162527789583),(1838,7187526471714861),(1839,8597930390147732),(1840,14179604701327),(1841,7895482984604200),(1842,6132957785691273),(1843,16930540702873),(1844,23380884757065),(1845,58547367),(1847,4494255456309579973),(1848,4265291911305801),(1849,14870436729489),(1850,8740318087563412),(1851,7893829690638375),(1852,8950730936851528),(1853,738988346639628114956),(1854,30792585926),(1855,30254860821),(1857,19662099984910),(1858,15489718126728),(1859,11757019469455886),(1860,8950597801250879),(1861,5984022706571452940),(1862,4263158245243404),(1863,3970782154280478853),(1865,11971017158466116),(1866,14592593963652),(1867,11758256690334734),(1868,9997661137811994),(1869,66711580),(1871,34150127692),(1872,24609382061),(1874,1588262417554745356),(1875,34150125640),(1876,10066998415078414),(1877,33330086440),(1878,2784860963089425),(1879,30793642197),(1880,8988813087566498),(1881,33344802856),(1882,49903779),(1883,21512917007),(1884,29179614350),(1885,14592735267477),(1887,33323810320),(1888,5179121528474974745),(1889,8988813087564962),(1890,7613663600251013),(1891,19661164658205),(1892,34156388368),(1893,10071468410420750),(1896,7754814356800666),(1897,17488097961142),(1898,13838963778189),(1899,1163698193149439382459524),(1901,34156376161),(1902,6415945664866832),(1903,32946890932),(1904,65392344),(1905,4088064381053465),(1906,31061021380),(1907,16866929109171),(1909,26267917782590),(1910,34143781448),(1911,34146927188),(1912,34139062838),(1913,33463022134),(1914,2994940296313369),(1916,3091958432413905595406),(1917,30240748174),(1918,34145354318),(1922,65392329),(1923,24202295128593),(1924,19664387989023),(1925,30254907025),(1926,7895892351827993),(1929,5639131145183759),(1930,6133923054901777),(1931,33477200549),(1932,33344805934),(1934,16661037286562),(1935,65389239),(1936,66974433),(1937,66974367),(1938,14167104066076),(1939,24338846374),(1940,19526677969434),(1941,59063961),(1942,34267280017),(1943,1172956300338697876497),(1944,33604322970),(1946,11567324534920),(1947,25277581452),(1948,34274890911),(1952,10002611217642513),(1953,10071464107324430),(1954,10071464107324433),(1955,114883),(1956,59060881),(1957,3392699554543466541),(1958,25543127697),(1959,11686650724760081),(1960,7472851218407561),(1961,127717),(1962,7191376240384649),(1965,17144226359989),(1966,66974398),(1967,5851778945556),(1968,30244945561),(1969,34138538548),(1970,11686719444245009),(1972,4902700979855825932),(1974,27418237485),(1976,3392699266219923981),(1981,6058736369181),(1982,4267729238553),(1983,33479275153),(1985,850138490570293909512),(1990,1750498385116020253),(1992,17144365810850),(1993,6726064285694489),(1994,86691),(1995,8326485940809),(1996,14502294250099724),(1997,5439181568529),(1998,1172902257143169430545),(1999,2092772301066223133),(2000,4473854447873583),(2001,33479278225),(2002,2996110820129305),(2003,17141404625556),(2004,65400033),(2005,15146924716692),(2008,969428462899818417674),(2009,7659361836674353164),(2010,33484826849),(2011,16661034392226),(2013,30252809881),(2014,14502294250099780),(2015,30252809873),(2016,66684537),(2019,66684513),(2020,15417766391952),(2021,5779596979229192)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26329,get4 s26329 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26329 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b1903e4909e5642282b21f18f8648441b306c835a08a87b208485ce22c9e926b18f86123907e44491ce7be87de78f91ed123c8da3fa8ff20e08df241c848e4704feb41590fe3139001236d1c64429076123921922cc2121ec88da3fa88b26b19a9a41148b35fe9a9a3ff88b23fb4fff22c8ffe0af90fd3ffc7c622c9105314dbe640c48db5fe91fe471910a0e08f3e22d41b3795822a40185ce7d1835a08487b23e188da314821223687b26b181b1334d9c23d541b347b91ce41f9032481873603681b1314cff22629dba1f190724708c4e33448db47190764799b8a22ddac6486422b0d685ce40188b6795892e08487b27bf97fa411822a3ff88b333e838225d8b124108c920c387de31481664098db236d8a223fe88b2276902e236886e2d550430e0901e47881864ea882a25a8da63a189053ffc2127bf97fa1ec892e411822a7bf8fee5fe910625a821271b892e4bd8b8a30f906a3afce2a3a0422b25d8b122bd902a47f91e64428a2233e8c92059830e0e087de08a8db2715886e3af98e248548b7401835a173904208487b26b197fa22d905641b8f7733e871522dcf763ed8fba22d4f770ac91223ff90923dd8f7a22d4fff4408ffe4785123479910a424c7de77a504744490324868efa47b50430d685ce29590423d88f662e28c6661250436b19f4629590422e28cf23ed8fba7c850430848b8a30f8be23ac8daa0ac87b20e99bde065500778f85cd400caf63cccbe212b8e2a2a28f32346435b1738f6a3db88b5038c73e0388f026e18359171ca221714feb1049ad93e1d7fa1734eb708490d5173cfea17388976b1923d173dd363fa85ce40e82124889e9242187b22628a2a3ad920e61988964469a567cf91d53adc2b23ad94e27af92313adcdf20e09119225ca2a25d8fea74d924e2c4821248885ce40e87b26198a52446838277a830629a9a0234887ca0348d9a3ad81a22258f853ffc38237c4ff326282b25e34feb74d85ce08487b21a99d927a49ac60218d2e4228c4267793a23a7911e15694e2619840a2d0923648499722a8998627b9b61112c2f231e84493e1c2b269699020ed4e8b3468e8a11446b321c9341173c2121ec86b2173924e4399222795911a6d0838248c93aa366993e7a28c1246c45cf1ac8d2e1738da36b19241173c21248987b21739e5644745cf43a8a5a6d0838238f8a9a48d81864ea8da23698e2a35c9cd2173921273c80d204b8c12070825e456860a46d4f570618d9a39e83a673f9e9d3c9d21a47189f64424efb0e08c511accefa421821248887b243981863c987ca47586b20ab920e0e98b363688afa38a84520214f273988de30689222439818642182b21f183a64838da23698a5238a8e866968de220989951acc18647582ae0e98da635c8da23638a3a036947670f8352698830607091f667e86b13beca7a08487b234b9d3648981860858e636b180852a0cca21c9c31e1c945e721c8a362c5830e3238a823e142136d998ee29585e642185e608498ee27a89de6fe840a2bf9a8e413905641c838229e9a323408556687906e41887d21da830e3239aa26ed99f241e4a7b34b9089179c21263b8a566fe840a6b187b21798a7a2b290e669593a244645e708498ee2959ac629e8aca19885e52b2c59643b45e763b8a5627a9bfa10287b21799a1e1f490e677a9119179d8ee2959bfa1029a8e1ec90e6483924e4468a6a77a80e21f487e21f785e647d4a7b3988c0a398821263b8a5628689ea2779bfa1029ac62bf9a8e2c687b268c8d021559a1e1f4876a2b288da02189763be9dea67799da441910e4408e9e29e88726754efb42490ba436909643290d207688723239df224f4e6308498ee2959bfa1029ac61ec80863108df64e89d3537dcd2e4474deb4228d2e42142131c18211334d1e247092060c287366ff4a6b0e0830629a42170ac83a63688e2a67742130849bfa63b841227a9a35084cafe33498ee6738412279939a084821671d951237a8fce7684deb33495122bf98ee6738412279939a084821671d9da234b8fc5334dac60219bfa1049a8e1ec8cd243a903e493908a48492362ba8c4267699de0ac80da25788723848a863a7830a15691fa6b78931334dac60219bfa10498ee6a39d367648d2e421920e48c82b22578df648380da1ec87ca37a81a233491f537dda5631e82f259d4deb1fc863e7244de34888b7a48c45af2b985ad356d9463a74cd30c28182306ca2a0ac93e60e94bcf28a82b20d34a6b28a9a020ac93e526cd9f248c454f654854e013492f2be89b123ec1d244048c75b88cd25b74897209886e22588c6483481f1ce98c11d3c33a411873e47d46b3446874e43f468b1a296ee1ac9685202d3f24d894c91d5da566cb42bb43190520ae97611c8c69a447470f7068de11a6c3060e08aea0ac93ea65e464f3239a7d177c6421c840a710180a5173cc42749906a2099d0a48445c72b89f0516fd71e5b8825a50045af2bb921905ac24a09593b5039c25252440bf41186c9) (ReplayFast.packedGroup 6 0x1b4846a76143d306c91160e090365438d9a64f8ee230391ad084c2e2084435b06c835a42183d268c844a44688020e38b765dc855e06c92e65cd998a09c826e5b985321ad9d661d38571112c35a68c91f62bd838206c92464218a323f28fc634087b230391b27639f1a1f58db277a8f2e3678aca0a99d3225e92222c0876e084920e2e5895a1da89b10f4d08640e842268c91f60c283d24b991190f4c3825438d9a64f900e30292310d6cd3a1578af606c8fbe0d683d244598ea54681b24458d021578d1e6dc9736662826e5b986b615c43d306c90821ec83be0e0841668c8c0e47c91ae7638db236d8d9e36383b2322817e034828d0d6d0823408d1e10890366dc950e366993e46e889d0aec51613896b108aca4621242132c0885106dca9e4dc41b30ae81b206d8c0a1ec83d27a4844a193821208a9ac60d6422b0ce822a7a48c0a1af86ba7ae8f8e1f48fe60e09a3e2e694d11afd276446421319383d206c821249d9221193c1b60f4844a06c9e920ae8c0a08487b219386be0d69a761bf8c0a68c8c0e3f9871e40b9026407901228d8872661830e32387c91c7c3826d093aa47a91a66f18d991bfda76302910e3fb91063d5855a6618c0e3f946bf6b18f25193c1b60f4844a06c9e920ce82ba08487b22628f2608a82be6898eb236a89f671b83a5112d79206c43d306d82ba06c87b21938af211286be6b183d22b2907e44491ce65f9eb90f4c2ba1af9ac6112864e06d81b230287b21bf8a567ae8f8e1f49a326908c3e1c7905608a907a41b90620e0830e076964a0f4471f4e890fe6e291011bfd11a4219a564e846bf112864e0ae81b206d8d020848b1a0a486fe42186be2078aca2908afa69d9e166a5920e40e890e4f146ff79181b1112ccbe3988cbe19382ba06d81b21ec86be11283823b9871e08a444b06c82ba06d8cbe1af90fe11290551afc98a3fc8d020a4881e1d5464f06d81b20ae8212471907619392223269eba1f49efa68d9109193c21241d88b606d8212471844b32f844906dc1b6065444b0ce898a11241b706d86bd08acc0a08a90660edde9240541b706d82ba1ce81b230287b20ed864e7a497921bf9e421aedbca40e464f19390850edc1b60ce9ac60ed864e2b243b70ce81b230381b61ce855e30282ba08487b20ac86ba1bf83824e883b630f8d9a4e4993e48c9b6a46c46bb6d286b91bfc64e44646bb7918de240e435b314911106dc7c60ae873a06c8c0a1ec81b60d686ba7a49ac631446bb6b1907d0d6c73a1f181b606c8c0e3409a320ae818e1578c0a0848b1a1ec835a440910e41591123238b0e2969e922be86ba69d915e3fb82263f9949652691064a186fe3368cd106dc1b23039a320ae818e1578c0a08487b22b383be3108ae27a481b60898fe62d494a92b8c3822bc906241e906e07687d60c396460f44acf303855e302835a44390567a481b63fb82263f98da50d6d7926d2973641e8fda07089560d647c70ce8cbe1ce82ba1ec9ac6021818e085473b0ae81b2084864e68c922247987c641d873a22d47c730391a27a4979240a910a1f191851ceda3265a91e5193de4206c42bb2b8864e06c9a326d29e926b182ba2958b866908ace30f90ca430873a0c3904e1cd9172437473b4449b8a41242bb0bc9a321ce98c20ae90ed1ceda321ce4ae33f88ae2311821206c8d023028c0e4358b7a3f7830e43990da3268d412dec1b219382122de9095350c8de6fa4c4706c9a324324b7b68c9792791897e630905243190ce2be830a4eb8ac92b8cae23f8473b32f90c21ce844e1d54ae319387ce06c9a3232f82123028c0e4358ae2089909642f90c243290da42e8c8e0c38c4625587d62de90d228d887277c9b552deda7631e95d92b8c1b23409a36200838e3299e622fc9ab51f2c7d677c46bf15787cd1acc82a2b886b1193c6be6b687ca7a4864d1afc1b21f2840e790864f6b1823206c8c0a30386be3ad81b268c8aee19390e6436904e4379c8a43283062de464f1af81b268c90e642e90da41390de72290ca784830628a87461f58db236d8e162fa8ec63638e220ad89924c98c8a682864e2e380a91f2c1b230286be0ef8eb608487ca30381b60899c963f890da35081a1369c9565284d43255818a52846bf1af9ada1af87ea3ad81b2302833e35090a2429909e7cb9099368c82a2539715350d2e606c4b7b3239ae51afc6be10290951afc1b279082121f281b606c9a323ad8eca3f8904e068909643990ca062998a25f87465b98afa1af9c8a55848db06383a669b99ad0fec3820fe48b35e88e791f1cb9a54344530e9990211445cf0e08d41123ceaa2a19f650d6cb7a5209c0508ad1ca6d090fd06cc35a17382121ec81b2489822a476848e44797fa48483823cf8da1123d1da7958da242282ae1148eb236a9f463ab903d08ac35a06c821248985ce1ec9ac6490822a12397fa48487c67a4903d1f1c82a44783821ec93aa25a8da63a19eca065448f447908a66393a108ac2120d681b248985ce1ec9f46)) (q (ReplayFast.packedGroup 6 0x1d680b268a9d661368a1e78c802e2b79232258847234483a10a4c11a0278b2a09f9e5a218411b0a49e463f381190a4cd1e09fc76e046420b18f845a121411b2ca80562ca811a15c91dd046cd3209f820a40f9ec60af8c4e0468ad22589df909fcb2a0829ec634c87be00b86d67e3809e2b78402636829209f9e9a4c898ca6928bf649691fa07087d277e92627779d3e1cc848a0af8c4e25488de6f589c23a7893238789d2273870915cc20a7e38b8a5c98dcd046c20a7b19f8e0278a660c58b2a0af8572753811a26589862099a6a4e0900a25b884274f457325c998e2b4420b0278d3215c411b2998e3a0468102013820a23a8de5167ca666e99a0d135daaa015447325881d61828b2d0d1c34668181c90e8c3a22b442930c584023a98b26177926e174409f0278b2a0a499c5027c59e0a4809e19187660ab8b2a4b784723628d8e3678eda1359e0e0688bf674f46472ca82927e4459f2ca829210892e60279ec5135c7b64be42932ca873a340876a0a4859e28c9e462009a1e5cd83b232b8ca607081fe01186461358352361855a7029e3a1aa459f1ce9e46167476b027876a1dccd3a475476b791873b1da809e2b78b2a49480567e3876e28c877677e877277784723638eda6a78ad62569d3e1ce9d4d11cca3234c84711dccb2a49487727b147770279ec62ca92520ab876e7e380561da8c021de87961ef802e1dd86d51e5cb2a74f80564778dd27538a5e38e89962e2811234d477b0e3876e7e38b2a2c791de1dccd326e291f91cec9aa20f8c561ce99211dac09e2ca832e1d997b267e8e5e07081fe09c8b2a0159ec677e876a2209d4d1dac95a62c8ed23b5855a3678c862a187e5191cd3a48c4473476835247e41cb32487da349409f072809e2ca84224b98b2a0158b2a1d992de2fd9d3e7838ed62fa84722f89aaa77744730458b2a112cd1200b409f07287721da8b2a1de85966c28116200875e79c9a365cd92e615483b21918a1207b826e09c8b9611299fe11c8856027477b2ca8bf62628b0625f47731da8b2a015476b791876a0729f8e1db87727778c6a2929a1a1ddc6ee7db47731db9f8e2ca82b22fd9d3e3749d4e2978b4d1dbcd323f3476b1679e461d9cb2a49441cb2ca811607243a706087c20e941cb072802d1acc94e1ac468f1a394151d5c55e78a473f0459cbd1ceca5e772471f09d9b0d1bfc11645d46fb17b8f051bbcc961de46eb04591691b9c1161bb46e304586e11b7c1161b746d704587cd1b4c91e6ba46bf0459b3d028c11602846bb7508aa90a6ce560a6439701083951adc1164b1464f0459c21180c1163e045df0c78f21174d9ca2ac40ab13d80a914cc8f26ac448704586e511ac11673a43d3045933d0d1c7da59642db1218f91051c7c200b4117045853205181b249241170458146065c1b2015411714c81b204583d205192c21778f7647c41171748532065954606c8fbe3f08a66051838e0c59a0e4b092de2bd818211a962a2f48346070922e0b681160dd9152034811a183825e1809d4d11ac1b20518532174819615785de4b08a663ef8fc268392de06091ae181846a1b58b8911ac1b247c91ae1f68a66770846a3ef8fc20c5838e0dd864e1d8927a1ba464f0c583fe50d9535180c95e35a8d6e1568d9e3218a8671645df6a685d3174814606c92c1174c1b214c908217491f20c28af60518b8a30f8c6a1b491de0ac8cf638485de45445d306c85324208af605187b25d98f12477920a17492de0368a6a3ba9115174c1b24208eea445841617445df0348535174c7b229a82b20349d6e173453314c8d3205181b201585732999dc23f48fce6a2453305181b2015814634c85326aa924114cc14634c908a43a87b26638ada3cc44e3258921511ac6d22e2445b32a85dd0f4c1b244542673198b89051c14649d82650ecc44210f96e5051da320f4826605183b206c911647c9082454873e1ec90e21a6879648e41470998c9a051906e41387963c2907e41c8a1e791905630390623029f1a2569079051c26632683d22b687963c2814643290aa43487762568c0a43641477918c9a1ec845a6878c0a1f4814647b9dea4404147358873e0c281463a89106256910d116d0f24539f26687444b3c7804e07884221dc43d30998b8a3168c667ca9ab50ecde4609943af29183ad099c26606543af04a9ce62359a290d6c2e211699165df985d099c26606c8455099c55e06c8af60d683ae49183b24469e5a40e961a06081c230391b23029b0648c89620998b2e35a89be45b43b30d68d7e0eb91f60e08af61ec8c0e46c9d8e36c8dba3678dfe74c83b2488817e47d81b230391b21f58fca3f18bee2e59d621d9876230286d220c923215c9c9a1be81da759860217443af34e83ae0d69e5a06c90363f08d020e38802798855e3038b9646b8c0a6c1922e24d8bee48743af34e835a35f81b247c91160f4835a2bd81b230391ae0e08d7e47c8fc23ef87b27638db236d8d9e38883ae68282a675981225e29a1e14d8762) (ReplayFast.packedGroup 6 0x33b8a9e1eb82ea195865a08a42eb2b3846508ac7e626a965608a41732b38a4625e838e1fe8b260be85aa04587e606c9a1256883862838a120ca81721978a9e1eb96560ba822a212870d0baca4620682e9197c38e2c987e6272454f0e387fa2c981161f981b22c18ace33b9a1256883860bc89ee283832a05c88f62dc9dbe197417330487fa23b801e05c854e73993cd197c06604582ca197930933bcc122b3838e2c987e658a820623b89cb30188f5069cc12069437f2c389c9069cc0e60282fa1f98c062b3897e21887e606c80564b09d3e24d86ee06991de29789763388c3e30c837e2549df90dfcaf206c87b248b924a33e8d1a3ca99460df83821eb87fa4454a1f06c91510b4c2d201342cb04581b20b291d10e9c2b22f899020e9446f7b19eba30287d26b391c90b2cd360458d4e0b291ce2878d3a475800633b81163e38c0a68c86d646491ca46f8d427c642cb04587723538d360018cee0459a3246f86d60c387e63e3846e602919247082ca4714d4f0459ec5350c95260291c534dc1164304cef04590fd08dcdc656f823654f473741390c21cd90c933ade1a42046a324d86a1120c08a1204cdb1b58cd111ecbaa11e9809334c1464b04c872af8a9e022809a2494c1f0d58c1d320dd5e2b44b4f0c18e11208cb4e79c43271ba85520c9455f1579c11068c82206847671578765280ca0206843af0eb81a1319dc0206841af06b81a10d5c55e0d54c531579c29153c54e0684c471579c8d2fec55e42c4a872a181a12fdda2a068473f1cf81a12fcd36a06849d727581a12f9d52606846bb1ae81a1274c9d20684bb337781a1008c55e0084b9b15791892e5c55e4234b8315796052dec55e6e649fb15789f92ddd91a068497f25f81a12dac55e6ab4b5379381a12d3c55e6624b4b1579b291bfc55e1bf49bb26e81a12cbdd42068464f19381a12c7c55e66c40cf15780cd2c0c55e6cc4ae315793792b6c55e65745a716981a1117c45e06845ab16a81a1166c59a068447b15784792b4c55e2fe41bb15781b90d7c55e0d74acf2fc81a11b5c55e1b5419b06681a1067c19e068455315481a10e2c38a0134acb24d8ced1dec77a16085664ef498f55085765fb477b4f0857650e477737e877638d94b615a962626397fd1ddc7761de94b100ac02a719470f00a870d153c02a1534ab300a93552aac02a50f4aa700a98492a1c02a4d649f700a9a89278c02a6a145c300a85c10e5c02a0e549d700a9b3511bc02a11b49b700a89b521ac02a21a46bb00a86b9274c02a60e49cf00a9d85270c02a78e49b300a9b1126ac02a631498700a8b9525fc02a7db497300a9c3124dc02a402493300a917907ac02a07a42ab00a82a91ffc02a1ff490f00a9da123dc02a63d48eb00a8edd12dc02a12d432700a8325235c02a35348b700a9279220c02a373486300a9925215c02a64a450b00a8b81013c02a01344df14284de53f485315994091d2ca1227b8cea015473349f87321d2906d212c02a2859dae0f7990d09fc84a2da827d212d5e657a866a57748432e89dcd20fc4fa144940520cc8325588686552483319a869e554482300a9dc27db462318899562f9481b01e9d891f9c43610e852a31c8f7d194c7d21e64647191945d10cc43e10d865210c47cf1ee802d011c02a10f9b9500ac046302802a7e08fc9177c30e38c402b00a9b0a2089ba60709e8e7bf87066b18faa3d98fd23de8f6e3ee8b120e0889e33e803b0ea8db100ac8323f08f5e1f3802a00e929e04d87e620687066b18fa23ea8aa617748336c29f8d1f9cf661f3c7ce6b69e8d1f3c7ce4c584063f080063dc47cf6398c1201147cb621966e1a498951f1cc662ec86e51edcb8a09997691e5c79608e824a55647975718256526479342e90ea1f890951dec56652b898e54747771608576588898e5f9427309c882270c476b53194ce15e94bd1d9db2a1e489e10b7ca4e0b7473b5b4851a4fc469b5c8973a7a542df0b79d1d0ebcbf60eb9909038c30a03843ab2fa8d9e0ea88f6696468f0e0945a6fb466f0e09d51191c67a1a386921999601179d82e335984512fd7a612f45df0369479174c0da13c458b3208cf115cccfa34944f71b9829e1b844f32ba82b22f88e122758e9d136c30636d8d8e2f3448b323936d121c4f25a844730ac95e10ecc69a34499ed06bc04200986522fd81ad0e8c15214e437707485e50d6c7d653e42cb1f58e310a4c4aa249427f5a1866e5a242130ac8db236d8d9e36397d1046c1160b2400709f8b2a0469a32303838e200977268d8ca6001829208c8c0a634865e1d786d65b9858a027c52a31c9d65001c27e302811a0dd931a0ec88022e59a32303838e5dc8b2a0a48232586809e0c581160848c6e79c875e1aa97821d6998a25b81860d69c6202c9d6655f800613d95090ddc09e0c58b2a0a4823209f88025869a323039a3627a8ca630298d20e88b4a19796e61d680b20dd43a334e8b2a046827e30288020459e726629a32303838e5dc829208c961a))) (q (q (ReplayFast.packedGroup 6 0x2f942372839b020b782d1039c23603942eb450896a45142db15e97990a6c57a506429715e9795077c1de1da85825a341df1da96d61619681069c00642a400f659999218b86320038b5a1514197613891e54f417323587a9053c14e371801105ad0e60019245053cdc605a413f18f86dd047d0360018fe103bda3241b40c768c9101012d93e3b48dba3a58ad626f9d2d000c00201281160ca404b1f98ace01289860534067224813d012c762000c11e01981720009cd60128ace04587e627389861af80c668c80ed047c06605c8002735804a04587e62f2897e260814e03181161f980022f2897e06c817201280561bb8ace13289e2047414f06c928103edca6637409f40c902620a9029000c09e00080665a680660be8172012800202780fa0d985265d797325d28c7206940fb01282fa16a811606c82f210884165b9814e03e82960f78dd60a0414f1f981b2274805503ec2fa5b98b2606c80562b387e61a88bc625f8c560e1409f1f981b203e809e274872605384160cb87f21cb414f03e80020be806616a8c721bc967e5a0967a52f8bbe16d83a1027c06606c809d03ec06606c8c7203e852a75940fb0198c7200081720be82ca03e8a6614a87325cf9752069972903ec7e6005c9d233c400300080fa2e4806616a82ca19c88321408062005823206f401700087e606c8b8a0058bba25f94420154017012806603e801614d807a16a80020b2867220c8b9214099763768e4a2f68bde22483420d996fd005c06603e80020b286721408b8a06c9d65000c0022f2811607787e625f8016315804a045811f6c682f1005c1161f9897e30b8002012980a00586be2b3817201981b231e89a226784ba05380561c48c0a232811e04b8299053c0c613040030658116077804a602801603e8b920be85aa000814e6c682e9053c06614a81b20659d65000cb923bb8ef26698dca109997662e82da541951e0008bbe05342eb32f81161f98bda2ee897e31582f10b6c42665d9539065c11601286be03e81720198c72133934641780c60ba40fb0128172019811606580fa13382da1af934603182ea31894660bdc4fa51542eb1f9807a42b8b726ce9ca606842db0b282ea72b868661840fb0b280fa0ba82da1a198910b6c0fa0128ace60285aa1f981b227382da0159a462748d450bac66a1a7987503ec04a60285aa0b2801603e866a0b640fb60d988a55780fa62342db61c954e61b80fa60941df1f989d213f40c71f980c602d8536077863a5ee8c2a25f41df00c801a2678c7a29982f5065c2ca065982619a9835065c2ca06597be19a97c1065c1960128ace60282fa0b284d20b6825603e82ea16d861a3828e02656996607742eb5fd86860ba40fb095806203e42db13482fa16a952216d82d9065d8560be97d613481960b6c172019852a44b419716d9815012c04a0b69e4606541a716d912d065c1961f982da274980a01982ca06c8f0a164982a4b091de0af9652583866a58f41970b687e60658c5606943f777891f10b6c04a0be81b25b9805509fc24a08f93c108dc24608d40e756f825a039404b01982ca06c804a105827d012c1961af817201987e606c82da0c783f614389d20128a6668c97f24d19259143c31e1af811606c8c7631e8c2a6358a4e14397ba1cb87f6015450f06c84bb2c880550b6c0660fd850e602817201985aa0b681262d78c7214642db0b286820a09b0212e82da287851a6339d550b6c2da20f9265143c06618483f70b281b2106827d065c7e62b383f627381950fdc3f629987e62749a1a0e143f71f989d20e1850e791980a68682ca06c87b22978a4a4b09d3e4779d4e0af8df24948a8a0fd450f01982ca06c8416143451b44b8a1e42a90f244f914645087d6177450f1a28ece57e41df077997509ccc6209c850e5d444ff30a8c750fdc2ca1ec8c4e2b98e8905cd80a05c432b2b387e67738c3266781a729281a105ccc0e06c811605c80562b387e62748cf22e28a4a773417305c81a616c82fa01985aa06c832a0fd8016146854e105841a0d9823207184fe53c97465de842e144863513fc4fe1868e0a380995a6598426603842e55e454f01981a633982c9146c2ca5d6982219a98310fdc06606996120b2438725f8d0630e432b0ca8ace1f98c0625f87e606c88626c880550cacace1f9944230542eb60489a660642731468c6108ad6da535823a566417316a822a05c81fa359417308a81722c981b21fe838e4f38bd208181b22c187e62b388ee23d8b720ba422b05c81a6019811606c82f25ec81b20b281165848c0e210874905cc97a05c8b260be87e61fe838e08a962a0c58bd2293820e0ba8b72341888e35e87ad08ac38e1fe82fa04587e606c9a12568838627b8ace08a9c4a59587ae30b846508ac1b21fe838e684832a0e195a20be85aa04587e62a68a9e1eb965608a85fe0fd93ce05e84c609c828108ac1b21fe838e68481a601982ca0f7971e5a5869e5bd4173153838e1fe82fa04587e605c962a0c589b6) (ReplayFast.packedGroup 6 0x255882a02f824e09088b263e40e76a68811031daee74140bf399823a171408f2e28c5a7ca81a1014cb6e2b440130048706023903a34b8051023c05234b8afe1c1808e2d09119023c706439980a1f080520c6833a39890e60e08af628a82b23cd84ae4249dea17391d630f91f61f881c218f91b21b898fe1208479014c0c61c1924e6028012031903e0c680c61c190ea1f0805243a833a3339ac67df80864e8911d014c0c643a87c20c6833a1c19ac67df872202140130049bf900ccd2e4834013602838603b838e00487fa13283fd004c23202380ee06c87067dd83866a384960e380122fb84ba08c80e604d80320149ac6219405306c94de2bf89262e08abe0bb87aa64e8dfa1dd859672240132fb870603b9f760e19a8e67e80be12e82322bf8b1a31481aa0e584fe1c180ee0319f760e19a8e06c849667e80be2bf8b1a2fb823212e81aa0e5838e311890e1b48c5212a817e1338b8216888f264b801209284de09181965fa985601497ad137cd12570424b090825a15995b1004c012137856609293d9137d3de513943a51594262e388a237b44bb06c82321c180ee7dd9a8e60284de12e838612599fa02f838e009801e2bf8b1a2fb835e039808a24588f613fcbca14b44f3460940d039c0e61de44bb0078c5201f835e53740bf08c875605080be12e44df0e180ee1fe9462132c9ee63b449708c877e3148495130dcb642e44bb56d944609198310e1c38660240d708c80d50e1c2320e18b0206c84ba03394dd12ec1b208c80ee0e18b0210c83de0f583e26b19f762bf8e3e6a39b162af937e1e9876674a8b1e0839a7221a438703b83d60f881b2033838632187a50e1c0ee0f580ce0e1802606c8bee2bf8b1a537891623d40bf1b280be1d390850e1c38608c801e00682220098b722d884650e1dac608c8afe0e1802624343872388afe2c09a8e6c5431b6d983190a6c29a513431b031870637a40ef08c97cd031c0c663b89ea2bf8319031d8ee2968afe2cd8b420e180c641390d2425830630290da3039a3242e90ca7848c8e6ed40c70e19ac61c198ee29680862bf8b366028b4227a87c203190724158c0a41e80ee3039a1e323830e41887d26ed9b5d031cc4267793a23ac80c63549af50e1dac61c198ee29680862bf980a2d08c0a4399232421911a2bd87c20ac85ce0768c0e46c431b68d82dd035c0d64b442931fb86e9023cafe2d282920c6816202381a90c6cafe0d798ee2948a4223942c30829ac630281b20b09ada29587062e184062a882f20c68a0e282887e737832a11389460ff87d212e83863f8809e1ef965d12ed66259c83ca12e882a1ef90dd12ec7be43543cb1ef90d10e1c44e0e18c4e0f290d241c92121ef8cfa561824613c43cb25a90d6489907633e85d10e1d21a25a92050cac2f2430901647391c64709be23fc896a59c431b08282c26b68b862a68a962958b1a10f8b9625283de2748a150b0c20a6b18c0a06c9e560bc8c7a695838608f844e5998d2e1ef90e508fcd2e475421b1e5952e56d823e60c420b5f38c0a082821a6b193a5086c20a0b0821a4888e4648642c34398e46437421b12e84ca082821a3048c0a2259ac66a691aa444924240c9206204919a07381860c6421b2968c0a10f9a7a5fe89960d8836648f8d4a21182c22788c2a769420b12e8a5a304898a082832a69e9bb264797fa2659c0e0408b6245584c240e911a48890e646c9afe0868186073948a13794a50cac20a12e8c12302832a488910a43592264688b860e08cfa1f89a9a2a683ca479432b0828c0a10f832a44790ea40f924e48483820619b6e47684fb30089f50cac20a12e8c1233e832a4048fee3f8903a1f883822e19a9a2a6901e0f2daba324830e2d5432b082898a12e8c12302832a42590fa4469c6e44192f625a9a9a20491021f683c90cac20a26284ba3048c0a0ca91b242e919e061896a20a9a9a20492560f2d8ae6c795750cac98a08284ba3048c0a07387e20ca90e6434896a20a9a9a20495d662b9aca217432b1f881ce10f838206194d236c8d9e39f99f60af8c020ca920e27d91c10cac96a20a89050c6c96a5759c8655d420b2898cbe26284ca12e8a5a3048c0a16b8c4234b91b644790ea489903e0739ef60e091da72782a60c6832a3a7993e76383ca47e87d2082432b3108a2632f8992734882626583410c6d11e40f91b607392260c783620c6881247e9a7a08687d60ca95d5132ce5a12ecc1230284126b687ea02184ba493903a446922243991b242185ae1f881860ac868d12ec4ba1049ada1fa8c1230284ca13e84fe0b79972140ca9a75c44ff10484ca05b854234f9cca69e86ce13b82e913ec4fa05b85427328bf631e9a5616f44fb1349c0e08ac22a13e9486095958d13ec24a78944d31bd96da56682424fe44cb34b903d12ec4122e583a327999710e1d0ea4909b46476434309f920d0cac05a25a827f34b9211053c0e6004814e09f42fb1048b390b7ce3e3e699cd0a8c65a0a8427f09f93dd0b4de3e)) (q (ReplayFast.packedGroup 6 0x5b801e184822a2c786fe1f082c9120c00216a435f1378482155835d120cca632b841a12086122708d81137c0022084483000843610f8699051c0020514357149923100fc0022b8835679b8ba22b4801200b84321ee823e120861a0d7803e13d8cd653d403f137803d186c00200484321ff8cd1184c00210681dd0d5c3562e88ad2111c01200081463da435718480022b88ba20d5844622d8ad2408801200b84f63359c81111c00208f8ba22b480121f3435700083562ff8ae22f2801214a8c7211146132e884aa2b4800210f8012301861222d87ce08f46131ff805517fc41a177446f000846d112c00211245e70009709177c00244a43ab00083a9174db8a478456f00b80031b5800109cc27215b45cf2f08a6d172c0064b040230048021125c012125458b31e8a5616241b32908afa06c8c667149c4d16fcc7e14245af1f5911d15dc49256a857656e45ab16a85ae16085765ad45af7b896d516ad4c2531458f1b09d7515fc80a15f458701f8b1d15fcc7a3f6901a4b8903115bd4664179411157ccb63fd449b255855d123c1862bc8f1a4ec882a12343c71269a59047c11e40584ca3d688161ed90390b2c2ca047d01e3f887be15b903634e903a0f182ae0478fd90f1d0360278fee1328fe223383c515bd01e0278fee15a809e0b7456b1329e4240e8c8e0c38afa40c856e15a9025047d276132409f132809e40c811e3f89e4240e97923f699de3ac8d5268c9af6407409f027903e0478afa6df402b00a8de515bcc423f889023f683822948a263238ae60c38b1615b8ff61d09a3a303901115bc12e59a456b790903a3108afe40a9ae6302902d157caf20619b266b482a639e9a2d050dbde050454f1ee823d0a4c2921b7823d074d2160749109151d1fe25592010f9c3e6487454348d903e2559225050cfe206290d502bc07e050813229480ad149c0122559221146cd2e455450f1f090a913dc7c243942eb0ba8ff5137ca662a941a70699151132c09e40f4493524949e159948d0b4c8fa47a42931918679059c49215f8582161932d04fcc5a25f40e32998ca21f1831e38699ca18f813e2a0852201f8bfa02d86b9027cd1e4b79ac675f97fa75f9032004902602781660388e9d059ca22004902a2bb80e76638991038dd7e2e1801240a90323f890261ac902e30081b264f80e20e08fee79580e676e82c21fc9c45039cf5a27d40e375f8b86004902a40c8fe240986b240b8c022888aa22a78f3603981667958c123ba8fda404901e0ac80e237c8ff61f082d1059cfe23478fee08281661ad8292407421f2bb9f79045c012015400b132800a0458b6a000400b132897a6bf980a132897a6bf8bb610d8982277800a08780127709ab6015400b25e800a24484dd13cc4126fd8415137c4de4ab85664a944df15d856a4e244cb27c89de23044bb12e858e0029bce045930e159930112ec6d64bb930e15e9301124c49215f44af01e804d125dea62b444934a9857a4a544831209bba16185825d4448354b955615e94e911bc3aa13d829e19d823d111c146172444313c857a214940d0ffc2e27d543b71479f950eac6e619f823d0e5d6c65c1856e5a543871579bbd0ddc3860dd858215d898e33597dd0e1c5e64d2856a6ea98050ddc37654b856654543770dd8cd615995410ddccd6548432b3bf987e33298810b2c2ca00b423f03991d2430800643f823e11b8375039c23e0e1837608c82ca0e591ca3029ada0b08b860ca84060399c450cac37600491c608c823e5fe91c225a9ac647390c206184463fc832a6c794b90e5c0124718376430818608f8386464823224a895607583962d19ac64739f3643f84060bc8ff25629c2e52e43970e191920dd81d600491c6430818647099863a38e9a39f8d767a788266f891ce1fa89fe0a99ed26c9906610190fd08fd0c20e590fe0dd823e472877247480124719ad26c990b639e82a60349e9e20989fe47388ca6f843974758d2e476973608f83760e191d634b91da08c82ca730875e5f69a3508fcc0a08f91d90e1c3960e191d10e5cc12472839600491c6237837625590c20b28b362a78afa4739f3643f9e563fc81362ec4397472801247190c2470839629683aa7b090fd0eac8720dd90b66c993d20348ab50e5d1c247290c20dd8012471818641980da1719ac647343873039ec50ddc37643f90164308006474801278594e27d19e9261991c647391ca31e9a560bc8ff2470894e59d437743083764749ec60e183760b2802e4748d023e38c0a68591921f091ca1f481da3509c6a534438712483770dd91da08f837647683b64199ac64738a2a4308ff225d83060e082f200491c62c58cfa0ea803a3628d225fe982a2f38eba4709be222696710ddcc0a47283b641990c26b191ce3039a3246491be6da87d66de9d82207403b0e0803a6fb431b05b835d0bbc2327b6424b0049ed9091c7e62b242432578375038ca3a038423b72a9e6d068c44230c8509065c95639041371f088d903bc1162aa40bf) (ReplayFast.packedGroup 6 0xb580d20c082a60db907d057c09e3028012790803205791e62cf8cb206d42d70619ad220a8e7a74542bf00c80124359ac64378c0a4369e424399c8a738427f14d83660ea41f70049221065c8021b880bb13789d5023c32639a403300c902602e808e7a49071023c0ba00c9026023910610281966b68341065c0ba00c90260239b4a441408f06591fe02385b243483be07d9206085827e035c2b22c58af66fb8f2e0358039085c2b228a8b162bd9d8e1f58db23cb803a2fa8d0e266419700480b9035cdb23438c2500cc196484803202e80d644182166079071085c0ba0859e3e478421708591c207d9b8a481421707d920602e808e035910606592124349e5641c8a2a29585b2770821647893764508b8a2f98c3e0e942170358eea44141f76b180b9065c0d644180ba065979241c4197434819648180ba00491fe0619e4248380d644199de0858eb20f28d52470934e6bd91e1065c0ba0048c0a035910625e8afa1b940d702e90d2035920606581f624b920e34b92120048c0a47f849a48041f702381ce43483be16c81f676394d209fd1e268c9d1107dd1c20f290d20e080ba36c8d9e4ea801247f4197035920602e83be08c9161035d0d22ba89760e0808e02e8f9e035920e79092127a28db23678cfa00491fe06599f648082be13e91c1035cd2e48480ba434801230291fe7cd9201023d19e0238c0e484408f07d910609f8d2e483849602e8a5600491fe304920223795fe409854641c90d23e787fa0e38eea478808e4819f4e7ad82e60b58a1226c408f0c284960618af60ac813602380e60358cf63448c1909fc1f64419ec202e41f709f902602e81f64839e424848cfa29590d20e08b162bd84967a498ee41c8c126b191fe4809206237897600e8ec21f78d9a4789e522cb427f02e90d200491fe7cd8c1248041f7303827d02ec0ba434850e478856a441920a07d919e7638db6363855e41c8a320d491c27538146105455f49d9d4d143da3275344174828d3a4838f9e2a141f74828c0e77641a70648535039c0e6069905a496927675941a70399d6603981a63029259069c0e60699cc615b850e60241a7039915206990f242a8ade0e0914a1578ff60ce84160c198b23b48eda64f8d8e22781c2188914207d8ef645141f707d8a322b79ad62f3834e209914e0a99291188c0e606990f242a915262c8ed264f9b6a2b78382157833a105889232f971a18896d9157c3062588dae403451b2bd9f310bac2b212340e742a8726004851a0ba914215786be00491462bc8d2e4559ac64538a2220a8e8238a80e5146c6be5fe85191c9c0121af91461cc90aa1d0914e1af8cfa3478b12102840e1c990f2416838228a803a3cd87d2281913a1d2c63e1a747432be87251cccd2e6b691551c9c6be2e185191afd0aa1af914200491464569e424558c0a45287261578ff66a9914e25e8afa12686e643c472742a915a1af91420049146302914a7a4905a6b19f4a45346bf00490aa45691462bc9e42455833e3029a76452914e4cd88de28986be69d914e25d8c0a4528b0e7a4986641690f22f883824e88e2a3428a8d1afd146237855e3fd9f3625590f26f484060ac905910fc43e0048cd910fcbee10f856333f9ab5110c5621af88ae1108001125c4961c987e61cbc9d27d44727138870f08f856e1abc7be4b044971258725174c70e1a586ae59344e31748f150f9c3e625b84e1174ca5e2998a4a2868c9a790823e68c9e463e38c0a15b8cea1cb920617490711cbcd021cb922a46a8a76444472f1ef904e3139b8a771895a47a40ff10c86ee05c80fe10584811c9c23e1ee856d10acb8a33c8c9e22d400300084290a4c0020a444430008441059c00205940e300080e1077c0020774377000837505cc00205c472300087751c4c0022ec41af00081ad1c3c0021f2443300084310cac0020ca4707000877d1bfc002463423b00082391bdc0026d1456300085611bbc00279c46e700098691b8c00275a46df00092f11b5c00264c46d300092711b2c00253d46bf0009c811aec00271146b70008df91a8c00279b469f00099e51a6c002215468f00095711a2c002629468700097011a0c002573467f000966519ec0024e1467700087a519cc0021e8466b0009841197c00255a465b00093c9194c0025334647000946d18ec0025b5463700093f518cc0025bc462f0009531184c00251245ff00087a916ac0021e64577567959115ad20a00190d1155c00648b4527000838e1fe87a512ec0025c1439700083950dbca5a0db44930008651027c4ca0278fee302902e3f8801240a8c0e68c90123f9901e15a87d619b8b3636e880e409435f4f599a9057d21640a922244291fe4b3907500bc00265c802d050c0026b1802d007c4de007815e1f0835e30381410d7cc0e0008c0a0898fe612495ae15d4143000801230280ce0508fe652742cb0048d81057c24a007c4de3408b22106801e7b68c4612e89223088bee05789862de878a17f401f137841a120835e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea8ba22b3825f1a886ca1bf8b9633290f600a41670048ad20b141176b180125389e920348c0a10c8ad21cb802a02180ff37d8d2e43a908a0c19ac1026c09a09a827665c8502673409b6b180126ec824a3048c020268e5a58b81ae1c79c9a09f850a0a49e3e1909c51026dac60049bb27aa400b0028aa22ae8aae2b1891e2e9809a1a8861a27e409b1118b6a026803e045409b78b842900fc09a00f8ada002891e05986a1026c91e10c403f2fb800a059891e00f809a1a8403f0028ac66ad89861e194420598012247803e03f837600a41672b18aae2ae8aa230389f9002c25e0598b6a00280a23944167097891e059425f247825e2e982d6004830a10d85620c9996e015843678b8b8a77088810c9c12a21d80550c2cba60c2996e10d80122ac83250c2cb6a2e980120cd8c6a0c243370048b8a10d832715880550c2c05600784550b5cada24782d605943030e08489059c6d20598e510b5c91e2b6825f10f86a1002c97a002996d049c12600c41f713b80e5051c44204dc8ca00c40bf04b8031012da9200c402b00a903a01280be7a49a2102fc04a421814602f813648c802a40e90e66b1923e00492221ac803264298664759a5644687be4e841474918d3209740bf03981f6421813648c802a40e80be46c90e6051840a44683826da8db2225816b2fa8d9e0ac8ffa29c8be1051c13648c90e61fa923e0cf80322539a51012c02a40e91f6012814605a911a1029bfa48882d601291f6051802a40e816a619911905ad1f6051908604d923202f91b243981da1f5816a4888216031923e69d803105ad1f60048147421813648c80be46c90e6491816a28c911a7c68952051404b47d813648c802a40e80be46c90e60c0840e100804a491430347d813648c80be46c90e60c0924605a804b44681da763804a051d22205198090c0d1f600a903a45992220cf82d704d923202f91b200c815e7d0924d098c98a19887be3138c7a1a2425f68c924d04dc1b604d911906dc02a40e94e205a413706d92466b180be46c81b64918c0a49387e233e80124888b1600a903a439923e00e9e92421402b04d802a49181b73029db504dc0be46c802a05a911a0738232106924648c82262589599016da8e00c402b04d823202f91b24398012488818600a911a10483820738a5a06d895601692326478c0a039924e1829e8a36e8d7209780d238e41b700a90e644680be46c81ce0e08012488818606d8c0a4939e8a1f88db236e9cf63678d72181860a4ea826203987be03481a647541b77cd923100ac19602f91b206d9232075830200a91f6004922249387da3249c063a58f4a15c41b704d840642181b600a82d604d430300a8136004922208c895601692320b5cc0a2948b3663c8a960f883de69a85ce1a7402b04d84064218fc60cb81b62948b362a58a9a0b5835669a89e2265884e2ed8bae11b80290b5c1b62cd8a9629480124888fc60b5887e69a9cfa27842d7439818602f91b248c81d62379c06156851906dd0e6004922208c803201682ea22541b30e387f218f867104dd0e61fa923e6fe833e4888032061853102fdbae06d90e600492222bc82d64468c1248c95fe40e83022cd803202f923e29081861fe883a4218a3a0368e2e20989ae0a9941e237835604d8b7606c4303439801248882d64468c1248c88de57f903a0d587fa20e90862a78afa1c4923e0ac81350b5d0e600492220b5903a7cd8c1248c42d743983820049222303924e7a49ac64218c1248f92320ac8a2a7af80322cd8cfa0358f361c587d2475874a47d41b7439830244683820b5922206d8c0e4938af22c48c1248c88de13d8cfa794867a6e743030b581b66eb95fe7b690e6488818e13d862d0b5c0126eb42bf31c80e506dd80a4398c1248c854a303924e48881b60af911a0b58952253924600c8cfa1c591f61fb86ba2cd42d743982be44683822378af2303924e2c482d62cb91f632487de4e78cfa3d042d743991d61ef86690afd5fe05a41b743992223049232301854a3f1903a0618956331911a1498d0625f415f6b18c0a00482be790819600c815e0c2809e104830206d8a5a02780124a89e420b5923e486824242d9b2662a91ed0b5c09e0049e420b5922209083350c0cc0a0049e420c0430b30280120af9e4206580327a485960c2910a0c9910d0c2de920049e420c28326488907631089020cdda32479430b30280127909232485907a51f874668c91e9057cc0a00482be790819600c815e7a4997216589ea6738a9e34a87d20c2833648580d641e43370e0997227a99ce2a78d2a1f48c0e2869e920049e420c9922241d91a20c18e6e0ec8cc229f43277a49e427cb9ebe0ac90850c2d11a442910e0cd9ce1057cc0a00482be790819600c815e0c0d11a4429c6e4439aa6444415f0278c0a00482be790803205781b748c921648a818625a882a3af9cd1057c09e0af80124a89e4200c815e48f82d6488415f00c88720af809e0e080124a8819609092ce05790b64f49b26) (ReplayFast.packedGroup 6 0x363879e6af834900fc0ea001c03e4458196001403f01580063039e3268c856e47c824e00f9246302922e094845500fc0560019a3247c8c0e78c809e4618db239f81ce093830e15b8d160ef8d024918256089922e090803215d841e04b803e1aa83e6237998255b88fd095cc0a00142530768c8e0c387d61ef87c219b823e0eb9bb600c424f0019a3247c824e302922d093c0560018c0e78c9d667848db63889a0a491403f68c91f2302922e0908032232803e602413f298803103ac0ea015c0061f98bfe27d84e1001c05604f80063ef856e30089f6095413f093926204f809e001922e15b8d1201582520fd8ca23c2803224e8e8e2fa9a5e6c68a4a49491de2f892c1094c56e09586f204f809e0939262094860618282724964253001924a13591de1bc80063ef824e498805611292c2094925a73b825e49497a612f8279094d2c215b87c213591de04f824e0158be606482525e99e0a49484227a8847109ec8b65ed413f001924a1c384d6477824e498805615b92c21f0813e3288eea602911674f87e20359b1a494413f15b87c21c3824e04f82732f981924b2413f0939262001924a0fd856e1f08d121c384d64778fbe015925a0979252167911620497a612f813e0d6425f2f88e263c042571ab823d001c05600180321db8ab1001c76e015856e00189662569d3e77e8c02602854e2fb8255001c006135870d001c00617292b9001c00649491de6b88ed264f805609392624b09d8e6a683f5001ca2e093926201592c200198b24ae8ed67c68bea0fd9a5e2e28a4a30f8be2477424f0158b8a093876e015825e125426f125825b2998429093cfbe3368056125980a74f824e00c8ace7828255093c8f222480560968592216824e3ef849615b8d1262d825f30188b5096daaa125424f3368056125980a2b38c0630482563f59d3d06bc6a209381ae2fb84e506bc4961a881ae301825506bcc4606b424f1a8824e096411700a8a26045425b00a817e30380567a495fe0049ac62448086289825a0458031096ddaa0cf425722d893616f424f1258c06093843a27d425314d80e609c83b631882f6508424f14a82bd092c00a4d941432ba99066f640cf61388aa615400303380020508911033c0ce1a88baa2b4800203386a2246856e0939ac665b40cf09280ce0a0424f2cd856d092c09e092824e19a825218b424f096824e197424b18486460958659086c28608a809d082c27a4ee809d07dc31604741eb12e868622885e5000c8ca000803102acae631083061d18e160ad8c8e2899e121f58db236d8bea3b18d8e38889923378c8a1c2882e02a41bb0ac8b4d047c3220e241070418031027c09e1329a3204741b72948031059cb3600c414f15484b503acd3a00a40a301f80ea3558b62028847d045cd2e43a908a489911e0ac882a752409b00a808634b809743a908a02b9225024cd2e00a402330480220458a9a024809666e853617540930458aa22a7802230481a20248c0269e80320049ac621680022ea8166141850a6b18c0a026869a79594e21fc864a163809e08f87be05387360f89ada15f41170088c12068809269e80126b1885a3028e3e27981162d981b605981ea20481ba1959cb107ac1b66738092008801253883e202784a205341bb2e1802a38f89e667381a23048c0a34181ba0b7809a2b0839225281ea1be8fb20dd845d06ecd06302801253883e20f6809e06e814d06dc0220049a7a6b1885a38f89e630481a20458a5a27799ce02480322c6809607d84aa1e2878e4d4828206d41f730280121a886fa2528abe2b081bb02699fa538835d068c43a10d8095045cc02068409330080120089a7a6b1885a024811638f89e61b881a325f850a2e58baa05141172a88a9e0248c0230486de1ae897e24c84aa0b2825d024c02269e8c122d9809204586ba1a784aa082816619582820ee8095045caa22a789823028b1a045999606883f22cc8a163258caa1738671068c9ee0f79971045caa22a68331024d9ce38f89e627b80920459c3a25241172df8b6600489420f588e902bc96a0ba409338f8a5a2798b8667389822df8b66004802269e9ac62168c023048b1a0b7808621880ae2b0839225281ea09b81161a885aa64e809219587220ee8a0207d41172d98166025853679a40af4d4867612a8281026c5fe19d865620440974c1852e039402302580ae0268436169929a092802225c82760e88a9102bc0760048ace092827665c81ba2798a91025c012045827e2b39ac60259bb200c80ae06881b71a88c0210c9ac60278c0a00482c208289f606d808674d985a1a941a339683660ea829230081a102bc27e2b380126b19bb202581163028b1a10d807e0b18c12300897e26080ae2969e563968e3e0d8836608680b2665813a0da81923258caa1738cba08f802a20484921748329086caa22a6807e10d917e252888a0a8804d02bc07e6b1809e02b9a660648706086823e16287be50a873509fc27e0048ad109fcba22ea825d045c116)) (q (ReplayFast.packedGroup 6 0xafcc7a19f42af03d810a0c581fa04742a32f582336b6802904bc23204b41ab08c81a904cc23204c429b08c9cb9088c232088406b08c80690a3c232104422708c8225027c28e02742870a1809d0a2c28a0274103040809d032c0ca0274127049809d043c10e0274203080809d07ec1fa027427f102809d09ac26a02741ef07b809d07cc1f202741ff07f809d078c1e2027419b066809d067c19e027427709d809d03dc0f6027410b042809d079c1e6027414f1e0814d098c2a2179425309f84b9028c522028408f1b8808d08dc96a123413b36082c504bc89204e412b224885d00cc8d200c41132308031040c11200c40cb04a803102ec10200c401f156993e0f099860c391e5006c03e0088236032801a00780ba41e840e35f812d02ec01a00780ba68c923502ec0ba006910e00787e234b802a0049ba24858c6a035922908dc01a08d825200891ca41e994e7be802a1f89e4248d42537a480c908dc0ba0068213008910d032c02202780ba00685b24438fe60898382032922a08d91ca094907a104889e0c18a2a0849599094c0ba006910e0e0801e35f92367a28d2e36c802a36780120389e8248542370e09ef61ef9a3e2718879032c09e00685b23eb8b1a007897a2be8a42094907a0c7826247287be0a6923632c87f61b5925e733872a0328f0e08d429b02e801a44383827a28db20048d9e4ea9215098cd7e72881d5094ca422be80ba0ce82f902ec01a00780ba0718eea4d381d700a8d2e48d412f0b2923502ec03e008803e006801e02e938e094923502ec01a47280ba41e803e02787be47282ae00492166b18186114922902ec03e39d801d00ec73e039401b00f80ba04b802a00e8d2e0069e926b1859642299de0b78e9e00c993e6199b6a447401b04b802a34b80ba00e88f224a809e15081d600c801a6b1823e0989241075c12e00a803a02e9f3637d818634b82de6a98a7a6589241006c0ba04b803a294802a23c892a007809e061895634b801a67e81cb7cd911d006cfce00785b20899cc270b865e1f087f21ba875a154801a02c8885057d11e422875267b412f78f801d02ec01200e92260079e3e024403b68c801f16c803a007892a2c3803e0049e9202781d602e815e7909a7600a92a2795822607291e6442921a0c39186323838212289762898db603989da04b9bf1072c8de06189564b686827cd8d1234291127108a260e79bd102ec03a007803e7a4809e0048af602e91e60a682bd02ec03a00f80ba10183160079e9202780120b5922633e81ca0d18f4a0398e9624e991200c42d700f801200e8a5a02e84062bd85b2007892a7a49df670b8316027818605087ea49082d60a6c29a3a342d725581d62c69bc2743803221b8b464ad802a2858c4230d95810a6c95606188de39f8909050ccfa0af99a207240bb16c803a007892a00f9e92027801208980ba16c803a007892a00f9e920898812027801205087d60a68f76489429b07594e5050c03a007803e7a4809e0e081d600491e647e8af22378cfa0df9e8502ec5b220481d6440910a0a694e5007c03e02e803200e8012008921647a82d6790833e69d9e9200a840648a809e4438a267bd8c420618382122823e05080e60a9801e19342d700891ea00e92363dd910e10182cb6b6809102ec0ba00f82ca00892350b2c03e097c8920574123048809d02ec03e00e80ba085de9202740bb0048022485818608c803a22485b202e840677d9c2e1fa922a14f9b4d02ec02247a8cfa1c5910d00ec03e02e80220b2821648d91ea1f682da00c803a6b1922900ec03e33e8b12008801248580ae00e809e44382537d18091085c2ca00f80ba0048216479922632487da33e8d263d28f4e3a58dbe6da910a34b825200a42170b2803e02e80220048af223782d647e82de00c8a526b19242085911e619809e1508186075825e146882615688c221b9d0d0b7dac67d292410b5c03e33e82d60b680320e69ac647b42db00f8d2e5fe80290b5c03e33e82ca00485b218981ca00c8f463d28a523888e966b18f020af80e6590809d0b2c03e02e8022004906e422907641e8cfa1898032008907a004907633e871607290563d298663a5809e0afc95671c40bb00f82ca3d8815e0cf82be02e84110afc03e0b2815e0cf906e790802a16c840a0af90560c080e50b2c03e790802a008815e69d85966778e9e3ac993e35482963e591ea6da80ba44042537d1809e5fe82510b0dc7e0f442bf04a943213c429b1f685ad0a5c33a00a9af602142931f080010a0c28202741471fa803d046dac600f40cf03384aa05140470c680461788119071c02200f40cf232803200080ce0a481c6229945615e9421071c2da61440cf232803200081c60a688ae0a580cd0a6c29a00041c722888aa07142b715e96910a8d69a15e96dd0a4d79e15e985509fd69615e96d909ec01200f427344387de48d425f06183c6745425729080da2558cd60158e92666425324e8031093c49e2d441cf103809d03acb2a00f4057) (ReplayFast.packedGroup 6 0xf87ea00b80b6396997216581b601ccc0e0454003017803e1fa802e01c87c20009ada014828607c81e60208a5a04280a1020c02a1f080020348076165818e31080ed01cc09e01c80ca04c4077442907629a921901cc09e03482860708072017803e1fa802e01d80a600f87ea020921a48a894e00240830208096136889d025d0763689079020d10e399910901dc08204a819e027404f06d997100bc096013803e09f87ea00b801a46a8fb607e828a01d82ae2958595013c09600f827e013823101dc27e0a183ee066819e0aa404f02580ba00b803e09f801a01d9c1a58d81c207e81fe07b81e23e291a201f804e067809e0348e66040407734b809600f827e006807603d828901dcd2e025803e09f801a01d828603dc1fa0fa994a46d407732f809600f827e1fa803e025827e09a832200b85a6067819a0068ace01d804e3e28c0e3f3407703d82c100bc03e09f87c200080ba01480fa0a18b9a01d811e27b802d03ec03e09f80ba1fa9ada00a83861f0800200681fa09a831a46a8c421ad40bb00f827e6fe405b016803d025c096026de5600f409702e802a026809604180fa3038a7903ec09603e8c0e34b91f903ec03e004802234b8c0e48d80fa489410700f8012008801a41891a2465807e03ec95628f803e2be81666e380da21c8d9239c825622e409b00a80960068596026906265a9195026c59600a803e0048c4202687c206082ee03bc3861a3409b00f87fa26e8ace059803e0048042170803e0048099010c04200992d610c40cf00f81a201140bb00f8a567709f5232582661f98509025ceea02540af1f08b2d025c0ba201803e0b5802a02b832e30380220048af634b8fce42292364898a3e06180ce0598096036859638b88264c484b21168c6e14240cf2a781b102ec01a065926902bc03e00684063ce837a0b291b5029c12204c40a303e804d01ec07a028849501ec07a00f8a660739971028c0a201f8fae41e80a6295801248580466b18b8665c922a09f910e03583fa1f487c226e40a703a922d028c03e01e907a01f8fae004921601180ae6aa9229021c07a41e807e3eb83be0a387ea004804648a80ae485407b125803e01e910e01f8fae790892e48d827a48a92160618046033896a20a80863a09e3e38a82d241a8d123be407b01f8fae155840602980a220d807a07d80ba033c2e248a82a608d827a485408701f9e4220d80ce02180e30049215033c0d20378292039873e12980ed021c08603891e9028ca56101820e08180a620d80fa12b408744382720f3994270f40471258a5630188b633890f6011893501fc01a469406302d806101cc2020a14063002802a00f8012008997206d8d2e018801a01c8c0e468894e4694073489894e48d406379290d5011cba6044400b00296960119716018839600384263728e061a8817e60296da2e7807200f86161fa8e5a6b6997206f808600681b614c90d5011c06200286a20518911002d6da002807e169804501fc07e5b6800a04c845e064800e10d80625b184ba14896ae5c696f616d8bbe46486961a486665c795f25ba829e62f86f214e814a055804e02c959901fd6da002800e01896c616c85a6535821a05485fa17d970e5ab971a5bd87027d8406301f806217a8219018c07e08696da05b807e01180b2028807e011800a04c84ba043806206484625bd823e1a586661a4971e5ba95f205398bd018c00e00294d65a580627059719028c1c6088408b468801a435407f5b6800a16640471b3809d002c0a20028046077400b028808a04c800a120804724899ce00f400b0028136041807e16180ca033821a0928045033c16206a40a304c808a033813a12082ee03280a204d815a11d40cf17781de0588ad22e980ce01d829a032408b09e813e022812e2b4408b09e813e04e8baa120808a176817215981e905cd6c222896c904fc4ba094856604e96c504cc00e039412f2e9826207a88a20ad40fb0b383120dc40b76b6803d028c4d20a2405f6fe803d003c4ce6d6812e04c96de5b4851e4fb807e02880b64a68baa72a94c62fe86620b184c65ad815201f863a1bc80fa1b186da5b395e20038d5e01740fb5b488c603e802904cc12e133813214585124ff80b617584ce6d6813214585124ff807e72a86620b6929a53685820b196ca04b813e57d86c205c413f16e85f25c441331339b5a4a682da04b96fa532873a16080a20b196ba5a7861e5ae84ce5a78e02659842d04bc12e0ae96fa13a96a504bd6de12196d1028db5a13380b601f813204b813e05e820a08e860a169847a08a824602890ba46881864a3424701f817a04f824617b85aa1b196fd091c2461b1817316a85ee05c423b6d6807e13380b604c812e04f820a5b4823a16a86c623182472ea824600a423b133807e02d813204b813e4c085f2028420b1339b5a0b1817b2ea8bf9028cb5e0c780a105cc43a169820a02d807e08e81722358abe05e804e55181320a142db18c8516179408302081290b5c27e07e9529))) (q (ReplayFast.packedGroup 6 0x8803600180160168046003814278f802d005c27a00f802200d802623787e6001804e66180da28e8e923a680423938d760079a4e2908afa7b480560628cd60058029010c55a20a821d002c03e31a9f4e4c482e609e9b75001c06203a800a09f8005002c00a010803e00a805a09e81ce006802600880363039a32003802e6b181da1f5801e03180a9010c05e00f827a0089e42009800e010801200d8cfa23781da7658dba3708e963d49dd624f405f09e803e0089ac600987e600d801e1ac8045016c02a34b8011014c16e02c8221013c0262558035000c002130404b0009c89010c0021e4403b0008ec900dc002436402f00090c9009c002435401f00090dd006c002413401300090e9003c00242e400b425800300f801200f9ac6000823e1ef800a000801a31e400b007800a000823e00f802600b868e0618216003402f0008496695402700092261258091007c00a000823e00f9e4200a9a5631e868e0078216061808a48696162899ef6442401f000803e7908c7a08f800f0bc86f6003400b000823e00282f2113800e006802a31282bd006c002125400f0008496165400b05f803e0858022000823e795800a746849600a400b444871a48a400300f801200280020bb81821f0865e003800225a895e00d400f002829200081821f0802e01682ee18b860e039865202f828d002c03e004800a00f80020108022003804600a803e008800e34b8c0e007400f000802e006800e43e401f000802e48d81ca489400f4689f3601f400b00f800a2be8a42000802e007800a00f8d4a31789fe2908afa18a800e064800200485da010993613f897d003c00200f800a2be8a4225e802e2c6801a039800e0a3892e0ff82e200a862a09e85da010806e70d86a20088d2e152817626191b5007c2e20a38b39002c00200b803e00291122888022004910e442895e061882a6d485c608d8c3e03782a600e400b002802a00780e62f58002037803e00680120098c4222f803646882422cb91e5009c03e004802248690b648a401f002802a000803e008801200982a6007921a6c99229007c03e004802228d80020e0802e0068f1a31099e200d81d24688e0e3a780ae00740270648469002c00a012804e0098052093825a41b405300f801a0144027002804a0138025014de3e465404f7798f61009c0e6009827a013402700080de00f90b6009404f002826e41d404b00f9e42000804a0e0803e00480364869f3a489404b0c3803e0009d5a009c022021400b000802600b833a0a3803e008804a01e8956002404b009803e000802e0ce828e0088186002804a2558382443404b00a833a00f87ea2c28595009c00200b833a0a3803e013802600a800200b803e00480364b3910900dc03e00880e1009c03e004802628e803e000802e790910a02292260e080364799e5e008807900dc002036802e0ce828e09380ae01a8635009c00200b833a0a3803e012808a00b803e000833a0a3804a3e98045000c03e6b1806600f80020738026165802a09e802e3108036442907624093a202b91e500dc072019803e00081ce009859600a827a4a88036017802e01d99de3ac8d520a58b2e47e91020e0805101dc072009802a00f80020738a7901ccc0e019c03e00081ce009859600a802e00690fa4188066310890268c9195019c03e00081ce0098596006906200b90fa0e0827a468802a4a8805e46d805325d99de33e8d59009c27a4a8803600f805e2c38002073802e0069e4200990fa41891a246a91b60e088de035897628a8cfa4958a8e1f4863e38a808e01b8601009c02603380d209e805e00f8002073802e0148066165802a034803e00081ce00b8c0e03f406700b800200f81ce017827a034805209d84320098045014c01a43e906246891aa0e0830605a8d8a2f3403700f802606d827a017892a00081ce00b829209d805200d8082790804630740372be8c81009c27a017803e00081ce00b80261f082922bd80d209d8036442907601d83820c18a3a2908afa64d82fe0a989fe18a85d900dc7c2063894e197402709e805e00f801a00991a26b186b246a40272b3807200f800207384ce009802e6b18c0e301846602588b63259f69009c0360098066068409700a859634b8c42057407303981920258002027817e09e803e073802e16681ae00f9ac601c8595025c03e6b180e6006809646a409f039803e006809e0259ac646a409f2fc80e5025c05e09e801a468894e00f8002073906200b88720ac882a02580d2069409700690fa418830628e8d960d3405f00f8002073805e0089079017c05e071807a075405f00f80020739e4200a805e0e0830604685966778b0a6b08e9e05f80d264f83c20708281017c03e00b8211000c02e00f801a1fa805e4a8800243e91a246a8096034803e00680226b6807e00a8c4206e9062048812603982a203c4097006802e000805e468803e1fa91aa02d802a027817e0a4819a008807e0a29aa608b81b60308031000c002017817e) (ReplayFast.packedGroup 3 0x28c0e00f800e06d9972002802200180020a397361bb9a360148a0a00c400309e800600f8022000800e6b181b665c800a790804a0598a9e00d802623787e6013809a00e822657685a20e1897e30a9a32660830e00b400f00f825e002c27a009803e0088036003805a125800a1ac801d003c00600f802200380021f98046016400f09e80121f9802600f802200d8006005801a00a805a0119a9a003814200b402b09e8016006803e008803600988de001804e6618042007805a24b8495005c27a00487e6009803e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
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
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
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
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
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
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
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
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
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
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  intro h16 h32 h62 h64 h78 h88 h92 h93 h96 h104 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u119 := (R (R u120 (R (R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u104 104) u116 116) 120) u128 128)
  have u118 := (R (R u120 (R (R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u104 104) u116 116) 120) u128 128)
  have u117 := (R u119 (R u118 (R u113 (zu 52 1 [53,54,48] (by decide)) 113) 118) 119)
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u55 := (R u119 (m.sepC 54 (by decide)) 119)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26329 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z808,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z808,Z808⟩,⟨(R u93 Z1614 93),(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u120 (R u119 (zu 54 1 [55,50,38] (by decide)) 119) 120)⟩,⟨⟨Z176,(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z176,Z176⟩,⟨Z1002,(zp false [5,18,29] [] 0 0 (by decide)),Z1002,Z1002⟩,(zl 37 0 [36,39,33,45,5] (by decide)),(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨Z336,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z336,Z336⟩,⟨Z1202,(zp false [9,17,24] [] 0 0 (by decide)),Z1202,Z1202⟩,bk107.2.1.1.2.1.1,(zb 23 0 (by decide))⟩,⟨⟨Z512,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),Z512,Z512⟩,⟨Z1365,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z1365,Z1365⟩,bk109.2.1.2.2.1,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [7,35,47] [] 0 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1769,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u104 104),Z1769,Z1769⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨Z192,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z192,Z192⟩,⟨Z1065,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u88 88) u116 116),Z1065,Z1065⟩,(R u119 (zu 38 1 [36,54,6] (by decide)) 119),(m.conC 1 (by decide))⟩,⟨⟨Z359,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),Z359,Z359⟩,⟨Z1284,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),Z1284,Z1284⟩,bk107.2.1.2.1.2.2,(zb 30 0 (by decide))⟩,⟨⟨Z573,(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),Z573,Z573⟩,⟨Z1422,(zp false [17,20,29] [] 0 0 (by decide)),Z1422,Z1422⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u104 104) u128 128),(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z934,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),Z934,Z934⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z261,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z261,Z261⟩,⟨Z1109,(R (zp false [5,39,57] [] 0 0 (by decide)) u104 104),Z1109,Z1109⟩,(R u109 bk107.1.2.1.2.1.1 109),(zb 9 3 (by decide))⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (zp false [3,51] [46] 0 1 (by decide)) u116 116),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1315,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z1315,Z1315⟩,bk45.1.2.1.2.2.2,(zb 37 2 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u93 Z1503 93),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R (R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113) u117 117),(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z985,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z985,Z985⟩,(R (R (zl 35 1 [34,33,39,43,51] (by decide)) u104 104) u116 116),(R u64 (zu 59 0 [58,63,27] (by decide)) 64)⟩,⟨⟨Z300,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨Z1153,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Z1153,Z1153⟩,bk43.2.1.1.1.1,(zb 14 5 (by decide))⟩,⟨⟨Z480,(zp false [5,57] [46] 0 1 (by decide)),Z480,Z480⟩,⟨Z1341,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z1341,Z1341⟩,bk109.1.2.1.1.2,(zb 44 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 Z1539 62),(R (R (zp false [18,27,51] [] 0 0 (by decide)) u92 92) u116 116),(R u62 Z1539 62),(R u62 Z1539 62)⟩,(R u119 bk113.2.1.1.2.2.1 119),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R (R Z824 u78 78) u96 96),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1623 u96 96),(R (zp false [20,33,51] [] 0 0 (by decide)) u116 116),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u120 (R u119 (zu 54 1 [55,38,22] (by decide)) 119) 120)⟩,⟨⟨Z180,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z180,Z180⟩,⟨Z1006,(zp false [5,20,24] [] 0 0 (by decide)),Z1006,Z1006⟩,(R u118 (zu 37 1 [36,33,53] (by decide)) 118),(R u64 (R u62 (zu 61 0 [63,57,29] (by decide)) 62) 64)⟩,⟨⟨Z344,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z344,Z344⟩,⟨(R Z1222 u32 32),(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),(R Z1222 u32 32),(R Z1222 u32 32)⟩,bk107.2.1.1.2.1.2,(zb 24 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1403,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u116 116),Z1403,Z1403⟩,(R u45 bk43.2.2.1.2.1.1 45),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z35,Z35⟩,⟨Z906,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z906,Z906⟩,⟨Z1774,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u88 88) u116 116),Z1774,Z1774⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u93 Z1076 93),(zp false [5,24,57] [] 0 0 (by decide)),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(zu 39 0 [38,37,47] (by decide)),(m.conC 11 (by decide))⟩,⟨⟨Z366,(zp true [47,59,62] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R u93 Z1292 93),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,bk107.2.1.2.2.2.1,(zb 33 0 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1433,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1433,Z1433⟩,bk49.1.1.2.1.2.1,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z958,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z958,Z958⟩,⟨Z1837,(R (R (zp false [27,51,57] [] 0 0 (by decide)) u92 92) u116 116),Z1837,Z1837⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z268,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z268,Z268⟩,⟨(R u118 Z1128 118),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(zl 41 0 [40,43,45,33,57] (by decide)),(zb 11 3 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1319,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z1319,Z1319⟩,bk109.1.2.2.2.2.2,(zb 38 2 (by decide))⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1509 93),(zp false [17,29,57] [] 0 0 (by decide)),(R u93 Z1509 93),(R u93 Z1509 93)⟩,bk49.1.2.1.2.1,(R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z141,Z141⟩,⟨Z990,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z990,Z990⟩,(R (R (zl 35 1 [34,39,43,51,3] (by decide)) u104 104) u116 116),(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z309,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z309,Z309⟩,⟨(R Z1173 u55 55),(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),(R Z1173 u55 55),(R Z1173 u55 55)⟩,bk43.1.2.1.2.2.1,(zb 17 3 (by decide))⟩,⟨⟨Z489,(zp false [6,20] [46] 0 1 (by decide)),Z489,Z489⟩,⟨Z1351,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z1351,Z1351⟩,bk45.2.2.1.1.2.1,(zb 47 0 (by decide))⟩,⟨⟨Z750,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z750,Z750⟩,⟨Z1572,(zp false [18,30,57] [] 0 0 (by decide)),Z1572,Z1572⟩,bk113.2.1.1.1.2.1,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (zp false [3,17,51] [] 0 0 (by decide)) u116 116),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [23,24,39] [] 0 0 (by decide)) u88 88) u104 104),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z184,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z184,Z184⟩,⟨Z1018,(R (zp false [5,20,51] [] 0 0 (by decide)) u116 116),Z1018,Z1018⟩,(R u118 (zu 37 1 [45,53,5] (by decide)) 118),(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z349,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u96 96),Z349,Z349⟩,⟨(R (R Z1226 u32 32) u56 56),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,bk43.2.1.2.1.2.1,(zb 26 2 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u116 116),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1409 u92 92),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u116 116),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 bk107.2.2.1.2.1.1 109),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z922,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z922,Z922⟩,⟨Z1780,(R (R (zp false [24,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z1780,Z1780⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [21,22,25] [] 0 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1096,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z1096,Z1096⟩,(zu 39 0 [38,47,7] (by decide)),(zb 5 4 (by decide))⟩,⟨⟨(R Z375 u16 16),(zp false [3,18] [46] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R (zp false [9,29,39] [] 0 0 (by decide)) u104 104),Z1307,Z1307⟩,bk107.2.1.1.2.2.1,(zb 33 5 (by decide))⟩,⟨⟨Z596,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z596,Z596⟩,⟨(R u93 Z1493 93),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,bk113.1.1.1.2.1,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z88,Z88⟩,⟨Z968,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),Z968,Z968⟩,⟨Z1849,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u104 104) u116 116),Z1849,Z1849⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z286,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z286,Z286⟩,⟨(R u118 Z1139 118),(zp false [6,17,29] [] 0 0 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(zu 41 1 [45,57,9] (by decide)),(zb 13 2 (by decide))⟩,⟨⟨Z455,(zp false [5,20] [40] 1 0 (by decide)),Z455,Z455⟩,⟨Z1323,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z1323,Z1323⟩,bk109.1.2.2.1.2,(zb 41 1 (by decide))⟩,⟨⟨Z688,(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),Z688,Z688⟩,⟨(R u93 Z1515 93),(zp false [18,20,29] [] 0 0 (by decide)),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u118 bk113.1.2.2.2.2.1 118),(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z161,Z161⟩,⟨Z994,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z994,Z994⟩,bk109.1.1.2.1.1,(R (R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116) u128 128)⟩,⟨⟨Z328,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z328,Z328⟩,⟨Z1188,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1188,Z1188⟩,bk107.1.2.2.2.2.2,(zb 18 1 (by decide))⟩,⟨⟨Z501,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z501,Z501⟩,⟨(R Z1355 u92 92),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,bk45.2.1.2.2.1,(m.conC 10 (by decide))⟩,⟨⟨Z758,(zp false [3,6,29] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1592,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z1592,Z1592⟩,(zl 51 0 [50,49,59,35,19] (by decide)),(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1754,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),Z1754,Z1754⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z188,(zp true [19,22,38] [] 0 0 (by decide)),Z188,Z188⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,(zl 38 0 [39,36,34,46,6] (by decide)),(R u64 (R u62 (zu 63 0 [62,61,47] (by decide)) 62) 64)⟩,⟨⟨Z353,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u96 96),Z353,Z353⟩,⟨(R Z1276 u29 29),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R Z1276 u29 29),(R Z1276 u29 29)⟩,bk43.2.1.2.2.1.2,(zb 27 3 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1415,(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),Z1415,Z1415⟩,(zu 47 1 [45,43,15] (by decide)),(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z927,(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),Z927,Z927⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [24,39,51] [] 0 0 (by decide)) u104 104) u116 116),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1101,(zp false [5,29,57] [] 0 0 (by decide)),Z1101,Z1101⟩,(zu 39 0 [35,47,7] (by decide)),(zb 7 3 (by decide))⟩,⟨⟨Z384,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z384,Z384⟩,⟨Z1311,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),Z1311,Z1311⟩,bk45.2.1.1.1.1,(zb 35 3 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1498 93),(zp false [17,24,57] [] 0 0 (by decide)),(R u93 Z1498 93),(R u93 Z1498 93)⟩,bk113.1.1.2.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z980,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z980,Z980⟩,⟨Z1858,(R (R (zp false [33,39,51] [] 0 0 (by decide)) u104 104) u116 116),Z1858,Z1858⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z296,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z296,Z296⟩,⟨Z1148,(R (zp false [6,20,39] [] 0 0 (by decide)) u104 104),Z1148,Z1148⟩,(zl 41 1 [40,43,45,57,9] (by decide)),(zb 14 1 (by decide))⟩,⟨⟨Z472,(zp false [5,29] [46] 0 1 (by decide)),Z472,Z472⟩,⟨Z1327,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u116 116),Z1327,Z1327⟩,bk109.1.2.1.2.2.2,(zb 41 5 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp false [29,39] [46] 0 1 (by decide)) u104 104),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1519,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u88 88) u116 116),Z1519,Z1519⟩,bk113.1.2.2.2.2.2,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z167,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u96 96),Z167,Z167⟩,⟨Z998,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Z998,Z998⟩,(m.sepC 37 (by decide)),(R (R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u116 116) u128 128)⟩,⟨⟨Z332,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z332,Z332⟩,⟨(R u119 Z1192 119),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u119 Z1192 119),(R u119 Z1192 119)⟩,bk107.1.2.2.1.2.1,(zb 20 0 (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z1360,Z1360⟩,bk45.2.1.2.1.1,(zb 51 1 (by decide))⟩,⟨⟨Z773,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z773,Z773⟩,⟨(R u93 Z1610 93),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u120 (R u118 (zu 53 1 [55,49,21] (by decide)) 118) 120),(zp true [7,19,22] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [7,19,47] [] 0 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z810,(zp false [3,17,18] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1615,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),Z1615,Z1615⟩,(R u120 (R u119 (zu 54 1 [55,50,22] (by decide)) 119) 120)⟩,⟨⟨Z177,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z177,Z177⟩,⟨Z1003,(zp false [5,18,33] [] 0 0 (by decide)),Z1003,Z1003⟩,(R (zl 37 0 [36,39,33,53,5] (by decide)) u54 54),(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨Z340,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z340,Z340⟩,⟨Z1204,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z1204,Z1204⟩,bk107.2.1.1.1.2.1,(zb 23 1 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1367,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u104 104),Z1367,Z1367⟩,(R (R (zl 45 1 [47,41,37,61,13] (by decide)) u78 78) u126 126),(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [7,41,59] [] 0 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z883,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z883,Z883⟩,⟨Z1771,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u116 116),Z1771,Z1771⟩,(R u62 (zu 57 0 [59,61,25] (by decide)) 62)⟩,⟨⟨Z193,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z193,Z193⟩,⟨(R Z1067 u29 29),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u119 (zu 38 1 [34,54,6] (by decide)) 119),(m.conC 2 (by decide))⟩,⟨⟨Z360,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨(R u93 Z1286 93),(zp false [9,24,57] [] 0 0 (by decide)),(R u93 Z1286 93),(R u93 Z1286 93)⟩,bk107.2.1.2.1.2.1,(zb 30 1 (by decide))⟩,⟨⟨Z579,(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),Z579,Z579⟩,⟨Z1423,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Z1423,Z1423⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u104 104) u128 128),(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z936,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z936,Z936⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z262,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z262,Z262⟩,⟨Z1112,(zp false [6,9,29] [] 0 0 (by decide)),Z1112,Z1112⟩,(R u109 bk107.1.2.1.2.1.2 109),(zb 11 0 (by decide))⟩,⟨⟨(R (R Z403 u88 88) u104 104),(zp false [5,6] [40] 0 0 (by decide)),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1316,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z1316,Z1316⟩,bk45.1.2.1.2.1,(zb 37 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u93 Z1504 93),(zp false [17,29,33] [] 0 0 (by decide)),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(m.sepC 49 (by decide)),(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z986,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z986,Z986⟩,(R (zl 35 1 [34,33,39,43,3] (by decide)) u104 104),(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨Z302,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z302,Z302⟩,⟨Z1154,(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z1154,Z1154⟩,bk43.1.2.2.2.1.1,(zb 17 0 (by decide))⟩,⟨⟨Z483,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z483,Z483⟩,⟨Z1342,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),Z1342,Z1342⟩,bk109.2.1.2.1.1,(zb 44 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1540 u29 29) u32 32),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,(R u119 bk113.2.1.1.2.1 119),(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z826 u78 78) u96 96),(zp false [3,17,29] [] 0 0 (by decide)),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp false [20,39,51] [] 0 0 (by decide)) u104 104) u116 116),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(R u119 (zu 54 1 [50,62,22] (by decide)) 119)⟩,⟨⟨Z181,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z181,Z181⟩,⟨Z1007,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z1007,Z1007⟩,(R u118 (zu 37 1 [36,53,5] (by decide)) 118),(R u64 (R u62 (zu 61 0 [63,45,29] (by decide)) 62) 64)⟩,⟨⟨Z346,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),Z346,Z346⟩,⟨(R (R Z1223 u32 32) u56 56),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107),(zb 24 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1404,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),Z1404,Z1404⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z907,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u88 88) u116 116),Z907,Z907⟩,⟨Z1777,(R (R (R (zp false [23,39,51] [] 0 0 (by decide)) u88 88) u104 104) u116 116),Z1777,Z1777⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u93 Z1082 93),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(zu 39 0 [38,37,7] (by decide)),(zb 3 4 (by decide))⟩,⟨⟨Z369,(zp false [3,5] [46] 0 1 (by decide)),Z369,Z369⟩,⟨(R u93 Z1293 93),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,bk107.2.1.2.2.2.2,(zb 33 1 (by decide))⟩,⟨⟨Z589,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z589,Z589⟩,⟨(R Z1434 u32 32),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R Z1434 u32 32),(R Z1434 u32 32)⟩,bk49.1.1.2.1.2.2,(zp true [7,19] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z959,(zp false [5,6,24] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1841,(zp false [29,30,57] [] 0 0 (by decide)),Z1841,Z1841⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z270,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z270,Z270⟩,⟨(R u118 Z1130 118),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(zl 41 0 [40,43,45,33,9] (by decide)),(zb 11 5 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1320,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),Z1320,Z1320⟩,bk109.1.2.2.2.2.1,(zb 38 3 (by decide))⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1510 93),(R (zp false [17,33,39] [] 0 0 (by decide)) u104 104),(R u93 Z1510 93),(R u93 Z1510 93)⟩,bk49.1.2.2.2.2.2,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z158,Z158⟩,⟨Z991,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z991,Z991⟩,(R (R (zl 35 1 [33,39,43,51,3] (by decide)) u104 104) u116 116),(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨Z310,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨Z1185,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),Z1185,Z1185⟩,bk43.2.1.1.2.1.2,(zb 17 4 (by decide))⟩,⟨⟨Z495,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z495,Z495⟩,⟨Z1352,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z1352,Z1352⟩,bk45.2.2.1.1.1,(zb 47 1 (by decide))⟩,⟨⟨Z752,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z752,Z752⟩,⟨Z1589,(R (R (zp false [18,39,51] [] 0 0 (by decide)) u104 104) u116 116),Z1589,Z1589⟩,(zu 51 0 [59,35,19] (by decide)),(zp true [38,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1731,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u88 88) u116 116),Z1731,Z1731⟩,bk49.2.2.2.1.1⟩,⟨⟨Z185,(zp true [19,21,41] [] 0 0 (by decide)),Z185,Z185⟩,⟨(R (R Z1036 u88 88) u92 92),(zp false [5,20,57] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R (zl 37 1 [36,39,33,45,5] (by decide)) u104 104),(R (zl 62 0 [60,58,54,46,30] (by decide)) u55 55)⟩,⟨⟨Z350,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z350,Z350⟩,⟨(R (R Z1227 u32 32) u56 56),(zp false [9,20,29] [] 0 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,bk43.2.1.2.2.1.1,(zb 26 5 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1410 u92 92),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 bk107.2.2.1.1.2.1 109),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z923,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z923,Z923⟩,⟨Z1781,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z1781,Z1781⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1097,(zp false [5,29,33] [] 0 0 (by decide)),Z1097,Z1097⟩,(zu 39 0 [37,35,47] (by decide)),(zb 6 4 (by decide))⟩,⟨⟨(R Z377 u16 16),(zp false [3,20] [40] 1 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1308,(zp false [9,29,57] [] 0 0 (by decide)),Z1308,Z1308⟩,bk107.2.2.1.1.1,(zb 35 0 (by decide))⟩,⟨⟨Z602,(zp false [20,29] [40] 1 0 (by decide)),Z602,Z602⟩,⟨(R u93 Z1494 93),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,bk113.1.1.1.2.2.2,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z969,(R (zp false [5,6,51] [] 0 0 (by decide)) u116 116),Z969,Z969⟩,⟨Z1850,(R (zp false [29,39,57] [] 0 0 (by decide)) u104 104),Z1850,Z1850⟩,bk107.2.2.2.1.1⟩,⟨⟨Z289,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z289,Z289⟩,⟨(R u118 Z1140 118),(zp false [6,18,29] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(zu 41 1 [33,57,9] (by decide)),(zb 13 3 (by decide))⟩,⟨⟨Z459,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z459,Z459⟩,⟨Z1324,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z1324,Z1324⟩,bk109.2.1.1.2.1,(zb 41 2 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (zp false [23,51] [46] 0 1 (by decide)) u88 88) u116 116),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1516 93),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u118 bk113.1.2.2.2.1 118),(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z162,Z162⟩,⟨Z995,(zp false [5,17,24] [] 0 0 (by decide)),Z995,Z995⟩,bk109.1.1.2.1.2,(R (R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u116 116) u128 128)⟩,⟨⟨Z329,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z329,Z329⟩,⟨(R u119 Z1189 119),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u119 Z1189 119),(R u119 Z1189 119)⟩,bk107.1.2.2.2.1.2,(zb 18 2 (by decide))⟩,⟨⟨Z505,(zp false [9,20] [40] 1 0 (by decide)),Z505,Z505⟩,⟨(R Z1356 u92 92),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u62 bk45.2.1.2.2.2.1 62),(zb 47 5 (by decide))⟩,⟨⟨Z764,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),Z764,Z764⟩,⟨(R (R Z1593 u29 29) u32 32),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1755,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92) u116 116),Z1755,Z1755⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z189,(zp true [19,22,47] [] 0 0 (by decide)),Z189,Z189⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R (zl 38 0 [39,36,46,54,6] (by decide)) u55 55),(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z354,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z354,Z354⟩,⟨Z1278,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z1278,Z1278⟩,bk43.2.1.1.2.2.2,(zb 29 0 (by decide))⟩,⟨⟨Z559,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z559,Z559⟩,⟨Z1416,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z1416,Z1416⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u104 104) u128 128),(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z931,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),Z931,Z931⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [24,51,57] [] 0 0 (by decide)) u116 116),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1103,(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),Z1103,Z1103⟩,(R u45 bk43.1.2.1.1.2.1 45),(zb 7 5 (by decide))⟩,⟨⟨Z390,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z390,Z390⟩,⟨Z1312,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),Z1312,Z1312⟩,bk45.1.2.2.1.2.2,(zb 35 5 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1499 93),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,bk113.1.1.2.1.2.1,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z982,(zp false [5,9,29] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1859,(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),Z1859,Z1859⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1149,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1149,Z1149⟩,(zl 41 1 [40,43,33,57,9] (by decide)),(zb 14 2 (by decide))⟩,⟨⟨Z474,(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),Z474,Z474⟩,⟨Z1338,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z1338,Z1338⟩,bk109.1.2.2.1.1,(zb 42 0 (by decide))⟩,⟨⟨Z696,(zp false [3,5,6] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1536,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),Z1536,Z1536⟩,bk113.1.2.1.2.1,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z172,Z172⟩,⟨Z999,(R (zp false [5,17,51] [] 0 0 (by decide)) u116 116),Z999,Z999⟩,(zu 37 0 [36,33,5] (by decide)),(R (R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u116 116) u128 128)⟩,⟨⟨Z333,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z333,Z333⟩,⟨(R u119 Z1193 119),(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,bk107.1.2.2.1.2.2,(zb 20 1 (by decide))⟩,⟨⟨Z509,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z509,Z509⟩,⟨Z1361,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92) u104 104),Z1361,Z1361⟩,(R u62 bk45.2.2.1.2.1 62),(zb 51 2 (by decide))⟩,⟨⟨Z774,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z774,Z774⟩,⟨(R u93 Z1611 93),(R (zp false [20,24,51] [] 0 0 (by decide)) u116 116),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u120 (R u118 (zu 53 1 [55,37,21] (by decide)) 118) 120),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [7,21,22] [] 0 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z812,(zp false [3,17,20] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1617,(zp false [20,29,57] [] 0 0 (by decide)),Z1617,Z1617⟩,(R u120 (R u119 (zu 54 1 [55,62,38] (by decide)) 119) 120)⟩,⟨⟨Z178,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z178,Z178⟩,⟨Z1004,(R (zp false [5,18,39] [] 0 0 (by decide)) u104 104),Z1004,Z1004⟩,(R (zl 37 0 [36,39,45,53,5] (by decide)) u54 54),(R u64 (R u62 (zu 61 0 [60,63,29] (by decide)) 62) 64)⟩,⟨⟨Z341,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),Z341,Z341⟩,⟨Z1207,(zp false [9,17,29] [] 0 0 (by decide)),Z1207,Z1207⟩,bk107.1.2.1.2.2.2,(zb 23 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1385,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),Z1385,Z1385⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 57 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z904,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z904,Z904⟩,⟨Z1772,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z1772,Z1772⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z194,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z194,Z194⟩,⟨(R u93 Z1070 93),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (zl 38 1 [39,36,34,46,6] (by decide)) u104 104),(zb 0 3 (by decide))⟩,⟨⟨Z363,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),Z363,Z363⟩,⟨(R u93 Z1287 93),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,bk107.2.1.2.2.1.1,(m.conC 5 (by decide))⟩,⟨⟨(R Z586 u16 16),(zp false [18,20] [40] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,(R (zp false [17,20,51] [] 0 0 (by decide)) u116 116),Z1427,Z1427⟩,bk49.1.1.1.1.2.2,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z941,(zp false [5,6,17] [] 0 0 (by decide)),Z941,Z941⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [27,33,51] [] 0 0 (by decide)) u92 92) u116 116),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z263,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z263,Z263⟩,⟨Z1126,(R (zp false [6,9,39] [] 0 0 (by decide)) u104 104),Z1126,Z1126⟩,(m.sepC 41 (by decide)),(zb 11 1 (by decide))⟩,⟨⟨(R (R Z404 u88 88) u104 104),(zp false [5,6] [46] 0 1 (by decide)),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1317,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z1317,Z1317⟩,bk45.2.1.1.2.2.2,(zb 38 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u93 Z1506 93),(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),(R u93 Z1506 93),(R u93 Z1506 93)⟩,bk49.1.2.2.1.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z988,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z988,Z988⟩,(R (R (zl 35 1 [34,33,39,51,3] (by decide)) u104 104) u116 116),(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z305,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z305,Z305⟩,⟨Z1156,(zp false [6,29,33] [] 0 0 (by decide)),Z1156,Z1156⟩,bk43.1.2.2.1.2.1,(zb 17 1 (by decide))⟩,⟨⟨Z484,(zp false [6,18] [46] 0 1 (by decide)),Z484,Z484⟩,⟨Z1343,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),Z1343,Z1343⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109),(zb 44 2 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp false [3,5,29] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1550 93),(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u119 bk113.2.1.1.1.2.2 119),(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [7,25,59] [] 0 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z827 u78 78) u96 96),(zp false [3,17,33] [] 0 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [20,51,57] [] 0 0 (by decide)) u116 116),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R u119 (zu 54 1 [62,38,22] (by decide)) 119)⟩,⟨⟨Z182,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u96 96),Z182,Z182⟩,⟨Z1008,(zp false [5,20,29] [] 0 0 (by decide)),Z1008,Z1008⟩,(R u118 (zu 37 1 [33,45,53] (by decide)) 118),(R u62 (R (zl 61 0 [60,57,53,45,29] (by decide)) u54 54) 62)⟩,⟨⟨Z347,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),Z347,Z347⟩,⟨(R Z1224 u56 56),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R Z1224 u56 56),(R Z1224 u56 56)⟩,(m.sepC 43 (by decide)),(zb 24 3 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1407 u92 92),(R (R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104) u116 116),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 bk107.2.2.1.2.1.2 109),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z920,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),Z920,Z920⟩,⟨Z1778,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z1778,Z1778⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1091 u117 117),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R Z1091 u117 117),(R Z1091 u117 117)⟩,(zu 39 0 [38,35,47] (by decide)),(zb 3 5 (by decide))⟩,⟨⟨Z372,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z372,Z372⟩,⟨(R u93 Z1299 93),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,bk107.2.1.2.2.1.2,(zb 33 3 (by decide))⟩,⟨⟨(R Z590 u16 16),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1435 u32 32),(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R Z1435 u32 32),(R Z1435 u32 32)⟩,bk49.1.1.2.2.2.2,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z960,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z960,Z960⟩,⟨Z1844,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),Z1844,Z1844⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z276,(zp true [22,26,41] [] 0 0 (by decide)),Z276,Z276⟩,⟨(R u118 Z1131 118),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(zl 41 0 [40,43,45,57,9] (by decide)),(zb 13 0 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1321,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),Z1321,Z1321⟩,bk109.1.2.2.2.1,(zb 38 5 (by decide))⟩,⟨⟨Z676,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z676,Z676⟩,⟨(R u93 Z1513 93),(R (zp false [17,33,51] [] 0 0 (by decide)) u116 116),(R u93 Z1513 93),(R u93 Z1513 93)⟩,bk49.1.2.2.2.2.1,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z159,Z159⟩,⟨Z992,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z992,Z992⟩,(m.sepC 36 (by decide)),(R u64 (zu 59 0 [63,43,27] (by decide)) 64)⟩,⟨⟨Z320,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z320,Z320⟩,⟨Z1186,(R (zp false [6,39,57] [] 0 0 (by decide)) u104 104),Z1186,Z1186⟩,(R u43 (zl 42 0 [43,40,46,34,58,10] (by decide)) 43),(zb 17 5 (by decide))⟩,⟨⟨Z499,(R (zp false [6,39] [40] 0 0 (by decide)) u104 104),Z499,Z499⟩,⟨Z1353,(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88) u104 104),Z1353,Z1353⟩,(R u62 bk45.2.2.1.1.2.2 62),(zb 47 2 (by decide))⟩,⟨⟨Z753,(zp false [3,6,20] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1590,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z1590,Z1590⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1742,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z1742,Z1742⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z186,(zp true [19,21,59] [] 0 0 (by decide)),Z186,Z186⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,(m.sepC 38 (by decide)),(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨Z351,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z351,Z351⟩,⟨Z1254,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z1254,Z1254⟩,bk43.2.1.2.1.1,(zb 27 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1411 u92 92),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(m.sepC 47 (by decide)),(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,25,35] [] 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z924,(zp false [3,29,33] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1782,(zp false [24,29,57] [] 0 0 (by decide)),Z1782,Z1782⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [21,22,59] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1098,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),Z1098,Z1098⟩,(zu 39 0 [37,35,7] (by decide)),(zb 7 0 (by decide))⟩,⟨⟨Z380,(zp false [3,20] [46] 0 1 (by decide)),Z380,Z380⟩,⟨Z1309,(R (zp false [9,30,39] [] 0 0 (by decide)) u104 104),Z1309,Z1309⟩,(zl 43 1 [41,47,35,59,11] (by decide)),(zb 35 1 (by decide))⟩,⟨⟨Z609,(zp false [20,30] [40] 1 0 (by decide)),Z609,Z609⟩,⟨(R u93 Z1495 93),(zp false [17,24,29] [] 0 0 (by decide)),(R u93 Z1495 93),(R u93 Z1495 93)⟩,bk113.1.1.1.1.2.2,(R (R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z970,(zp false [5,6,57] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1853,(R (zp false [29,51,57] [] 0 0 (by decide)) u116 116),Z1853,Z1853⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u118 Z1141 118),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(zl 41 1 [40,43,45,33,57] (by decide)),(zb 13 5 (by decide))⟩,⟨⟨Z470,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z470,Z470⟩,⟨Z1325,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z1325,Z1325⟩,bk109.2.1.1.2.2.2,(zb 41 3 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1517 93),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u118 bk113.1.2.2.1.2.2 118),(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z164,Z164⟩,⟨Z996,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z996,Z996⟩,bk109.1.1.2.2.2.1,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z330,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z330,Z330⟩,⟨(R u119 Z1190 119),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u119 Z1190 119),(R u119 Z1190 119)⟩,bk107.2.1.1.1.1,(zb 18 4 (by decide))⟩,⟨⟨(R Z506 u78 78),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,bk45.2.1.2.1.2.2,(zb 48 0 (by decide))⟩,⟨⟨Z767,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z767,Z767⟩,⟨(R (R Z1595 u29 29) u32 32),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R (R Z1595 u29 29) u32 32),(R (R Z1595 u29 29) u32 32)⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56),(zp true [7,14,19] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1756,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z1756,Z1756⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z190,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z190,Z190⟩,⟨(R Z1063 u29 29),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R Z1063 u29 29),(R Z1063 u29 29)⟩,(R (zl 38 0 [39,34,46,54,6] (by decide)) u55 55),(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩,⟨⟨Z356,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),Z356,Z356⟩,⟨(R Z1279 u29 29),(zp false [9,24,29] [] 0 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,bk43.2.1.1.2.2.1,(zb 29 2 (by decide))⟩,⟨⟨Z565,(zp false [17,29] [40] 1 0 (by decide)),Z565,Z565⟩,⟨Z1417,(zp false [17,20,24] [] 0 0 (by decide)),Z1417,Z1417⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u104 104),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z932,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),Z932,Z932⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨Z244,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z244,Z244⟩,⟨Z1106,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),Z1106,Z1106⟩,(R u109 bk107.1.2.1.1.2.1 109),(zb 9 0 (by decide))⟩,⟨⟨(R Z400 u88 88),(R (zp false [3,39] [46] 0 0 (by decide)) u104 104),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1313,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z1313,Z1313⟩,bk45.2.1.1.1.2.1,(zb 37 0 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp false [20,51] [46] 0 1 (by decide)) u116 116),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1500 93),(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R u93 Z1500 93),(R u93 Z1500 93)⟩,bk113.1.2.1.1.2.2,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z983,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),Z983,Z983⟩,(zl 35 0 [34,39,43,51,3] (by decide)),(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z298 u78 78),(zp true [22,38,47] [] 0 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1150,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z1150,Z1150⟩,(zl 41 1 [40,45,33,57,9] (by decide)),(zb 14 3 (by decide))⟩,⟨⟨Z475,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),Z475,Z475⟩,⟨Z1339,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z1339,Z1339⟩,bk109.1.2.1.2.2.1,(zb 42 1 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u62 Z1537 62),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u62 Z1537 62),(R u62 Z1537 62)⟩,(m.sepC 50 (by decide)),(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z173,Z173⟩,⟨Z1000,(zp false [5,17,57] [] 0 0 (by decide)),Z1000,Z1000⟩,(zu 37 0 [39,33,5] (by decide)),(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨Z334,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z334,Z334⟩,⟨(R u119 Z1194 119),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R u119 Z1194 119),(R u119 Z1194 119)⟩,bk107.1.2.2.1.1,(zb 20 2 (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1362,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92) u116 116),Z1362,Z1362⟩,bk109.2.2.1.1.1,(zb 51 4 (by decide))⟩,⟨⟨Z775,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z775,Z775⟩,⟨(R u93 Z1612 93),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u93 Z1612 93),(R u93 Z1612 93)⟩,(R (R u118 (R (zl 53 1 [52,49,61,37,21] (by decide)) u117 117) 118) u126 126),(zp true [7,19,35] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z821,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z821,Z821⟩,⟨Z1618,(R (zp false [20,33,39] [] 0 0 (by decide)) u104 104),Z1618,Z1618⟩,(R u120 (R u119 (zu 54 1 [55,62,22] (by decide)) 119) 120)⟩,⟨⟨Z179,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z179,Z179⟩,⟨Z1005,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z1005,Z1005⟩,(R (zl 37 0 [39,33,45,53,5] (by decide)) u54 54),(R u62 (zu 61 0 [60,57,29] (by decide)) 62)⟩,⟨⟨Z343,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u96 96),Z343,Z343⟩,⟨Z1213,(zp false [9,17,33] [] 0 0 (by decide)),Z1213,Z1213⟩,bk107.1.2.1.2.2.1,(zb 24 0 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1397,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),Z1397,Z1397⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 57 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z905,Z905⟩,⟨Z1773,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u88 88) u104 104),Z1773,Z1773⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1071,(R (zp false [5,24,51] [] 0 0 (by decide)) u116 116),Z1071,Z1071⟩,(zu 39 0 [38,37,35] (by decide)),(m.conC 3 (by decide))⟩,⟨⟨Z365,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u96 96),Z365,Z365⟩,⟨Z1290,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z1290,Z1290⟩,bk107.2.1.2.1.1,(m.conC 11 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp false [18,20] [46] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1429,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z1429,Z1429⟩,bk49.1.1.1.2.1,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,41,59] [] 0 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z957,(zp false [5,6,20] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1833,(R (R (R (zp false [27,39,51] [] 0 0 (by decide)) u92 92) u104 104) u116 116),Z1833,Z1833⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z267,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z267,Z267⟩,⟨Z1127,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z1127,Z1127⟩,(zu 41 0 [33,57,9] (by decide)),(zb 11 2 (by decide))⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1318,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z1318,Z1318⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 38 1 (by decide))⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1507 93),(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),(R u93 Z1507 93),(R u93 Z1507 93)⟩,bk49.1.2.1.2.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z139,Z139⟩,⟨Z989,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z989,Z989⟩,(R (zl 35 1 [34,33,43,51,3] (by decide)) u116 116),(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨Z308,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z308,Z308⟩,⟨Z1160,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),Z1160,Z1160⟩,bk43.1.2.1.2.2.2,(zb 17 2 (by decide))⟩,⟨⟨Z488,(zp false [6,20] [40] 1 0 (by decide)),Z488,Z488⟩,⟨Z1350,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z1350,Z1350⟩,(m.sepC 45 (by decide)),(m.conC 4 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp false [3,5,33] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,bk113.2.1.1.2.2.2,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z828 u96 96),(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R u119 (R (zl 54 1 [52,50,62,38,22] (by decide)) u117 117) 119)⟩,⟨⟨Z183,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z183,Z183⟩,⟨Z1009,(zp false [5,20,33] [] 0 0 (by decide)),Z1009,Z1009⟩,(R u118 (zu 37 1 [33,53,5] (by decide)) 118),(m.sepC 62 (by decide))⟩,⟨⟨Z348,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96),Z348,Z348⟩,⟨(R (R Z1225 u32 32) u56 56),(zp false [9,18,29] [] 0 0 (by decide)),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,bk43.2.1.2.1.2.2,(zb 26 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u104 104),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1408 u92 92),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 bk107.2.2.1.1.2.2 109),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z921,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z921,Z921⟩,⟨Z1779,(R (R (zp false [24,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z1779,Z1779⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [19,35,59] [] 0 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1095,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u92 92) u116 116),Z1095,Z1095⟩,(zu 39 0 [38,35,7] (by decide)),(zb 5 0 (by decide))⟩,⟨⟨(R Z374 u16 16),(zp false [3,17] [46] 0 1 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,(zp false [9,29,33] [] 0 0 (by decide)),Z1304,Z1304⟩,bk107.2.1.1.2.2.2,(zb 33 4 (by decide))⟩,⟨⟨(R Z591 u16 16),(zp false [20,24] [40] 1 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1439 u32 32),(R (R (zp false [17,23,51] [] 0 0 (by decide)) u88 88) u116 116),(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z87,Z87⟩,⟨Z967,(zp false [5,6,29] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1847,(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),Z1847,Z1847⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z285,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z285,Z285⟩,⟨Z1138,(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z1138,Z1138⟩,(zu 41 1 [43,57,9] (by decide)),(zb 13 1 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp false [5,18] [46] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1322,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z1322,Z1322⟩,bk109.2.1.1.1.1,(zb 41 0 (by decide))⟩,⟨⟨Z677,(R (R (zp false [23,39] [40] 0 0 (by decide)) u88 88) u104 104),Z677,Z677⟩,⟨(R u93 Z1514 93),(R (R (zp false [17,39,51] [] 0 0 (by decide)) u104 104) u116 116),(R u93 Z1514 93),(R u93 Z1514 93)⟩,bk49.1.2.1.1.2.2,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78) u96 96),Z160,Z160⟩,⟨Z993,(zp false [5,17,20] [] 0 0 (by decide)),Z993,Z993⟩,bk45.1.1.2.2.1,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨Z323,(zp true [25,41,59] [] 0 0 (by decide)),Z323,Z323⟩,⟨(R u119 Z1187 119),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u119 Z1187 119),(R u119 Z1187 119)⟩,bk107.1.2.2.2.2.1,(zb 18 0 (by decide))⟩,⟨⟨Z500,(R (zp false [6,51] [46] 0 1 (by decide)) u116 116),Z500,Z500⟩,⟨(R Z1354 u92 92),(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88) u116 116),(R Z1354 u92 92),(R Z1354 u92 92)⟩,bk45.2.1.2.2.2.2,(zb 47 3 (by decide))⟩,⟨⟨Z755,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z755,Z755⟩,⟨Z1591,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z1591,Z1591⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp false [3,18,29] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1748,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z1748,Z1748⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z187,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z187,Z187⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R (zl 38 0 [39,36,34,46,54] (by decide)) u55 55),(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩,⟨⟨Z352,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z352,Z352⟩,⟨(R Z1275 u29 29),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z1275 u29 29),(R Z1275 u29 29)⟩,bk43.2.1.2.2.2.1,(zb 27 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1412,(zp false [17,18,29] [] 0 0 (by decide)),Z1412,Z1412⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z926,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),Z926,Z926⟩,⟨Z1784,(R (zp false [24,33,51] [] 0 0 (by decide)) u116 116),Z1784,Z1784⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u96 96),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1100,(R (zp false [5,29,51] [] 0 0 (by decide)) u116 116),Z1100,Z1100⟩,(zu 39 0 [37,47,7] (by decide)),(zb 7 1 (by decide))⟩,⟨⟨Z381,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z381,Z381⟩,⟨Z1310,(zp false [9,30,57] [] 0 0 (by decide)),Z1310,Z1310⟩,bk45.1.2.2.2.1,(zb 35 2 (by decide))⟩,⟨⟨Z613,(zp false [20,33] [40] 1 0 (by decide)),Z613,Z613⟩,⟨(R u93 Z1497 93),(R (zp false [17,24,39] [] 0 0 (by decide)) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,bk113.1.1.1.1.2.1,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z971,(zp false [5,9,20] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1856,(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z1856,Z1856⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1142 u88 88),(zp false [6,20,29] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(zl 41 1 [40,43,45,33,9] (by decide)),(zb 14 0 (by decide))⟩,⟨⟨Z471,(zp false [5,29] [40] 1 0 (by decide)),Z471,Z471⟩,⟨Z1326,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),Z1326,Z1326⟩,bk109.2.1.1.1.2,(zb 41 4 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp false [27,51] [46] 0 1 (by decide)) u92 92) u116 116),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1518 93),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R u93 Z1518 93),(R u93 Z1518 93)⟩,bk113.2.1.1.1.1,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z166,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z166,Z166⟩,⟨Z997,(zp false [5,17,29] [] 0 0 (by decide)),Z997,Z997⟩,(R (zl 36 1 [37,38,32,52,4] (by decide)) u117 117),(R (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) u116 116)⟩,⟨⟨Z331,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z331,Z331⟩,⟨Z1191,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z1191,Z1191⟩,bk107.1.2.2.2.1.1,(zb 18 5 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u62 bk45.2.1.2.1.2.1 62),(zb 51 0 (by decide))⟩,⟨⟨Z772,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z772,Z772⟩,⟨(R u93 Z1609 93),(R (R (zp false [20,23,51] [] 0 0 (by decide)) u88 88) u116 116),(R u93 Z1609 93),(R u93 Z1609 93)⟩,(R u120 (R u118 (zu 53 1 [55,49,37] (by decide)) 118) 120),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp false [3,20,29] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1768,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z1768,Z1768⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z191,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z191,Z191⟩,⟨(R Z1064 u29 29),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R Z1064 u29 29),(R Z1064 u29 29)⟩,(R (zl 38 0 [36,34,46,54,6] (by decide)) u55 55),(m.conC 0 (by decide))⟩,⟨⟨Z357,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u96 96),Z357,Z357⟩,⟨(R u93 Z1281 93),(zp false [9,24,33] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,bk43.2.2.1.1.1,(zb 29 3 (by decide))⟩,⟨⟨Z568,(zp false [17,29] [46] 0 1 (by decide)),Z568,Z568⟩,⟨Z1421,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z1421,Z1421⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u128 128),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z933,(R (R (zp false [3,39,51] [] 0 0 (by decide)) u104 104) u116 116),Z933,Z933⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u116 116),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z247,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z247,Z247⟩,⟨Z1107,(R (R (zp false [5,39,51] [] 0 0 (by decide)) u104 104) u116 116),Z1107,Z1107⟩,(R u109 bk107.1.2.1.1.2.2 109),(zb 9 2 (by decide))⟩,⟨⟨(R Z401 u104 104),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1314,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z1314,Z1314⟩,bk45.1.2.2.1.1,(zb 37 1 (by decide))⟩,⟨⟨Z618,(zp false [20,57] [40] 1 0 (by decide)),Z618,Z618⟩,⟨(R u93 Z1501 93),(R (R (zp false [17,27,51] [] 0 0 (by decide)) u92 92) u116 116),(R u93 Z1501 93),(R u93 Z1501 93)⟩,bk113.1.2.1.1.2.1,(R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z984,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z984,Z984⟩,(zl 35 0 [33,39,43,51,3] (by decide)),(m.sepC 59 (by decide))⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1151,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z1151,Z1151⟩,bk43.1.2.2.2.1.2,(zb 14 4 (by decide))⟩,⟨⟨Z478,(R (zp false [5,51] [46] 0 1 (by decide)) u116 116),Z478,Z478⟩,⟨Z1340,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z1340,Z1340⟩,bk109.1.2.1.2.1,(zb 42 2 (by decide))⟩,⟨⟨Z724,(zp false [3,5,20] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u62 Z1538 62),(R (zp false [18,24,51] [] 0 0 (by decide)) u116 116),(R u62 Z1538 62),(R u62 Z1538 62)⟩,bk49.2.1.1.2.2.2,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u96 96),Z175,Z175⟩,⟨Z1001,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z1001,Z1001⟩,(R (zl 37 0 [36,39,33,45,53] (by decide)) u54 54),bk109.2.2.2.2.2.2⟩,⟨⟨Z335,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),Z335,Z335⟩,⟨(R Z1195 u88 88),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,bk107.2.1.1.1.2.2,(zb 22 3 (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1363,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z1363,Z1363⟩,bk109.2.1.2.2.2.2,(zb 51 5 (by decide))⟩,⟨⟨Z776,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u116 116),Z776,Z776⟩,⟨(R u93 Z1613 93),(zp false [20,29,33] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,(R u120 (R u119 (zu 54 1 [55,50,62] (by decide)) 119) 120),(zp true [7,19,37] [] 0 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
