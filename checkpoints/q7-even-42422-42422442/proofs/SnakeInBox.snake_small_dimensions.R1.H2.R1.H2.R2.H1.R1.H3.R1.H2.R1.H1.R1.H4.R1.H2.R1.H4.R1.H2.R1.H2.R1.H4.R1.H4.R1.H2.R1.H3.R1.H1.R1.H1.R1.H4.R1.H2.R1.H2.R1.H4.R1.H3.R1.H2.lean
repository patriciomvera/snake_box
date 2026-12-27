import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s22726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113254932701248) (lf 57349) (lf 57349)) (node (lf 1044931881915941000) (lf 1062965519663857672) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893214411) (lf 9002947946860493013028) (lf 13893214411) (lf 13893214411)) (lf 8255332403)) (node (node (lf 11342520453) (lf 102258876825628) (lf 11342520453) (lf 11342520453)) (node (lf 92484965266054652776169490) (lf 1062965521945559082) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448525) (lf 3440925)) (node (node (lf 936845489046913160) (lf 810740296198815784) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1107989974220062870) (lf 8707610875103090622472) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1728715) (lf 3424597)) (node (node (lf 10773132748219717271556) (lf 7379535397975390371892) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4362575921) (lf 8560226076996030562318) (lf 4362575921) (lf 4362575921)) (lf 15638257831) (lf 102265520603166))) (node (node (node (lf 1089541) (lf 113262784675918) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 950352989393338382) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 9003083055948826001446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023667)) (node (node (lf 13624270987) (lf 954875276826345500) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 1071972721737187378) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 102762974726248130400632852) (lf 3309863)) (node (node (lf 14295408787) (lf 7822257249148155150376) (lf 14295408787) (lf 14295408787)) (node (lf 67624059232307) (lf 8560226073697495678984) (lf 67624059232307) (lf 67624059232307)) (lf 12986944728738600517712) (lf 3162467)) (node (node (lf 8412526040113556504708) (lf 954862083492184116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 7674638249566820237332) (lf 117111478853765) (lf 117111478853765)) (lf 1049465172316979368) (lf 107214464712756))) (node (node (node (lf 11074117765) (lf 819747494782369820) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1044951121959649300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 8707746005082144538672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023663)) (node (node (lf 13758734477) (lf 116559775957022) (lf 13758734477) (lf 13758734477)) (node (lf 64325524299813) (lf 1071972722945146948) (lf 64325524299813) (lf 64325524299813)) (lf 581655) (lf 3211577)) (node (node (lf 1220745) (lf 954862088592457780) (lf 1220745) (lf 1220745)) (node (lf 855787295844155546) (lf 9002749775282748817420) (lf 855787295844155546) (lf 855787295844155546)) (lf 1892547) (lf 3424633)) (node (node (lf 57727112241189) (lf 927843783054721082) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 7010510435711887654948) (lf 15503843527) (lf 15503843527)) (lf 7315742797) (lf 900827139937992756))) (node (node (node (lf 11208351879) (lf 11543511068) (lf 11208351879) (lf 11208351879)) (node (lf 7449600043) (lf 950357389050527782) (lf 7449600043) (lf 7449600043)) (node (lf 936862535504150670) (lf 8707746011679214305340) (lf 936862535504150670) (lf 936862535504150670)) (lf 3211529)) (node (node (lf 14026924173) (lf 109955995140126) (lf 14026924173) (lf 14026924173)) (node (lf 1098977826827436180) (lf 7674485120582419595272) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 729173) (lf 3195205)) (node (node (lf 10478164998020038606860) (lf 112161729380416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 103916332548268) (lf 8781587004781436207116) (lf 103916332548268) (lf 103916332548268)) (lf 16443580645) (lf 100060054863900)) (node (node (lf 7046766601) (lf 113256140750912) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035271) (lf 6936777502612443775012) (lf 128107132035271) (lf 128107132035271)) (lf 131407344877774) (lf 107214866481210)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 950352989259120652) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 9002776811174164250662) (lf 13893197963) (lf 13893197963)) (lf 2007157)) (node (node (lf 1646729) (lf 954865381221548060) (lf 1646729) (lf 1646729)) (node (lf 102816619602099) (lf 950362887279837232) (lf 102816619602099) (lf 102816619602099)) (lf 1728595) (lf 3440927)) (node (node (lf 12013707411) (lf 810740298346299432) (lf 12013707411) (lf 12013707411)) (node (lf 532535) (lf 7231916385199915925512) (lf 532535) (lf 532535)) (lf 6510321749) (lf 3424599)) (node (node (lf 10773348927598900822020) (lf 837768493180338228) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 9003074035555431710734) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 109964249595934))) (node (node (node (lf 4630585349) (lf 11542970396) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 950363984509779982) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 9002947950159027896362) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943)) (node (node (lf 1155085) (lf 116554675683356) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 950373883201585212) (lf 3557187621) (lf 3557187621)) (lf 9003002018649834406084) (lf 3309867)) (node (node (lf 954862087049461892) (lf 927833887450071080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550600218) (lf 8707908112678497615880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1585320401457315920) (lf 3178861)) (node (node (lf 127005875314855) (lf 900819985864589366) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 7231925398996240449556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976939) (lf 107214867365946))) (node (node (node (lf 13221798021) (lf 918826688060915740) (lf 13221798021) (lf 13221798021)) (node (lf 3288686607) (lf 950350791846445092) (lf 3288686607) (lf 3288686607)) (node (lf 43435743043599) (lf 9002947953457562779696) (lf 43435743043599) (lf 43435743043599)) (lf 3162371)) (node (node (lf 2080497675) (lf 900818886352863262) (lf 2080497675) (lf 2080497675)) (node (lf 103915996995733) (lf 1071972723750453328) (lf 103915996995733) (lf 103915996995733)) (lf 1777863) (lf 3244349)) (node (node (lf 2080612379) (lf 900819992575541302) (lf 2080612379) (lf 2080612379)) (node (lf 35738222026805) (lf 7010555458514021908492) (lf 35738222026805) (lf 35738222026805)) (lf 1925283) (lf 3219847)) (node (node (lf 2751782921) (lf 7600977394952135344186) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 9002758795676143108132) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 98962489376803))) (node (node (node (lf 7305658333200028598407) (lf 900818886352863260) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449403407) (lf 950373881725190182) (lf 7449403407) (lf 7449403407)) (node (lf 1712209) (lf 8707908141265799938108) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 1450127) (lf 6442975262) (lf 1450127) (lf 1450127)) (node (lf 3691405351) (lf 6125057697579801018376) (lf 3691405351) (lf 3691405351)) (lf 14564368585) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 109962706288712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 6567779558648170446862) (lf 35738356244511) (lf 35738356244511)) (lf 15906676933) (lf 10939269148)) (node (node (lf 97318121824393) (lf 954876377143345230) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 8560090981101837107236) (lf 128106595131529) (lf 128106595131529)) (lf 7449944145) (lf 954870335869190202)))) (node (node (node (node (lf 1597573) (lf 954873085252239432) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 950367282910494732) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928551710789) (lf 8560081975002093977638) (lf 59928551710789) (lf 59928551710789)) (lf 16443662549)) (node (node (lf 2885787659) (lf 113254932676636) (lf 2885787659) (lf 2885787659)) (node (lf 133603213615283) (lf 1044951123838697520) (lf 133603213615283) (lf 133603213615283)) (lf 1990867) (lf 3195173)) (node (node (lf 1220629) (lf 7527091329569755938856) (lf 1220629) (lf 1220629)) (node (lf 532521) (lf 9002812823478508863496) (lf 532521) (lf 532521)) (lf 6241820701) (lf 3318163)) (node (node (lf 99517145063557) (lf 954862082686713908) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 9002749779680795328532) (lf 46734412161093) (lf 46734412161093)) (lf 860233) (lf 6442999838))) (node (node (node (lf 2483200005) (lf 4295213084) (lf 2483200005) (lf 2483200005)) (node (lf 130304812916909) (lf 950350790772703252) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 7231970450385677025328) (lf 114912724033677) (lf 114912724033677)) (lf 8255266875)) (node (node (lf 1207006482449645572) (lf 837761893560287262) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64324987412501) (lf 1098994320172548156) (lf 64324987412501) (lf 64324987412501)) (lf 9003002017000365523092) (lf 3162419)) (node (node (lf 3691241495) (lf 7822338313941447966760) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648939) (lf 6124985642184786214924) (lf 103916399648939) (lf 103916399648939)) (lf 942147) (lf 3285391)) (node (node (lf 1035927981128999074) (lf 100062001102902) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630279) (lf 9002857866071852417044) (lf 1630279) (lf 1630279)) (lf 7449960491) (lf 13087637568))) (node (node (node (lf 2617319431) (lf 98967589650460) (lf 2617319431) (lf 2617319431)) (node (lf 7449485351) (lf 950363985986175012) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929465358) (lf 9002893911361545863218) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3227907)) (node (node (lf 5301854223) (lf 100059853537310) (lf 5301854223) (lf 5301854223)) (node (lf 134702322573461) (lf 1099005866588143720) (lf 134702322573461) (lf 134702322573461)) (lf 2023635) (lf 3375425)) (node (node (lf 12550627467) (lf 100067101638710) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585720348) (lf 8707655913298387664908) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 7047258149) (lf 13086752803)) (node (node (lf 26940786647049) (lf 918844280247222336) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 6567833613938326896676) (lf 57729796874249) (lf 57729796874249)) (lf 15906480301) (lf 100066497396790))) (node (node (node (lf 9740205152082650513412) (lf 98962489376796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 1098994318696153126) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8781713136357328388164) (lf 53331750412361) (lf 53331750412361)) (lf 3293453)) (node (node (lf 11879424137) (lf 116554675683358) (lf 11879424137) (lf 11879424137)) (node (lf 105015642841255) (lf 7010501413119470108680) (lf 105015642841255) (lf 105015642841255)) (lf 761883) (lf 3490121)) (node (node (lf 319523) (lf 116559776055380) (lf 319523) (lf 319523)) (node (lf 4228341815) (lf 6936768483318561112078) (lf 4228341815) (lf 4228341815)) (lf 15369543845) (lf 113262784528412)) (node (node (lf 128104984289445) (lf 950340894362599432) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 8707709969688055742500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315726385) (lf 109955995164736)))) (node (node (node (node (lf 1204363) (lf 927853686511222860) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 1098994316951322636) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 8707709970787567370278) (lf 44535388872717) (lf 44535388872717)) (lf 16443416757)) (node (node (lf 11476770955) (lf 927851479636181020) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 950362887414054962) (lf 133603213598867) (lf 133603213598867)) (lf 51132995510293) (lf 3326245)) (node (node (lf 10182836931262867980292) (lf 837761893963087912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638710399019) (lf 8707709954294892953608) (lf 34638710399019) (lf 34638710399019)) (lf 1810637) (lf 3473761)) (node (node (lf 6641602578041397330052) (lf 7822338320538517733428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 6567806583544469602324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 128108608430249) (lf 107213658521640))) (node (node (node (lf 10000343173) (lf 116553869934620) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 950362885400789012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 8781496952580097933360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941725)) (node (node (lf 11610988683) (lf 100067101294622) (lf 11610988683) (lf 11610988683)) (node (lf 3557072917) (lf 1098994320306765886) (lf 3557072917) (lf 3557072917)) (lf 680007) (lf 3309875)) (node (node (lf 12282159251) (lf 98967589748788) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 6493992581253686394892) (lf 105015911211163) (lf 105015911211163)) (lf 1990885) (lf 3482023)) (node (node (lf 1384489) (lf 7822347328837284118582) (lf 1384489) (lf 1384489)) (node (lf 6912860231) (lf 8781713109969049321492) (lf 6912860231) (lf 6912860231)) (lf 16040943787) (lf 98960341893155))) (node (node (node (lf 9597689991) (lf 109962706092060) (lf 9597689991) (lf 9597689991)) (node (lf 4228210727) (lf 1071972720797663268) (lf 4228210727) (lf 4228210727)) (node (lf 131405532717255) (lf 9003083062545895768114) (lf 131405532717255) (lf 131405532717255)) (lf 3293443)) (node (node (lf 113259295359110) (lf 100062001020958) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702322458773) (lf 7674476113383164837896) (lf 134702322458773) (lf 134702322458773)) (lf 2023575) (lf 3506497)) (node (node (lf 51131384569869) (lf 927843789363068986) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665325) (lf 8707709956493916209164) (lf 103916399665325) (lf 103916399665325)) (lf 7852564549) (lf 107213658325020)) (node (node (lf 57727112224777) (lf 927853678659469376) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 7674638258362913259556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 909415) (lf 100066497658934))) (node (node (node (lf 11342520455) (lf 918834384642424860) (lf 11342520455) (lf 11342520455)) (node (lf 4362477609) (lf 950363986388828202) (lf 4362477609) (lf 4362477609)) (lf 5436448841) (lf 3227925)) (node (node (lf 1450121) (lf 94569274802216) (lf 1450121) (lf 1450121)) (node (lf 855784546461073558) (lf 6494001586253917896712) (lf 855784546461073558) (lf 855784546461073558)) (lf 104576584825608356753915930) (lf 3490127)) (node (node (lf 1368227) (lf 7600878312461798129716) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 9002812826777043746830) (lf 12819325111) (lf 12819325111)) (lf 7449927751) (lf 98966985670686)) (node (node (lf 1044931881915957412) (lf 936823494854443016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443753096) (lf 8707745998485074772004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1657385143260282928) (lf 112155286855744))))) (node (node (node (node (node (lf 90117) (lf 113262784528448) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1071972718918615048) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 8707908128071660404772) (lf 15772262603) (lf 15772262603)) (lf 16443662515)) (node (node (lf 11342520453) (lf 900822184887795740) (lf 11342520453) (lf 11342520453)) (node (lf 92487031319406406334308386) (lf 1071972721200316458) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 14027448521) (lf 3522845)) (node (node (lf 3422724115) (lf 7379508369780556333096) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7674611221371986198536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728667) (lf 3473749)) (node (node (lf 10773348927599102173218) (lf 7527109350565335220276) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1441187619047702576) (lf 8781587005880947834894) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040911047) (lf 107214866432030))) (node (node (node (lf 872488965) (lf 116559172075604) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 950356287928270862) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 9002812842170206535722) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880247)) (node (node (lf 11476885643) (lf 112156629106716) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1098994319501459506) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 134704738771141) (lf 3162411)) (node (node (lf 12147925125) (lf 837761896110571560) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115755) (lf 8707800026287440527368) (lf 34638576115755) (lf 34638576115755)) (lf 12986944728738600517712) (lf 3228003)) (node (node (lf 1368103) (lf 837769590544482358) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 8560081965106489327636) (lf 125907571875973) (lf 125907571875973)) (lf 128108541313192) (lf 100067102187574))) (node (node (node (lf 13221601413) (lf 837761893560287260) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1062965520469164052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 8560226095687728234544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023615)) (node (node (lf 112711552835717) (lf 819754091852234782) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325524299797) (lf 1098994320709419076) (lf 64325524299797) (lf 64325524299797)) (lf 974871) (lf 3277113)) (node (node (lf 1777813) (lf 98967590010932) (lf 1777813) (lf 1777813)) (node (lf 846779546229620890) (lf 8707610877302113878028) (lf 846779546229620890) (lf 846779546229620890)) (lf 1892515) (lf 3449251)) (node (node (lf 3288670247) (lf 954865381221597242) (lf 3288670247) (lf 3288670247)) (node (lf 13893165191) (lf 7674593222366639472676) (lf 13893165191) (lf 13893165191)) (lf 1639370194860933196) (lf 927848737702264884))) (node (node (node (lf 13355835527) (lf 819754091852234780) (lf 13355835527) (lf 13355835527)) (node (lf 7449436175) (lf 950362886608748582) (lf 7449436175) (lf 7449436175)) (node (lf 1071971074416656526) (lf 8560226102284798001212) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3227913)) (node (node (lf 1171593) (lf 112155286831134) (lf 1171593) (lf 1171593)) (node (lf 1098981675319459988) (lf 8707502788712033533960) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6510288969) (lf 3227973)) (node (node (lf 10478164998020038557708) (lf 113261241024576) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 8781713105571002810380) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 107214597963804)) (node (node (lf 97318121824421) (lf 116554675683392) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 7010564478907416199204) (lf 128107132035269) (lf 128107132035269)) (lf 7449976937) (lf 900827140340645946)))) (node (node (node (node (lf 1106053) (lf 13087014976) (lf 1106053) (lf 1106053)) (node (lf 129204227498123) (lf 950356287794053132) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772246155) (lf 7010555472807673069606) (lf 15772246155) (lf 15772246155)) (lf 7852679253)) (node (node (lf 13490266249) (lf 102261024309276) (lf 13490266249) (lf 13490266249)) (node (lf 100617462112403) (lf 950363986791481392) (lf 100617462112403) (lf 100617462112403)) (lf 696403) (lf 3473695)) (node (node (lf 12013723795) (lf 6863008542915004121128) (lf 12013723795) (lf 12013723795)) (node (lf 450601) (lf 7674638242969750470664) (lf 450601) (lf 450601)) (lf 6510321741) (lf 3359067)) (node (node (lf 99517413531813) (lf 900818886352961588) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 6493992585651732906004) (lf 1630403) (lf 1630403)) (lf 9076870068535266164902) (lf 113262784528414))) (node (node (node (lf 1409392645) (lf 98959536406556) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1044951121556996110) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 7674647272159237783600) (lf 130305886871749) (lf 130305886871749)) (lf 958569)) (node (node (lf 42333143932939) (lf 94569274605598) (lf 42333143932939) (lf 42333143932939)) (node (lf 3557187605) (lf 1044951124644003900) (lf 3557187605) (lf 3557187605)) (lf 8117540287063797563540) (lf 3326251)) (node (node (lf 1237015) (lf 954855485616947240) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 8781695088973470040072) (lf 105016045559987) (lf 105016045559987)) (lf 827459) (lf 3244397)) (node (node (lf 127004935774343) (lf 918834384642506806) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 8707664924895688933396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8255283307) (lf 11543248931))) (node (node (node (lf 7231862348606289805445) (lf 927833887449874460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485355) (lf 950352990869733412) (lf 7449485355) (lf 7449485355)) (node (lf 61028197523471) (lf 8781713125362212110384) (lf 61028197523471) (lf 61028197523471)) (lf 3187075)) (node (node (lf 43432789794827) (lf 954862082686615582) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702859460787) (lf 1098994321514725456) (lf 134702859460787) (lf 134702859460787)) (lf 2023641) (lf 3277117)) (node (node (lf 3959660571) (lf 918834391085056054) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 7231916387398939181068) (lf 35738222026781) (lf 35738222026781)) (lf 8929278100447367282850) (lf 3244411)) (node (node (lf 7046766631) (lf 7822338323837052616762) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874309) (lf 6567806592340562624548) (lf 57729796874309) (lf 57729796874309)) (lf 15906676941) (lf 98962489499700))) (node (node (node (lf 1122313) (lf 918833285130780700) (lf 1122313) (lf 1122313)) (node (lf 7449600015) (lf 1044951123167608870) (lf 7449600015) (lf 7449600015)) (node (lf 44535523156041) (lf 8781695117560772362300) (lf 44535523156041) (lf 44535523156041)) (lf 3195149)) (node (node (lf 1712271) (lf 109957605818398) (lf 1712271) (lf 1712271)) (node (lf 7986405427) (lf 6493992579054663139336) (lf 7986405427) (lf 7986405427)) (lf 1777877) (lf 3408201)) (node (node (lf 10551960982613777367054) (lf 927853684967718988) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 8707601871202370748430) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 13086752796)) (node (node (lf 128104984289447) (lf 116009886015530) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668971721) (lf 8707664933691781955620) (lf 128107668971721) (lf 128107668971721)) (lf 7449944113) (lf 107214866743354)))) (node (node (node (node (lf 1138823) (lf 109957605818403) (lf 1138823) (lf 1138823)) (node (lf 8633913990596238000266) (lf 1044951121422778380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 8707655927592038826022) (lf 42336231399437) (lf 42336231399437)) (lf 16443662517)) (node (node (lf 2885804043) (lf 116553870213148) (lf 2885804043) (lf 2885804043)) (node (lf 102816619585683) (lf 1062965522348212272) (lf 102816619585683) (lf 102816619585683)) (lf 1728659) (lf 3227941)) (node (node (lf 46731190509587) (lf 7600878305864728363048) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405158271735988264) (lf 7231970428395444469768) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 6241755165) (lf 3375457)) (node (node (lf 125906229469349) (lf 98962489475124) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734143692805) (lf 6272640663966070390804) (lf 46734143692805) (lf 46734143692805)) (lf 860201) (lf 13087014942))) (node (node (node (lf 4630683653) (lf 109955994861596) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 950352989795991572) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 7674692308155511570480) (lf 121510062301325) (lf 121510062301325)) (lf 1702428286762434618)) (node (node (lf 1207006483456303114) (lf 92363272028190) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 4094074917) (lf 950373883335802942) (lf 4094074917) (lf 4094074917)) (lf 729159) (lf 3195187)) (node (node (lf 1237139) (lf 954855486422417448) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 6567707499954620760076) (lf 103916399648923) (lf 103916399648923)) (lf 106994141370981130044981282) (lf 3375473)) (node (node (lf 1035920284480454790) (lf 900819987475267638) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 9002893894868871446548) (lf 5302198343) (lf 5302198343)) (lf 16040960235) (lf 112161730093132))) (node (node (node (lf 1543626759) (lf 100067101294620) (lf 1543626759) (lf 1543626759)) (node (lf 4228259855) (lf 950373881590972452) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929432590) (lf 9002947954557074407474) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3252619)) (node (node (lf 9961593097067773902854) (lf 918834384642424862) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103915996881045) (lf 1071986467847127148) (lf 103915996881045) (lf 103915996881045)) (lf 1728663) (lf 3408193)) (node (node (lf 102264984453258) (lf 102266124632122) (lf 102264984453258) (lf 102264984453258)) (node (lf 1423172670715281460) (lf 8781442889593360089100) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 7852630117) (lf 10938990620)) (node (node (lf 57727649128485) (lf 927851479636181056) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 6936768495413189017636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1067481769849749676) (lf 107214598045750))) (node (node (node (lf 1188989886728839174) (lf 837769590141796380) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4362477609) (lf 950356289807319082) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 8781695128555888640080) (lf 5436465225) (lf 5436465225)) (lf 3326221)) (node (node (lf 1450125) (lf 810742502201393192) (lf 1450125) (lf 1450125)) (node (lf 105015642841239) (lf 7674584199774221926408) (lf 105015642841239) (lf 105015642841239)) (lf 1007691) (lf 3391821)) (node (node (lf 352291) (lf 819754092523339828) (lf 352291) (lf 352291)) (node (lf 34638576148511) (lf 7231916388498450808846) (lf 34638576148511) (lf 34638576148511)) (lf 9003074085041038983332) (lf 116559171977244)) (node (node (lf 128104447385737) (lf 950350789967396872) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 9002857874867945439268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315529777) (lf 109964249595968)))) (node (node (node (node (lf 1597579) (lf 112156629106723) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 950340894765252622) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 8707745999584586399782) (lf 59928820162573) (lf 59928820162573)) (lf 1103514964915290292)) (node (node (lf 13624254603) (lf 954873077803057180) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 950363986925699122) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 64327135043605) (lf 3162407)) (node (node (lf 10182981059645083369476) (lf 7379535391378320605224) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67624193466427) (lf 7674701293364533772296) (lf 67624193466427) (lf 67624193466427)) (lf 794719) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 918833286473154612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 9002776801278559600660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108474212521) (lf 927848736896958504))) (node (node (node (lf 11074084997) (lf 6442696732) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 950363984912433172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 7231979457584931782704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941693)) (node (node (lf 13758472331) (lf 102266124582942) (lf 13758472331) (lf 13758472331)) (node (lf 7852171301) (lf 950373883738456132) (lf 7852171301) (lf 7852171301)) (lf 679959) (lf 3359031)) (node (node (lf 12282159239) (lf 900818893063913524) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 6567779557548658819084) (lf 102816351084699) (lf 102816351084699)) (lf 1876163) (lf 3506545)) (node (node (lf 26940786663461) (lf 954863183003811894) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 9003074038853966594068) (lf 13893181639) (lf 13893181639)) (lf 15772246187) (lf 98966985769012))) (node (node (node (lf 11208302727) (lf 112161729380380) (lf 11208302727) (lf 11208302727)) (node (lf 2886000655) (lf 1098994318561935396) (lf 2886000655) (lf 2886000655)) (node (lf 113813078204559) (lf 8707718990081450033212) (lf 113813078204559) (lf 113813078204559)) (lf 3350935)) (node (node (lf 9597722761) (lf 102258876825630) (lf 9597722761) (lf 9597722761)) (node (lf 846776247694688404) (lf 8559919828922833928200) (lf 846776247694688404) (lf 846776247694688404)) (lf 1108004269683425430) (lf 3522881)) (node (node (lf 10478020865789331144716) (lf 954865387127341114) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685107381) (lf 8560172032700990390284) (lf 12685107381) (lf 12685107381)) (lf 7852564517) (lf 98966985670684)) (node (node (lf 3288670217) (lf 954875276826345536) (lf 3288670217) (lf 3288670217)) (node (lf 114912455614661) (lf 8560081973902582349860) (lf 114912455614661) (lf 114912455614661)) (lf 909391) (lf 100062001127478))) (node (node (node (lf 13490004103) (lf 927841584031383580) (lf 13490004103) (lf 13490004103)) (node (lf 11879686313) (lf 950367284923760682) (lf 11879686313) (lf 11879686313)) (lf 6510223437) (lf 3277077)) (node (node (lf 1712265) (lf 918828893258481704) (lf 1712265) (lf 1712265)) (node (lf 1107989974220161190) (lf 7010510420318724866056) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1810643) (lf 3539279)) (node (node (lf 1400995) (lf 7822239241346715402292) (lf 1400995) (lf 1400995)) (node (lf 12819316918) (lf 8560136005003482988558) (lf 12819316918) (lf 12819316918)) (lf 16040927463) (lf 107214463729694)) (node (node (lf 8560081976655523119240) (lf 950373879711924232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 8560226089090658467876) (lf 1663051) (lf 1663051)) (lf 1657385142991847472) (lf 112163272884288))))) (node (node (node (node (node (lf 90119) (lf 116559171977280) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 950340894631034892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 8781713118765142343716) (lf 13758980235) (lf 13758980235)) (lf 16577880243)) (node (node (lf 13490004101) (lf 918836583665713180) (lf 13490004101) (lf 13490004101)) (node (lf 92487031301390908245950482) (lf 1098994318964588586) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14027432137) (lf 3359007)) (node (node (lf 10134659219) (lf 7600869298665473605672) (lf 10134659219) (lf 10134659219)) (node (lf 450613) (lf 6936768480020026228744) (lf 450613) (lf 450613)) (lf 1663131) (lf 3539285)) (node (node (lf 10773348921001831055364) (lf 7600896326860307644468) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1597507) (lf 9002947934765865107470) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 10939269150))) (node (node (node (lf 1409359877) (lf 116561319559252) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 950357387439915022) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 8560136020396645777450) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023655)) (node (node (lf 13624500363) (lf 954876376337989660) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 950363987596787772) (lf 1482805) (lf 1482805)) (lf 134705007206549) (lf 3244331)) (node (node (lf 14295408773) (lf 900812289283194920) (lf 14295408773) (lf 14295408773)) (node (lf 94902964506261946789871642) (lf 8781587002582412951560) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1585320401457348696) (lf 3309923)) (node (node (lf 88859811120682653817520134) (lf 7527109351664846848054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 9002803822876323872788) (lf 125908377247941) (lf 125908377247941)) (lf 128108407095464) (lf 100067101401142))) (node (node (node (lf 11074183301) (lf 92363272028188) (lf 11074183301) (lf 11074183301)) (node (lf 3288686631) (lf 1071972719723921428) (lf 3288686631) (lf 3288686631)) (node (lf 1695823) (lf 8707800048277673082928) (lf 1695823) (lf 1695823)) (lf 1958079)) (node (node (lf 918828891447050372) (lf 837768490630152222) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1044951125986181200) (lf 64324987297813) (lf 64324987297813)) (lf 103367511432038938879508502) (lf 3359035)) (node (node (lf 14563844233) (lf 837769597792239670) (lf 14563844233) (lf 14563844233)) (node (lf 855786745484361882) (lf 9002758782482003574796) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990891) (lf 3506553)) (node (node (lf 26940786663433) (lf 102261024358458) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 8560036937906308562980) (lf 15503777927) (lf 15503777927)) (lf 15906726093) (lf 954862087988478004))) (node (node (node (lf 11208417415) (lf 837768490630152220) (lf 11208417415) (lf 11208417415)) (node (lf 4228177935) (lf 950363986120392742) (lf 4228177935) (lf 4228177935)) (node (lf 1071971074416623758) (lf 8707800054874742849596) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293449)) (node (node (lf 11879440521) (lf 113254932676638) (lf 11879440521) (lf 11879440521)) (node (lf 1499191) (lf 7674512142180183867400) (lf 1499191) (lf 1499191)) (lf 794713) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 116559775957056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 8707529813608332689422) (lf 35738356244535) (lf 35738356244535)) (lf 15638241445) (lf 102265520603164)) (node (node (lf 92919941079177) (lf 954873078608461896) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 7231925407792333471780) (lf 114912455598217) (lf 114912455598217)) (lf 7449976913) (lf 927848738104918074)))) (node (node (node (node (lf 1138821) (lf 918844288233209928) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 950357387305697292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634004080183119200394) (lf 7231916401692590342182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852564565)) (node (node (lf 1138699) (lf 109955995140124) (lf 1138699) (lf 1138699)) (node (lf 133602945179827) (lf 950367285326413872) (lf 133602945179827) (lf 133602945179827)) (lf 1745107) (lf 3490079)) (node (node (lf 12013756563) (lf 819747495453573160) (lf 12013756563) (lf 12013756563)) (node (lf 532533) (lf 8560081958509419560968) (lf 532533) (lf 532533)) (lf 6510321693) (lf 3391835)) (node (node (lf 95119098552453) (lf 918833285130879028) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 6567779561946705330196) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 6442737694))) (node (node (node (lf 2483134469) (lf 100059182252060) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1071972719321268238) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 9002812845468741419056) (lf 112713566560397) (lf 112713566560397)) (lf 1693418338862825560)) (node (node (lf 42333143932933) (lf 810740295393411102) (lf 42333143932933) (lf 42333143932933)) (node (lf 7852171315) (lf 1062965523153518652) (lf 7852171315) (lf 7852171315)) (lf 9003002018649834406036) (lf 3359023)) (node (node (lf 2080563219) (lf 92365419708456) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559979) (lf 8781713103371979554824) (lf 105016045559979) (lf 105016045559979)) (lf 942187) (lf 3309933)) (node (node (lf 127005875298439) (lf 927841584031465526) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 9002812830075578630164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742795) (lf 11544059968))) (node (node (node (lf 1105927) (lf 954855485616750620) (lf 1105927) (lf 1105927)) (node (lf 4228259879) (lf 950357388916310052) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929465414) (lf 9002857882564526833714) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3195139)) (node (node (lf 2080497671) (lf 98962489376798) (lf 2080497671) (lf 2080497671)) (node (lf 99517816152213) (lf 1062977069569114216) (lf 99517816152213) (lf 99517816152213)) (lf 1777815) (lf 3309885)) (node (node (lf 3959676955) (lf 927841590339813430) (lf 3959676955) (lf 3959676955)) (node (lf 33539064504349) (lf 7674638245168773726220) (lf 33539064504349) (lf 33539064504349)) (lf 1876069) (lf 3416479)) (node (node (lf 57727112241161) (lf 7822347331036307374138) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 7674611236765148987428) (lf 44535120437257) (lf 44535120437257)) (lf 15906676909) (lf 107214464090164))) (node (node (node (lf 1188972292462395396) (lf 927840484519739420) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142328850567661961254) (lf 1062965521677123622) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 53331750412365) (lf 8781713131959281877052) (lf 53331750412365) (lf 53331750412365)) (lf 3244301)) (node (node (lf 14027202703) (lf 112156629106718) (lf 14027202703) (lf 14027202703)) (node (lf 4228309031) (lf 6567779555349635563528) (lf 4228309031) (lf 4228309031)) (lf 1777865) (lf 3424585)) (node (node (lf 86441664369572064459407374) (lf 954875282731991116) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356211743) (lf 7674593210272011567118) (lf 35738356211743) (lf 35738356211743)) (lf 16443547845) (lf 109964249595932)) (node (node (lf 128104447402121) (lf 116010288668720) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 8781451909986754379812) (lf 128107132035209) (lf 128107132035209)) (lf 7449747505) (lf 109955995140131)))) (node (node (node (node (lf 1204359) (lf 109957605818435) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 1062965519932293132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 9002812839971183280166) (lf 59928551710733) (lf 59928551710733)) (lf 16443547861)) (node (node (lf 9597722763) (lf 6442975260) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 1071972721602969648) (lf 133603213631667) (lf 133603213631667)) (lf 1744981) (lf 3260709)) (node (node (lf 46731190509573) (lf 7822239234749645635624) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 7674692286165279014920) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3408225)) (node (node (lf 99517413499013) (lf 7822320306140008218676) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 6567788569145960087572) (lf 55531042086981) (lf 55531042086981)) (lf 7047028777) (lf 94569275613224))) (node (node (node (lf 4630814725) (lf 112155286552604) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 950356288330924052) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 8560136023695180660784) (lf 130306960629957) (lf 130306960629957)) (lf 2007277)) (node (node (lf 9887797112474035109892) (lf 92365419511838) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094074901) (lf 1062965523287736382) (lf 4094074901) (lf 4094074901)) (lf 974937) (lf 3227955)) (node (node (lf 1237127) (lf 819754099771097140) (lf 1237127) (lf 1237127)) (node (lf 105015911276715) (lf 7231790286609372577804) (lf 105015911276715) (lf 105015911276715)) (lf 1892581) (lf 3408241)) (node (node (lf 8486322021408760414342) (lf 7822338321638029361206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912811079) (lf 9002947938064399990804) (lf 6912811079) (lf 6912811079)) (lf 15906726059) (lf 113262785298510))) (node (node (node (lf 2617368583) (lf 102266124582940) (lf 2617368583) (lf 2617368583)) (node (lf 7449600049) (lf 1044951123033391140) (lf 7449600049) (lf 7449600049)) (node (lf 131405666967751) (lf 9003056040948131495986) (lf 131405666967751) (lf 131405666967751)) (lf 3260675)) (node (node (lf 13892706443) (lf 927841584031383582) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460773) (lf 1099009165123027054) (lf 134702859460773) (lf 134702859460773)) (lf 2023623) (lf 3440961)) (node (node (lf 33537051025429) (lf 900822191598796858) (lf 33537051025429) (lf 33537051025429)) (node (lf 1423171021246464028) (lf 9002803818478277361676) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 7315693637) (lf 13086474268)) (node (node (lf 2751766537) (lf 954873077803057216) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527523827993837576) (lf 7010555471708161441828) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1957999) (lf 927848737836482614))) (node (node (node (lf 1188989886728839172) (lf 100059853537308) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 401449) (lf 950357389318963242) (lf 401449) (lf 401449)) (node (lf 6510223439) (lf 9003083094431732973676) (lf 6510223439) (lf 6510223439)) (lf 3162383)) (node (node (lf 1712269) (lf 819749701456150568) (lf 1712269) (lf 1712269)) (node (lf 135802505322675) (lf 8560027915313891016712) (lf 135802505322675) (lf 135802505322675)) (lf 614427) (lf 3359055)) (node (node (lf 417827) (lf 7379517383576880857140) (lf 417827) (lf 417827)) (node (lf 4228341791) (lf 7674638246268285353998) (lf 4228341791) (lf 4228341791)) (lf 1892455) (lf 116561319460892)) (node (node (lf 128104984289417) (lf 950352988990685192) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 7674728330355460833316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047094321) (lf 112155286831139)))) (node (node (node (node (lf 1597587) (lf 112156629106755) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 950349690858405902) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 8560226090190170095654) (lf 59928551661581) (lf 59928551661581)) (lf 2023543)) (node (node (lf 10403045515) (lf 109957605818396) (lf 10403045515) (lf 10403045515)) (node (lf 8929061901273753084066) (lf 950367285460631602) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 102762974726248130400632900) (lf 3211559)) (node (node (lf 83418980840616371454885892) (lf 7527109343968265453608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 7674728314962298044424) (lf 33539064487979) (lf 33539064487979)) (lf 778319) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 7822347327737772490804) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 6567833605142233874452) (lf 117111747322053) (lf 117111747322053)) (lf 128108541542600) (lf 92365419511843))) (node (node (node (lf 13221568645) (lf 94569274605596) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 950367283447365652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 7674728336952530599984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1810621)) (node (node (lf 11610988677) (lf 11543248926) (lf 11610988677) (lf 11610988677)) (node (lf 7852171285) (lf 1044951125180874820) (lf 7852171285) (lf 7852171285)) (lf 778311) (lf 3424567)) (node (node (lf 1237141) (lf 918833291573428276) (lf 1237141) (lf 1237141)) (node (lf 855787295844221098) (lf 8560027917512914272268) (lf 855787295844221098) (lf 855787295844221098)) (lf 1925351) (lf 3252619)) (node (node (lf 2751782949) (lf 900822184887844922) (lf 2751782949) (lf 2751782949)) (node (lf 15503794375) (lf 6494001601647080685604) (lf 15503794375) (lf 15503794375)) (lf 1071986469458493610) (lf 98960543318068))) (node (node (node (lf 13355786375) (lf 113261241024540) (lf 13355786375) (lf 13355786375)) (node (lf 7449436199) (lf 950352991003951142) (lf 7449436199) (lf 7449436199)) (node (lf 131405532684431) (lf 7674728343549600366652) (lf 131405532684431) (lf 131405532684431)) (lf 3514795)) (node (node (lf 1171597) (lf 954865381221548062) (lf 1171597) (lf 1171597)) (node (lf 1098981675319574692) (lf 8707493781512778776584) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6510288981) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 102266124894266) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107373) (lf 8707745985290935238668) (lf 12685107373) (lf 12685107373)) (lf 6778560549) (lf 107214463729692)) (node (node (lf 7046832169) (lf 112156629106752) (lf 7046832169) (lf 7046832169)) (node (lf 128106595147973) (lf 8707655926492527198244) (lf 128106595147973) (lf 128106595147973)) (lf 16040943823) (lf 107214598307894))) (node (node (node (lf 11342520455) (lf 954863182198259740) (lf 11342520455) (lf 11342520455)) (node (lf 11879678120) (lf 950373881993625642) (lf 11879678120) (lf 11879678120)) (lf 6510223433) (lf 3375389)) (node (node (lf 14027202697) (lf 94569275064360) (lf 14027202697) (lf 14027202697)) (node (lf 1107989974220161174) (lf 7674593206973476683784) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1810635) (lf 3375445)) (node (node (lf 1466531) (lf 819754094670823476) (lf 1466531) (lf 1466531)) (node (lf 4362592317) (lf 8707709957593427836942) (lf 4362592317) (lf 4362592317)) (lf 16577798375) (lf 100066497314846)) (node (node (lf 1044928033423917192) (lf 936823495659749384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 8707800041680603316260) (lf 5302231115) (lf 5302231115)) (lf 1657384043480219696) (lf 113254932676643))))) (node (node (node (node (node (lf 155659) (lf 116561319460928) (lf 155659) (lf 155659)) (node (lf 102815948431499) (lf 950350790235832332) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 9003083054849314373668) (lf 15772278987) (lf 15772278987)) (lf 1108019665060905138)) (node (node (lf 1384585) (lf 927843783054671900) (lf 1384585) (lf 1384585)) (node (lf 92487031319405306755432466) (lf 950357389721616432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 114912791199944) (lf 3408159)) (node (node (lf 10403094675) (lf 7822230227550390878248) (lf 10403094675) (lf 10403094675)) (node (lf 4362526761) (lf 7010555456314998652936) (lf 4362526761) (lf 4362526761)) (lf 120960373571738) (lf 3359063)) (node (node (lf 88255274414891845003001860) (lf 7822257255745224917044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8781713106670514438158) (lf 565315) (lf 565315)) (lf 16577781927) (lf 13086752798))) (node (node (node (lf 2483101701) (lf 92361661333532) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 950362884998135822) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 8707709972986590625834) (lf 114912724082885) (lf 114912724082885)) (lf 2023607)) (node (node (lf 7453250302387237781643) (lf 113256140750876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094074931) (lf 950367286131720252) (lf 4094074931) (lf 4094074931)) (lf 134704470204565) (lf 3260715)) (node (node (lf 14295670933) (lf 918826688061112360) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558541550665770) (lf 9002947931467330224136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1585320401457348688) (lf 3342691)) (node (node (lf 100616656707719) (lf 837769592691966006) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 6936777493816350752788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925227) (lf 107214598930486))) (node (node (node (lf 13221666949) (lf 900812289282998300) (lf 13221666949) (lf 13221666949)) (node (lf 4228259883) (lf 1098994317488193556) (lf 4228259883) (lf 4228259883)) (node (lf 61028197556295) (lf 8781587024572645507120) (lf 61028197556295) (lf 61028197556295)) (lf 16510730430)) (node (node (lf 1171471) (lf 98960341893150) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 1062965524495695952) (lf 103915996995749) (lf 103915996995749)) (lf 1777875) (lf 3178813)) (node (node (lf 118757323341960) (lf 100067101376566) (lf 118757323341960) (lf 118757323341960)) (node (lf 1548349) (lf 6936768482219049484300) (lf 1548349) (lf 1548349)) (lf 1925315) (lf 3187075)) (node (node (lf 57727649128487) (lf 7527172404258653405242) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 8707610890496253411364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726061) (lf 954870335466537012))) (node (node (node (lf 13356032135) (lf 98960341893148) (lf 13356032135) (lf 13356032135)) (node (lf 7449600039) (lf 950367284655325222) (lf 7449600039) (lf 7449600039)) (node (lf 1071970524325265550) (lf 8781587031169715273788) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3326217)) (node (node (lf 14026924169) (lf 116553870213150) (lf 14026924169) (lf 14026924169)) (node (lf 4228309043) (lf 9002677715489687502856) (lf 4228309043) (lf 4228309043)) (lf 729161) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 11543511104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592315) (lf 6493992582353198022670) (lf 4362592315) (lf 4362592315)) (lf 16443613413) (lf 107214866432028)) (node (node (lf 128104447402149) (lf 954875277631717452) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 7674647265562168016932) (lf 128107668906181) (lf 128107668906181)) (lf 7449976881) (lf 954865386523361338)))) (node (node (node (node (lf 1204357) (lf 927851487487967304) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 950362884863918092) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 7674638259462424887334) (lf 1679437) (lf 1679437)) (lf 7852433461)) (node (node (lf 1006739467) (lf 112155286831132) (lf 1006739467) (lf 1006739467)) (node (lf 102816485367955) (lf 950373882396278832) (lf 102816485367955) (lf 102816485367955)) (lf 1728707) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 7379517376979811090472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434217) (lf 7674647250169005228040) (lf 434217) (lf 434217)) (lf 6241820749) (lf 3440987)) (node (node (lf 125905692598437) (lf 927840484519837748) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 6936714443421567451156) (lf 1613893) (lf 1613893)) (lf 860263) (lf 10939531294))) (node (node (node (lf 4630618117) (lf 102258473943068) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 950349691261059092) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 7010609521500759752752) (lf 130306155323589) (lf 130306155323589)) (lf 8255332411)) (node (node (lf 1206980094170578948) (lf 819747494782369822) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538661834773) (lf 1071972722408276028) (lf 33538661834773) (lf 33538661834773)) (lf 9002984002601856041108) (lf 3522863)) (node (node (lf 2080563207) (lf 900812290893873192) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559963) (lf 6493893502061884063756) (lf 105016045559963) (lf 105016045559963)) (lf 876611) (lf 3342701)) (node (node (lf 819747502366670982) (lf 954863182198341686) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670172895966150788) (lf 8707709960891962720276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742763) (lf 11543273536))) (node (node (node (lf 1006706695) (lf 92365419511836) (lf 1006706695) (lf 1006706695)) (node (lf 3288653839) (lf 950362886474530852) (lf 3288653839) (lf 3288653839)) (node (lf 100948774286038799349235726) (lf 9002866889763781591090) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3219847)) (node (node (lf 5301723143) (lf 837769590141796382) (lf 5301723143) (lf 5301723143)) (node (lf 134702322573477) (lf 1071984268823871592) (lf 134702322573477) (lf 134702322573477)) (lf 1728711) (lf 3350935)) (node (node (lf 12550627475) (lf 954863188104085558) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 8560081960708442816524) (lf 35738221977629) (lf 35738221977629)) (lf 7047258181) (lf 3383707)) (node (node (lf 3288670245) (lf 954865382027067450) (lf 3288670245) (lf 3288670245)) (node (lf 57729259970569) (lf 9002776810074652622884) (lf 57729259970569) (lf 57729259970569)) (lf 130307497500845) (lf 878304194132918326))) (node (node (node (lf 9740205152082650513412) (lf 954862082686615580) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567661928462) (lf 1071972720931880998) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5436465229) (lf 9003074060844199149628) (lf 5436465229) (lf 5436465229)) (lf 3260685)) (node (node (lf 1155209) (lf 113256140750878) (lf 1155209) (lf 1155209)) (node (lf 93696104730988573316399126) (lf 6936714436824497684488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 761931) (lf 3457353)) (node (node (lf 303139) (lf 113261241172046) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 7674611224670521081870) (lf 4362592287) (lf 4362592287)) (lf 16443547813) (lf 112161125400604)) (node (node (lf 97318121808009) (lf 950337595827666952) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 9002812838871671652388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315726417) (lf 109962102112320)))) (node (node (node (node (lf 1597575) (lf 109964249792584) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1071972719187050508) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 8560136018197622521894) (lf 59928820162629) (lf 59928820162629)) (lf 16443547829)) (node (node (lf 10403029131) (lf 918844280247222300) (lf 10403029131) (lf 10403029131)) (node (lf 133602945163411) (lf 1098994319367241776) (lf 133602945163411) (lf 133602945163411)) (lf 48933972254741) (lf 3309861)) (node (node (lf 46732801187861) (lf 819747497601056808) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399027) (lf 8560136001704948105224) (lf 34638710399027) (lf 34638710399027)) (lf 1810645) (lf 3440993)) (node (node (lf 125906229502117) (lf 900818887963639860) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 8781397857995132813332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047028777) (lf 92369916002344))) (node (node (node (lf 9463472261) (lf 113254932398108) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 950357387842568212) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8707709976285125509168) (lf 130305886822541) (lf 130305886822541)) (lf 2007229)) (node (node (lf 1207006483456303108) (lf 98967589650462) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 7852236853) (lf 1071972722542493758) (lf 7852236853) (lf 7852236853)) (lf 729111) (lf 3277107)) (node (node (lf 1499287) (lf 837768498280611892) (lf 1499287) (lf 1499287)) (node (lf 105015911276699) (lf 9002677717688710758412) (lf 105015911276699) (lf 105015911276699)) (lf 1925349) (lf 3457393)) (node (node (lf 1035927981061849222) (lf 918834385984782390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528711) (lf 9003056024455457079316) (lf 4899528711) (lf 4899528711)) (lf 16040943819) (lf 878301994975412276))) (node (node (node (lf 4764852231) (lf 11543248924) (lf 4764852231) (lf 4764852231)) (node (lf 7449485327) (lf 1062965521542905892) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967695) (lf 9003074055346641010738) (lf 131405666967695) (lf 131405666967695)) (lf 3285391)) (node (node (lf 13892706439) (lf 954863182198259742) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460757) (lf 6493884492663606050824) (lf 134702859460757) (lf 134702859460757)) (lf 1630359) (lf 3473729)) (node (node (lf 33537050976269) (lf 918836590108311610) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423172670715232284) (lf 9002812825677532119052) (lf 1423172670715232284) (lf 1423172670715232284)) (lf 7315693605) (lf 92369915805724)) (node (node (lf 7046766629) (lf 109957605818432) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877768) (lf 7231916400593078714404) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 909419) (lf 100062001020963))) (node (node (node (lf 1122439) (lf 900819985864507420) (lf 1122439) (lf 1122439)) (node (lf 532529) (lf 950362886877184042) (lf 532529) (lf 532529)) (lf 53331750395977) (lf 3178773)) (node (node (lf 14027202701) (lf 837764099965665320) (lf 14027202701) (lf 14027202701)) (node (lf 135801968418983) (lf 8707601867903835865096) (lf 135801968418983) (lf 135801968418983)) (lf 1007643) (lf 3457359)) (node (node (lf 1351843) (lf 7527091336166825705524) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 8560081961807954444302) (lf 4228309023) (lf 4228309023)) (lf 7047274535) (lf 13087014940)) (node (node (lf 792726454291169416) (lf 950357387037261832) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262142083443769480) (lf 8560172045895129923620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1657385143260479568) (lf 112161125400640)))) (node (node (node (node (lf 7158066364012550996100) (lf 954876383787122766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 950350790370050062) (lf 103915460059301) (lf 103915460059301)) (node (lf 59929625468941) (lf 8781587019075087368230) (lf 59929625468941) (lf 59929625468941)) (lf 974903)) (node (node (lf 11476787339) (lf 927853678659469340) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1062965522482430002) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 102762089264516544363790356) (lf 3227943)) (node (node (lf 12147925139) (lf 7600896320263237877800) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487963) (lf 8707745983091911983112) (lf 33539064487963) (lf 33539064487963)) (lf 778271) (lf 3539297)) (node (node (lf 8412526037914533249156) (lf 927840485727911988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 7010555462912068419604) (lf 125908377215173) (lf 125908377215173)) (lf 128108541542568) (lf 92365419733032))) (node (node (node (lf 10000375941) (lf 810740295393411100) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 950373880517230612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 8560172052492199690288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134156258083004)) (node (node (lf 13758472325) (lf 112161729380382) (lf 13758472325) (lf 13758472325)) (node (lf 33538661720085) (lf 1062965523690389572) (lf 33538661720085) (lf 33538661720085)) (lf 974919) (lf 3178809)) (node (node (lf 10134659209) (lf 927840490828185652) (lf 10134659209) (lf 10134659209)) (node (lf 855787295844221082) (lf 8707601870102859120652) (lf 855787295844221082) (lf 855787295844221082)) (lf 1990887) (lf 3408249)) (node (node (lf 22542605918217) (lf 918836583665762362) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 6567788577942053109796) (lf 13490512007) (lf 13490512007)) (lf 1941613) (lf 107214463828020))) (node (node (node (lf 10134610055) (lf 116559775957020) (lf 10134610055) (lf 10134610055)) (node (lf 4228210703) (lf 950356289538883622) (lf 4228210703) (lf 4228210703)) (node (lf 1071971074416656582) (lf 8560172059089269456956) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178761)) (node (node (lf 11879440525) (lf 102261024309278) (lf 11879440525) (lf 11879440525)) (node (lf 1098981675319574676) (lf 6493893499862860808200) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 5973385289) (lf 3178821)) (node (node (lf 10478164998020038606868) (lf 109962706092096) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 8560226075896518934540) (lf 12685058221) (lf 12685058221)) (lf 15906709733) (lf 100066497314844)) (node (node (lf 57727649128457) (lf 954876376337989696) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 9002803831672416895012) (lf 110514274869385) (lf 110514274869385)) (lf 16040911055) (lf 102265520652346))) (node (node (node (lf 13490004103) (lf 100062001020956) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 1044951123436044330) (lf 1466419) (lf 1466419)) (lf 114912858317001) (lf 3391773)) (node (node (lf 1712305) (lf 6862999535715749363752) (lf 1712305) (lf 1712305)) (node (lf 1107986125593821334) (lf 8560036922513145774088) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1810587) (lf 3391829)) (node (node (lf 1351717) (lf 837768491032854580) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 8707745986390446866446) (lf 4362592305) (lf 4362592305)) (lf 15638257863) (lf 107214597963806)) (node (node (lf 1044931881915957384) (lf 1044951121154342920) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5167996939) (lf 8781587017975575740452) (lf 5167996939) (lf 5167996939)) (lf 7852679219) (lf 113260637044800))))))
set_option maxRecDepth 524288 in
private def p22726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c0d981af0b020bc45908b0f0f660c7458a82d519951ece39480df199a2c0c0f186b7163605dc221819d001606cc2c28b250b6206bc1788b0f00822b6404882e5199e23ec572864f0d6a194c35282048d6f037c66781e312d61ecc35b4ccd83c605dc663819d0a6a14dc6664ccf83c625ac394817702e605d45818b0f198e067429a853703620a241074cc7801600340d9853d04211ece0f1896b0e5205dc18a87b31606083c1068537001a06723d9c31906461eca4b5c729117e2c740bb819b12d606623d9cb0f058e2c5235bc72901be078c35b8b2702ee1ecc0208cba8f6723ec39480df03c622fc0bb87b305ca0b9c58782c7162a333c2b5819d001606ba3d9c8fb0e52037c0f188bf163a1adc59387b3058e2c54667856b0c562c8465bc5810b3d1ece5728b27093600cc58781030c9e1ac4325867702351ade06f81e311f62b9439481770ade06740cd8041059e0b5456c8b0f162a055c081831705ce0df414086b10c961b1c1a8469d8b6a08421fcc3f91635193e081828087f309643278b0281bf1ca457e80df07f21a7458146b38cae1ada34ec1771636193e1338265196d0fe606f83399636096457e40df99b22c9c57e817111f62b943948cdb1646337458a83391606037c010804100922b6458e843d02ae02442aa841d127a331c05a8b0f0cd2040c174831d0c961ac414040df99b22c9c66d8cdd162a2c8c19c8b030b5e15bc57e817111f62b94394817703420b3c587810305d20c7414086b50ca61a9406f8204867333645938cdb0ade2bf40b888fb15ca1ca40bb87b3033a06840dc81f1059e2c84587810305d20ce4046809f01322b8456c805500560fe434e864f0c9a1acc004853105090ce65728b0f020605c44fd8211041a151c2dd85b9062a0ce459282810d66193c34e83f904d20134570801f021e135c22f80d88f672c8c0bb800d008201241088ad9163a10f42dc841d0f662c9266ecb230ade1ca40bb82d5034201040248ad9163a10f420e893c99b7336431a8b2699b31ca43158b2103e209f266bc389009215c41d54cd5871201242b883ac99a70cd46464ccf95b22b940ab8ccf163933463a386a2999f2c8c21e841d10b532fe1cc862b0792168c59048fb8e5205dc02288fb164615ac0ce81a105b233445934cbb833a159466748fb91f603cc56c48fb808a1ca40bb8cbf19762c0c022872905b22c9c47d8cd1117d23ee59380a90b7e1ca40bb8b1d087a107447d819d19a307c4667c62b164123ee39481770a6a14dc2b28193164223ec0e58afd199b06cc664c013042132ee0488cc919760b4c58a4cc9808a1ca40bb8cbf8342110e2b2856f19962c8221ec44309fa10f2394c177045a08a4115821716462c5456c8b03197e1ca458e8571199209ec0cf4ccb8c562c9a664c729163a15c41168b2304522c541158ad9042e2c0c65f80910b5e0a9465d8ae519922c3c1678b270aa62b940158157012216bc4fd8ccb0b8602d439686718e2219c2665c389081e0eac1d784e90a2e12b2664c02b02ae0e240488173063a040c10286a30c9619a433b80b5023a103c24a83ae99770a942d78173059a0b645878b27063a17fc10286a30d4a192c32986c70d6a0d4c18482828e5308ac56c8217160602441168b230b5e05cc1148b150aaa107465d8cc7161e0c7410286a30c961ca42e14cc7805e0e1c16682cf15ca2c9c0ab849b016a0e6c662c66d19871cf43714cbb84562b64017822d164610742aa838704522c5410b8b03197e02442d7817302ee09ec0cf85390ade2c9c2e187290e56192c32986a30dc608141cd8315063a126c5878cbb15c932fe04885af02e605dc0078021009206540228b1d15ca0e1c2aa841d02ae02d4334866d0c96194c35186e3040a0e6c18a831d09362c3c5938cb98c060a824b5c04515ca010456c8021001a0e1c0bb85370a9a15ac2b78b23164e107424d839b0dc6194c3958211160616bc2e148bf82ee01242b8819c81bf024456c809301be2b823d9c7b304ba09a45818ae1117e027c10648bf8b7216ec45f8cbf197225aa660c73d0d2532fe2dc85bb117e2c942da8b230a7a1ecc03081b3197e2c6c12a8b0b03d6178c5904cbf865a2c544b0838112d703a458548bf95c2118c4b580d1117d32f615a82ab057a2c545878b27066215bc30182a1001e068265dc10905411b7e33486df016a045c1cd47238ca61c8c2994cb995fa1ecc13885a5049e094465bcae1164a027c65ac5b9042132ce3a78684996315ec2ce4caf8ac61672656c603059e186a655c0a50a0d32a604f85b504291bbe39c86ee8b4b2bf458582451605168e2d285350b450f9e0e381bb15e90f761f383dd09b5329e2dc85e0994b2a3426d4ca3866a0a8c2a282148aef05f419a82a10a8a083a1fcc57703490fce1fc84c907e532861c484a70ada0eba2dbc5b70a0d327e2768146993b1c5464dc74d0dfd3266286815d0a46325e33f874d0e2932561fe84228df31024233465d8cba1be2649c127028d32461dd840108fe1182647c3bb08c932362dc8214991700341084c898ac216722e2c5c50b96152a4aec86106962572643c51f02920db2642c5c70b9a152a1b6c36d18fd320e2f485e518d1320628d84dd0a12149263fc13102cd31f65928b230bce2c2a04dc0970136141a63dc5490a6e01140d04c7982120a7a63bc16f0309) (ReplayFast.packedGroup 6 0x5f417881b0875f03a457042f5881e1074329426784362b6410c8b1515ca055c06f8af302de08745918557005a0acc0c486930e7a19b40be89fb05ea003400d808d041625ac05a82e3081e107458e856d075e0eac2a584a30c520ef41fb84db0b0215ec1798afd164a099c58d42f584362b6410c8b1515ca055c10e8b2302fa085464685370a7a169c17a8b2499c3019c0d942f581be2bcc0b78557005a2c5415981890d261cf4364872b13f60d5c2e185e306fa10745908b1b163a0bcc17a8cd987ba1672651c17d05e20a8c651853f002606da669c21b15b2055c1aa425984b22c6a1cdc387083a0e6a373c7110dcd333e2af87269997070457e4cc7920223fc1a5883e997f055c05a4cbb877e007a650c53f0a72167a645c38709360e6263ec17d0a7a15140db8015054509865928261163516960be85a498f7055c49e45a5802600640db853f054510de585817d15fa093c2d28251049a2b845928b1b013e334a010c56701be2bcc0108035006200b458e8ae515b20e242538436961f05bc2ad82c1030524f604780ae91f713a426d419b808e328206fc19b1606037c58583f903362c0c06f8b0b04961ece3228b248dc705440a7801e8d6301840db466b8e9219aa324c6490011066e06f819b0132027c080419b8d622bf40cd81e716421b8c06f8b0b02ee17c434e8b228dc7037c58582231646066c3588afd03ce3382358c0df16161ac4126864516351ade0b882e905051ac606f86b11615193632680088d63094459246798e7a1b2232bc389086f10dc1d74443870e156424d839a886b05dc02282d3034110ae21a842b0a0d0abe3a386b08337110c59386b70336156458e82af117d194e1d78b1c83371adc0cd82af0cad08461c483ae833719e456c80df1616066c58a838108862c9c10880210092011458e8ae5070e055c24d83570d92194c3718cbe855f088c157472f80ce136a363c57b0b411ade6718b2301be1eca33cc0410cae0884157465781be2c2c0bb819d0aca15ac35b419b88862c9c0bb819b008208cc65d419b83360b1c58782d315ca110c593821102ee2b640158679117e2c741c385590936046c1cd82af083a2c8c2b585b5033a00341ad82128237040c37286570cf6046a0cdc21119be2c740cd856b16461b1c56c843d083a19e449e46c782ee01041198198833705dc0cd8679843e0aba221c1770ade0abc2218b1505aa087c0cd44a580c206ca221c2af01be2c2c0bb8443062a19e457e84a50366004c0308c8d15c2095c592467981be2c2c0bb8251049e192e5928ae1013e3232252c0df161605dc29e8585042a2c9404f825715c1110e157844304422b6406f856f044608445858177094a067c16c82cf15ca2c3c0ab802b0702040c1a886c90ca619e408c44a595b22c8c1088049032a011458e843d15ca10740ab886a88870abc2b7821101be2c2c0bb819b033a0b64167800d00822b945878ad902ae0e040ba844306a21b1c3258cc70d622bf4174864e888705dc18a820c855f2c0c06f8b0b0b4a0924157806115c10abe58180df161605dc2d2824b03661614592421182ee0a9425282af062a08443978443033e003c47d8b2718f632e41118235161e2c0c18e8b1491f70a9410881770886067c0228ae5001e1cbc25282af062a037c15882c3161e2c5414d821f199d1ade35b8b208e5f08441528177033615ac66c465b8cb61cba252c2a502ee05cc0ba8b03161e322c47d818f043e2c5415a82b715ca2c9c0848cb90c06081c10483350676129247dc175161e05cc58182a502ee23ec57280450212068429c856f05422c9c1988c7c991705cc58182a502ee322c2b582230335322e63d8cd919962c9a157c2a50422037c0bb8c8b0ad6066c0cf82350446003c0228b1515ca0b0c1578b27161e180c667829e99170a941088cdf163a0e1c0bb8b2318f62c9c2a98c8b19b2332c5818ce3033e0084020804515b22b94048841d0dbe33441024ce39646037c585856519c317c45904cdf82ee01242b8819e99bb154c66dc41d0b85336663d8b27054a05dc0cc8045057a2b92645cc7b164e2c8c15281770b4e16bc5818ccb19160662665c21f18fb0adc58a4c7b81be15bc59187b3961617c463e8b210e4f15ec2cf469f8ca61a7a2bbc6ab0a66196c393421184222c3c15280df161605dc2bb85a503ce2c8415382ab055a2c545728b27008a15bc0d082350d6f17c45914577854a05dc15382ab055a2c545728b27043e01142b781a084230a9406f8b0b02ee1ecc572804502121adc63d81a10a7231e466782110aee027c58d825315c11ade66c8ccb16061ecc57282a501be2c2c0bb8cdb18f2180c59382b70d6e2c5266dcccb01be333e5818ccf161533666658b030f662b9408482a501be2c2c0bb829b199f169412382f11635332e3d98ae502120a940bb821f162a333c65c8cca999f087c58a818f066a0cec1038209199e180c6654ccf962a0a942528ccb856e2c9a252c17718f2042402289fb19960e3428384a50251332e2a5801f035a152c00f8629197b04ec180496b8032081c15048fb82ee0a9465e47b3856a0af458a87298c6e2c9a35bc32b07f3091c58d40df82ee1ca447d8ae501be0a9415582b5057a25ac5878b15164e078c2b78afd0342003c65c832b07f1037e394817701be078c4b58ccd16061adc58d8443033a)) (q (ReplayFast.packedGroup 6 0x12343954259891a096239bc7390e6d0e7e1cf84a891f32c1c60581bf17a923de246851713f11abe36e86ae91eb0c4426c48f38b220f5a41ec4d709aa0bf23cac4010a0d136647e851b11f220f44fd84d9068e1e5447b88ab86ce1c6c38e86d90b511e5647c84d906b622aa340c121003d136641e868111ee23e41a584d911f209f41b38277185d1a0647a862709b2191c47c87950d0222ae18688f289b323d41bc88f7115605341b188fd11f2146c41e850d06961a4c2d442fb822e1444307841e85f30be426c82fa95fb0a241bc83ae8c970de432546bb8e9e1aea383c74f0e0e1312572c6210c4a152a256c4eb09591b6e36e86da8def1ce437b48f591ea0c2447c4ae182922b6628f84e50a1a1494389874f0d0a27f61bb8c7e93f71394286852493f3049c256496b85120b7a290c4e308fa14823d9c4910a0d1b4604d801e8d271b4436c874f0e3a1a1438d869302cd1af63a186bc8cfb19f4342468d88ae1782303c4910c0d194e346865307051d16246851509591cd624684ac8e570e7425447298902100421d4701891a12a2360c71d0e351ac6084829a8d47052c1a5815e8d37191c2ea85fa8d2712dc292467989b60de418d867905fd1a06144833f067a054465a467f8a3e0dd40b3441f8916107a33ec74f0e2519e61188ce08ca71c7436c464b85120bf22d6c713190116a613b83828b0f147c1b4814d02cd152638a8c808947122c26e84a1086f3274640441f89421c043a1868102bd10563a6867e87f31c6c38e8744875f04dc31382fc86731a143a7867c830b00d40c242598a2a0e7425542558d361d1c32f42318b12161c26d41af8a8a152408682a082b315842cf402182b210dc010815902fa037c1188b1b05e231f42d281af042a2b8419c8b02835f01841308201035d08c60ac8b0b0462091c581423180420564585817d04aa094c325402181be2bcc0ac8b0b039e05f41188b1b04b22c0c1988b1500421a443a486c1049a09541298afd164a2b842c2806119c606da130c5810d6109660ac8b0b04620fe2010c0df15e6056458581cf05660082118c3150656037c5798b15056605645858381039e0084349873d0d920d4a0acc0df15e609640ac82b304620cac58a415981be2bcc0798ad9005a098412c816f02b20c5419a8b030302024434787470d4608142d887b282b305641d78b0282b309640ac817d041a083c00c809f0b72328c5708b2504d22bf21d7c25901d22b8419cc2630f65099e051850684c3096406f8af3037a075c57e82671641097e33c869284b309645818b1b04be0eba12cc259163605640be80df15e60cc458a82b306fa24e4144894705da2bf417b8b250c8e09ac2c3826085ef16142dc8cc9036d09863588ae084b3096458a8b1b06fa05644a9831904c22c0a17ac58103d6167a12cc259164205641308b0304fa03a40f58ae104b62bf2130cb1b02b205f4106820f013e16e4570826b1649096631587288463037c17a8af282b3037c579816f02b20864118822f16062c8c56c85570b5e00b404882591642075c0c2868f0d221d1c3a486a30d82081418a826116360dc41b3831305eb0ae415d8ae506362c9a130c15904622c8c12c8b210bc61eca12cc26102b20864581822f15b2037c579802d04622c8c2d7855702de27ec12c832b04ce2bf40de81850d261cf412e872b164a15ec2d682f519b62c7217ac56319b1099e0be82f10b0207ac0d8425982b20864581817d1636096457e825f04cd09860ac8219160605f426584d90c0a051c08482c9054231e419582f7067105660be80df15e605bc4fd8b1505660984581821d04362c8c56c8557005a0624349873d0e561b240ac8b250b52178c2e18b21081e107458e83890ac6107c18a865306ae055c5728109008e04f417a84a3024e1052329c9fb06fa2c6c32184a30b5b0bcc1bd44a38ac60e241ee83a7075613ac0238146883f037c579826116060874591855702b22c940b78b150566086c56c802d03121a4c39e872b0bc62c842d485c3083a2c742b18389081e1b240be89fb19a60d4c572837d0212011c58d82f507560cd409e812707ba105630282a0863705f43294267961e2b820acc2611606037c579816f162a0acc10e8b230aae086c56c802d03121a4c39e86c904e216e40ac831b164e099c19a8b1b06fa128a18dc0df15e605bc58a82b30aae00b40c486930e7a1b2439585c3083e10542ea80df15e60acc4fe89f90c8a2c6c1be835706a6052c18d873482b3098458185b90baa037c579816f162a0acc10e8b230aae086c56c802d03121a4c39e86c904e227f44fc85ab0b5a191458d837d12d62c9c1ab83530296056439ac62b09f21c343a687350bf525ae58a826116060874591821b15b2037c579816f0566155c01681890d261cf436484a284cf180c1308b0302fa085400c896b05460b4413344a38c06037c57982b302fa0d5c1a98157062a2b9410a82d112d509861308afd04b209743d9426181be2bcc58a817d04f609840eb8b210b022c3c2518ae104be2c6a130c0df15e60acc01086910e921b04671817d04c206c40308585164a098c5704ce381be2bcc15982e505e20c4c1be8b1a84c305f40d981af0b0a0bc41304b0f8b0207ac252402181be2bcc0b78183161e06042ab8b2700422c8a02fc05f09b51b2e39886ca8ca704241688cb88947) (q (ReplayFast.packedGroup 6 0x137428485230e2e19e438a8c9b0de61ebc3d583b512c20f5c1ecc4c909ae051a1dac59107220f6424f849d07a60094089860d0c160edc1da806d0cbe192429980ab07fe170421243d78b2222f423e84dd0a12148c38c8737081e146406589630902100422f84610baa037439e85f6819716440a4847d09ba142429187170cf21c4c37a87af0f560ecc1e983d719de0e4c02780cb00da197c33086490cd6044c058870e99df0ecc6774d0b8ae2084267fc6f70e3123de260844e8dff11b43a440df92ca215c04b896709ba1424292871519361ce449c87170e12022c27687ad0f6222f406f846908ea23dc23d8963018e03744b08b1b080233ec28c858d0b3210fc26181310c5a17144a386090519037e45e814909ba1424292871519361ce449c87190e6e105438986f5011606e427686ff0222128424f870f02be1824306838f015200bc1a380df12c21074685848312c633fc1fa858d0bb617da67fc6f501a233fa685c4ed07e2326467f85fd018e09c408040df8792103c242839701be1b3c33380748dff22f40a484dd0a1214943898cb30116327c09581370dfe059a684c6f70d15341e3048b1c851b188c146860699eb04e467a4c0b813e302a682c49b0c59340e1dd846099ff0ec41dd8cfe9a03101421d4cff99da258a388c03d075104ee09d871099931cac1ce8cc899fb327424e4cfb8a1a14940a487131966059267cc49f19361c542924ceb8a12183c6754cf7893e326c38a85228cbb197439d4cf58516043a679c56d075533c6200845e99df176c2294ced87fa113a675c523193a1282674c585036d339e2db85e099cb196438540df8042037c16e4cbd8ac60eaa64cc58d0b220fcc4af4c93834e32f23a7c74f0c5927ee024857103411d3e25f83d28e9b1c5c294474b8bb611323a4c3fd08991d1e16681e705fd1d0e3808741808e0eaa39ec5bf087d1afe32486be8e63194433647258c9a1982390c039007a12aa38ec13b00ba136a388c139003d1b7e1c386de8d27146c349411b855a046a387c51b1931128e28484a2830b15740c2464f8a3627ea1cdc55507350bde0bd82f687cf07141f3417582ea193a386c4eb192505a628f81688a53146c294428582ea0a12141c17505050a1e0ba8286850305d4140420582e608121cbc387072d0e661c38398830705bc0c1418982de0622227c51d089d128624584a0893b122c24e45278a36149a0b6c51f02d9059628f816482d7147c0b544538a3a114a226c51d0899114628e8450830f05bc0c3418182de0602378c71d0de1194639e86508cc71cf4331464d8e921932370c7490dc11a463a48690898b1d0c26247098e861d0232ac74d0ca91bce3a686f28dd31d3c38446c58e9e1b12356c74f0d591b3e36786e88ccb1c4433246c38e621b0a33dc7310cf514ce3a385328c931d1c32446758e8e19d2319c74b0c6514ce39085328e171c9429944f98e1e13e2384c70b09f1195638684f8898b1c2426240098caa0022328c651001106960b881a48a43146c2904ce38262059e28f81668a47146c2914ce1866a083c2a2820d00320a82395c4e90a2a1caa1b6c51f06d90e7e28b839e8d6305f435844438066110a130c17904c112960bc84a4995305ec6544cad8ade32b265cc17d1971336e2c28ca6991b05ec64641a182ee06820cfc177033d0e9e1c483a6875b0e241d6410f8926043a0cec177033906660bb8198836b05e40da41b782f206da106c17b041906ce0bc81b2836305e40d844b1891a12c2255c48d095512be24684ae881b0e3420643a987120ea21d5c38907550f1e1c583c6842b05ec10a420f82f6083a109c17b04252bce06f8af2854305f415042a382fa0a8a14fc17d053d0a6e0be829a853b05f414e4c7982fa31e2666c6210c0d2c3e0bc8b0e964b085c6664b23877a136a58dc3bb09060fda4a9c3fd084123f6200843e91eb12141f8439f891a18541cf483d8776136a38dc49b152d1bfe1bb89468d0b1d3c34289f88a4b146c29246ed829227e236ec47d0bf51ad61b38382812f23d404b469b890210e2341c4ff0c7d19e63a186ec8c331b7434144a98e7a1ad204bc967117a143426c84e50a3e149438d871d0b261cec04b896308ea176c592409789b20c2c4a38627026e025c27680890776120c1fb84db07e2158c280859f0bbe117a04bcb1b12a6052c45e850d09b2139428f85250e361c742c9830b128e189c38b87430dda1cec38a874d0dfe1c4c3a786850f5a257c2d1847d0d360e3c65184a912ca0e4447e8961127212042008ac50a0e10e421d80970c6a18ec0a9810d164512a63138137091a13ac25584a909b618640908cb90cf220f234dc5930a3e0f4c1ec84c102ce0d8c0ed869a99b313ac30c40bf817e007a24fc48b093d334e20a86d297472e8c5a7815718692c8e31f82dd05be011459148fd8a2223f220fc511083d30ee1c88c3a999318d421e4cb587220f4a651c5190a2e25841c8896491ef11ec23e847512c2257c64889628cb3002438886588c33186447b4c7f867a0544605c17b19692c9e2af854a895b123428b84ac963723d458d84d8964b09d42fd4b238ad6067258ec48b0222128258dc30f061624e457e89469607187430f84db13fb04dc4a349f98a3e27f247ec48b022e183c25046f58e9e1bd234ec17b0d391ce624584e1022e183c28884a08e57) (ReplayFast.packedGroup 6 0xfc43bac56304211dce245850f0ca91d7e3b98775003d01d63b1875f003d01ce694865d0bf50006039800100e9373617182db0c060a8a6e5c77d0efe007a681c4831a05127e287849e99d713946754dc98ac21c9a35bc2ad0d6d35a615e8d6892730de449c47af8a1a1eba6a2c0991a89350e01d8d429b8f027c106418582de06121cdc02f0735181630285450a7e17843234cf789ba142467b4d1f85b2347a1cfc4e9073d37161488ccc9b87194c0b44d3588ca118c1e18d349b83148423e87190e6e17f247dc48d11f5192e23883b308990f7e313864a80bb01741ef83c69b7f150429d859e9b7b04fc26d4db5811636ea57fcbad05522e421f3c1ef0339071e0e38db507ce2f140e88afe9b770e241c584ed07e936e66a9823a9b6f123c1c58db38c4e36ca6dac1c7161a2f6c0df8c109b6704dc26d4db1869a052c0af4daf8ff60e444034dad86b236ae0c582dc864f03542048460864b0c9c27b83249b53149c33e81688caf010c2b486568d3b026434e4da78b7a152a6a6c0411a993696020819c9b4717fc1434da183a613626cfc02d1b1936762b281f3007606720dac1ed0369366e17882dc9b331a5c6cbc66500d936560378d938cca1a5a6c8c1570936217a63dc02b18f5363e016808f1b1b35e40c44d8b85e20b820dac58100b606d26c4c5850361361e1ab80af1b0b19c43664cf5823e33d26c1c05b0365360602d8d7f8b0206ca6bec04f00dd35ee027806c9af334940574d7783d2016c6bac585036535ce02881a49ae3016c00f4c8d813e32320aec1490a1a05726b7c4e50a51326626e8c989adb16142524d6b805a06026b4c2b505722fca6b3c32b05e20a726b2c02718ed1a362d985850d19358e0168c768ccf1b3c3334d618c060a7a6afc10b05e60a7a6aec5190a0d356e1f48563007a0eb26acc107013a007a6abc4e30a51355625984c10a4619f40b34d53841e085404c82428d6f17fc35b45d38b6a15ac11185d29aa3164c2c8892e9a8b088402080c48bf313942fc852895f31cdc38c45f98bf21c62574c5170a3208420efc3c90b39071e57c81d3038e077c5744af99a8a07640e08af89a8b35145754d4f8326185c16e4d4d8ad606726a5cd4b08fa11ec4064d4b902e11cc4104d4981be05926a3c5b9041d01f603e801e9a8b07345de4d4383de06625d6cbad17de0af45c64bad85760ae45d642fb89c20bea0b1c03f025101862c2806082b7056c278816288a3114427785229a83142c2914d3f8a1611ec2914d3d808a012425545478a82151c2f04d3b8a6e17822fcc7370bf134e627f83409a6f08c40db4d358812007a12cc4e904b134ce5a48157185d34c601f80430955345e0208d1697ef2fdc6714d2f8786035c2304d2d8a8a186a34cc699072d34ae2368d2987fa1142693c18d003d3496660866c9a4708e465482429a4314fc30d4d1f808a34762b781a087d7011c10843e187d60f8426d4d1b8afe15f426d4d198a12128212fc25f06ad345e2b582370341127e1c8849e8d3b089c34e4d158412152a689c4e50b11325e286864f192e1eba64ecc9d0e71344667f84529a1f16040db46858d0a1c4a686c6030c35328e1c68506993314242914bf78cfa32025fac58d0bf52c0e2bd85610a95259e1b98965829a1c4c6598ce292c705341ba816892c316642cd854a92bf159c4a3c5b30a9524e6144833e8d331b3c34c48f78bbe17742a548bd8ad20eaa42bc14902cd1ec61e384da8f5b23dc0b246bf8d7e0c4a3a6c40508811d2e3d78589992e14921dec6c10a49032e26a83f6812f032c3a6812519b2259430a81a10c22182442b89670a1a139429287190e6e1c5c3848097024224e4275848d0f5a1ec40a083bd12be11f42c8862d060a2c0c4a3874b040207f41388589034e17ec2a583c7003e175420580d501fe118a3a5c57f19110ef64b383bd12c211ec3a6813d0282032c0928cd912ca18540d084a70c12215c28684e50a4a1c5c3848715082a1c4c37a809702222fd4275848d193222f431681490c3a12fc0ae883d08261d2c4b14bf592ce0ef44b0847b0e9a0504065812519b2259430a81a1094e182442b850d09ca149438b87090e2a105404b8111127213ac24688bd0f5e326431682b316062fd41f08bf69933163464c80ff04010ef63a6814101962594253861110ae259c28684e50a4a1c5420a84eb0f5a1ec42428ca307e20ef42e24ca392ce215c2868111117a0524242815d015210f24b2c0cb0e9a215c4b3850d09ca149438a81250222145c275870112ca258423d838f0de6105428688bd0f5e0d1c31f85bf0ad210841d585d307f60ff42d98963090627f61dd845e92cb032c27585170e020e3c3a6885712ce143427285250e2e1c5420a811119b224e4395895f08fa16444b282b70f5e22f23a6c0cb0a2e13ac4b384ab0e6a0e3c30484e513fa257c23e859112ca1d324fec0cb19b224e418784d901160c144fe8c9e92cb1c2433c874e8f5f05240af47ab80860ea239ec505087d1c3e2b683ac8b830ecc3a445338a12137423b839119ed0ffe06b801e876b0eb42b4843e80c301840db40df8cfa148a065c96701be257c4b28857012e06e41da811109ba11f428485230e2a326c24f8ca3072225841c788bd0292032c387896301521ca21ebc2950c0d0ed642b8097010e215c04b896701be257c4b281b908fa)))) (q (q (ReplayFast.packedGroup 6 0xef61de83829dab08fc169823c9da7019c0d94ed184ee1ad2767c64515153b3626984c7028d1c863908cf29d970cf4313834119261b8a764c34b012d3b1e2c084a49d8b102c2de4da7891e12442808da69d87158c1d64417882e0f341cb4ec187c60e9a75fc5af04093af62b28cb6858b088c6ce411d858a05bc2ac818909360e1c34786950d2e192433d86e7023a02ac2214d938052364c0374ebb8aa2061a75cc1bd030d3ade068813102d534061b3834b0705012e04484ed0a2a0e7412c848500960fc40908cbb0176340208cc103023131e61688c789d6b041c0a94df98a12142c28688a09b27364c0c24d49829213942868d4899f7139467d4da9829236a2333c667072d06666fc823f03313ace27285910a420fe61fc862c9d6300ec757c565033d3ab6249848d0251381e16c8e068e0b013c011806e8c331ce408b87050c32056a626c15702392fce5f98bef056631325f9c2a705522fca752c01303650686163821f06623a94150801903413aae0158157015d3aa604780b0897308c43d8444d8e661cec37a86c10a4e14a427784b30899111e25c84470ca93a9e31386469d4b003c0068331043e084c2a282a08dbf155420e86de9d470f3c1cb4ea185e201826ffc05b03d206ca6f0c50d0a4913c60a6836902d1114e0b58169096e13c2228c68b08a21bdc25984529a3311bc6f0414f89ba3462087c14f021d13de26e84f687af188c1eb449f89be127a63ec5bb1bfd169617883350b4a31f410a46df805e1b7a74fc4030b793a762498491053d113e67f844e9d370f04230492981a224a2745c47d1d1510867158de308410c9e24183268b97172c47b4e9989da20f2651c48f19453a5e0a081fe9d2b160c2f04e938b2217da748c4910c35043e149810e9bcf05f46f34e8f80fe327a4fec4810802118a3d6c5d10c7d13de284849c89e71bd465984f709e61eb223fc40108fe27f260ec60f1c591ece3d9854a89e313c429144518d1632cc37b871308a11d2e286874a8ca70ecc23986528d0b1a142914bfb96422fec0df8c1c8ca709d43294e8d8b2237022c4c50d0b120572745c47513a53a2630786ee8da3134c09a86d09d0f0f0426d4c9d993a3202742c5911cf93a0e68d859e9d03011c1f84c7f98fe1c4a73fc27f05dd39f63168e7b856e0af40af4e7986ea268a73bc5d10182394e1af8e529c070d7c7014e7587a60dd46aa4e738e6a12c42748cd69ce311f423d89d0842315a41084e6f821239b602281289cd732146ea823e9273189c49c4e6988fa14a236ec5910db933ce2558cf30e69399e23b874e877b0ef436c4e658a3203042e88e468b8b171431f428f823e0a3a731c309061a218a025c4ed024a012a1a2c6270926041c084883d06890c0e09b862706f20c0c323848d0a2e13ac6db84db0dc6160c1e384590a0d0c0e0be817906053986184830d12e919f6643867d0c9d397e1a78c969c8710547214e5d95f217ea72dc11519c9396630883d69caf164c13c85fa867b05f40bd833c9cab158c2cf43458c4e0de4323830319b60d12329c0d10ca531fe37a8e0c92730de449c828918fe191a729c18b04f6090a694c46d01a234a24fcc9f91355017e031805e9ca3016400f4e4f86122102669c38319a60582726c027030d0a3e0a7828e876b0ed421d4e4b82be334c1c14e4988621eaa142c62f0509391e2008481087d19762a881888ca7176c32e43a18aba0622025c3a10e4234c469e804a8b83194c0b3446b88d61702722c36f01a209dc6e14e438da616a2720c4730bf538fe21385069c7b1a4c2d4465d8bf619742294e3b86de0e0a71cc36f02d138de20e83d28ddf11e43774e358156339220fc4e10c1e052408b834f083d38ce184830d12f533b62368cec9c6324a4187898e9c5f164c2c889249c5b0e4471546ef8a1e0e442c886ee9c571384287849c9c5304d41df4b238c522c8a713c4910c46136a48bc3110612245a712c721028d388e31383790c8d38862b483a68ddf139c3774e1f826e051a70ec3bb0906373a70dc1370116327a70ac6170c26152a3a7c4e70a1e0e4424e862b07a51cfe23c8cb48e07335c70a83aa8ddf12743818c9b0dde1cfc3a74e198b761032385c70b005e196270bc2891b5932ee1c58cba9c2b15a411d4e138abe167203cc18b04f601e2312c6250c8d384630a8734991f120c6474e0f8b2211e42fd4e0d88de03446f0416d88de03440b68d091bc1382e1fe86f50dd212e43a4453b8a7615042ce4e099a361672685c1f704c2080227cc0491a15131626284f89c0f01140cf4e0587da168a701c18b05c5380608482a09bff029410a43bf877e23ea03cc079034e07da6fec17702f608e26fdc4cb099a0bfa644c20103ee16046444cbd87c632f26fcc56b033d36962b7822b1b4937de17882a29beb15b402182109a8311b46a043ff81aa0ffa6f9c207068137c62b7819e9bdf0eec47d4ded834e007a1f5c56907d50c9e1dd83269bd70eec6e74cfd88ee0e4467e85229bd332ac1a04d2d8a6e34b26f3c17705b53796306860b19c9378e2df86090c7d37862ed8d289bbf2a4c6eecacd0bd62b4a6edc18b03ed06861098537034137661c5848f09b5375e24685170135375605c80bd003d0a3e147810f8266043a034c13500d1374e0be817905fd374626884911b7f0a8417f4dbb811236fc6dd4dcf87ee) (ReplayFast.packedGroup 6 0x3046248849306560b2c1504bf388862eb620c870f81f629f20dfc03100e229ec01a86970cca06f45f940718d2e19940de8bad141200b40df80710e1e2fce5e289f48e1f12346ad8a7f0e1e29f42f7862b150218d45424bbd8a02123427d8bbc8e1f123427d83e507521c3c217863e978b01440364071975a282401681bd00e206fe01e804713ea28cc02881be80e31a5c3328071176b2ed453f4bbd876a0ea25dac62b176318dc5424071891a356c76189f5079201c25d6c6970cca06f42468043176229f45d68a7f1ab63b0c4fa83c9004e01c602880709763010c2468efd086229fc6fa862b15092eb624686570bde2a025cac62b0e1e2a12018c031037a12342ae855714f62a0432b8d6b141100c675c8027006227d45c8c14114652e0e15282a91d3a29d25b7ca79049a0994539809581d2288201bc037091e124c04a8e50837f06fc01382b91b323ae212ac25500d92db615d8ee4966f065c16e4b33883a2aea457c311061222ba57fc41b157d2b9e40f832b0f15259e267845b0a0d22ae280845e903f207c6b48b8f05762ec226ac4d505fd20862b0861a903f35a415982b7172120660138d950301205e12d8263183d097e12f8188823b00c408e44bd805a3632223c4bd088d20460158c4c830b00d40c2480d804635ea20bc555082d1ed628587b48f9f124c3e747e583aa3c2a158c2b11b45143e2ac8c8a884308dc6a640a5814a38621a2c50f0841041608283448a3b1474705407388de01ca3f1c1511bd11f3e2698dd08f33138c73446238c4639623a8c5fb15f23262396c53d036d037e28680de8d3316bc373872d0b8506162ae869903091c1e3838d251ac51c1e016841b016119d677b85b68cd319a40de81c303962f6a334c669039e075c6084669977a07745e2463398a60aac5da45ab95ce0aac5884547966e0ab4599444b8aae3592224c6750cd10ee62868da88767034471c414f89ca31fc6a040758f9e203403a814f0eee151c1c2cafd0f861f3420f8824829f202c03ac7cf101a0ecc0a7851d070a139423a85290e261c5438b871919361c2439b80750ea21dac0a4850d0f7e1f4c30f8131061633ec3cc87e50c5a3b8466c88070916183430587070772112c22485f70caa16ac39186328f7f2bf43e187bf0e72201a03ac7cf0022007400d801706121f8c78780748fc72034408814e8f9f20341d9814f0fc21fac3b3864f0e2632cc64387cf091e0e2c6d984ed0fc5204623a880e8fc71f8c238880f8a1a03441b78da8901b0ecc3c18011003a006c00b878706120c346e58afd0ef51ede0a48168896b11b428584b5097e148c67f8748890f022464f446b89c611aa1d9c48707660044247801d0716006c00b87b710060c241c480748f6f0ecc24384ed1b6e151a3c4c30d0eb9151e18487dc871313b46d9436586ca0e22243c3b3090e3364184830d0f861eda243c80f029e176c6a584870a761e242c8854718e511ae69f8cff08d51e266a588171022203464c87130dea053c7068788901f146418a8ca290070d2c455864e8f87123c1c584eb1b650ece4058803029e1e642c9847509ca0c54247838b0a5236ec38b87f30cf20ecc18583d30fa636cc27587c29007053c40584750fca139418a880309d613b440387f319320ecc38b867907a61f0e3e18dae90071394247838b1b661f4c3c389670a511f962c685911b6a1fca3eacb6f16da09745c147c38a32328a3dac4dd19f91e6e5ce8b99048a2e523c5caff055a2eb23b8cbf3056e3b6206fc0df10ad0e260a68bf6829f20844018771091e0e2c32787130e2a1c5c6598c9b0cf2053c3f283090faa36cc27584ed103e203c3c58ca30b0e14642608e671031053e40187710c9e1c4c659814f0f1605241b687d507122bf43e1438990060e2420f8e5f103e044427584aa829f1dc4327871519361c4c6598517103e1ce43e1814f02221e2c1ad880302920db43ea87b505120b6c0c583110f35053e40187710c9e1c5464d8517103e1ce43e1851910321c4c659814f093e1824407878b02920db43ea87b51c2e36ea787c5471c4512be27584ae9a270d340a5850d1a26057a57fcbad05562bfa758c1f31d613c3628b87009e170aec7264f09842e0f9a783c4fd08cd3c160438d0f83ee343c10047958a321e52781c2771a01365e0118d96851b184c1464d1d8c460a5417e44af824e12ba65ec04719791cbe69e8d1c89731cbc25c433982921ebc19c816698f3180c63c46858a1a052434246218c420a7275bc3771d6d3c06242843e9dff10bc45e4ca3803600740a98ca29dfb10c465e4efb89d61c02645c0331915368e0818da29df3126c017811b07350f9e01d83e69787008c20c8bc29def0ccc0d74a5f950e0ba452f4ef58bce17c45674ef38a2e141a778c083028d3bbe194828506493bb61c88c3c9dd723dc69a4e838aca3a0a703c56f1c0d3ba616686b09d4705f40bc82f89787153c75146258c4a2f0c0e68bfa8c4b05fc0ec8bfa836306c46c486249dcf08e404b4ee58552315a771c49105413b863df83050fa50dae1b7836b06ce233a76fccc5016936362ab8d8c9c9b156c7264e9589b616dc74a46d182661b4276ec59118853b6e2be83dd0b45320e76d8c8318c6178c6324edb98ce31ac2f78c6c9db30ab415d8be09be7007c3718df29a8708a46a14d638aae358a76bc129028d)) (q (ReplayFast.packedGroup 6 0x17441f5892714f6104c3b9854881e300c4525848d092639b453b84930922140c0788343053e0d041788a5d02de282406d8a73070228cc15a815710cd05be06d8a730062292c0bb816f006e093c510416f8062292c020848d0926134c2638ed681e3124424982a101e205bc06d80311496134426982ff030e27d401d81e5033105be0188a4b09a2134c02082ff0456079c75740f18922124c1508a7514ee0a9c2488493054229d40e58a0901e227d40188a4b0082036c53981db04c23abc0b7426194ee036c53983810062292c11581e714ba0ba44b9422b81b629cc0188a4b1a2e2a040f6c5f114fd03c606d8a730062292c02081771d6200dc51080f103ca07a61278a5c81e300c45258df101e1072e2488493054229d453b80db0062292c054818713ea00ec0cc81e514ba0ba41538a77183e28cc0ab8862830f01ac0188a4b09a6131c0a38183891a124c736416f94fe01ac0188a4b099e131c66f8a7b07ea0f3c48140db82de09ec0188a4b02de08b411484fb0c7e036c0188a4b09a6131c703814682df036c0188a4b09a6131c0b78d1f028d05be0188a4b150a060c0b781858062292c0228a85033a1594070418381b63b320b7c1f101c1036e0728031149607bc06d8e07150a05bc6ce80e082df00c452581ef01b6381c27d8229045a18fa06dca210062292c01d81ef02ee140c280848f091a124c26884d31466036c1158229045a28240538a771502023c0158157003e013402d8a5d02e203dc6f882cf05fe29d4174810310821d8432881cb0cda29fc05a8d5b083a29ea07bc4fb0c7d036e0188a4b07ce36742b780f0812b157c2d0404380862972046c57b02dd01c62b183f080870944541403182fe00c452e817901b6010c53b807114e60e040e7808d0b02025434a86c301ee288412b8a8302de08ec04b416f8922123c2af894681ef29dc539838101ee098204ac07114e6073c06d8181030602542ab8a80811b01c45398a7f03d2023404ac48d006a00b453d8657141102360188a5d012a27d402d807114e6073c06d8a7f0aa2060c34b867102f2123c246849302de00f41088657003e103c504808d016105be0188a5d012a27d402d807114e6073c06d804314ee29fc2a881830d2e19c40bc817f091e124c53d80ef141208e46d080830282007c5198bad011a32fa04aca7f00e229cc0e7804302fe1234035820109b2061411c83cf0cae29ea038c03114ba02545418d7713ea0754013804314ee036c28184910926191453c834106fa060434a86c300e20a8c07bc2e50625025607b80db0062297404a8a7f0b02360c0d989f50016013401381d503021a5c332806f01fe03cc1e48a7d177a0f3453d40f7806229740f58a7f012b17a407f8a7c80e329e41be84d109a629d417e831705ce268a021c04301e6010c06d8a09005a03dc4fa81d500e229fc75d86970cca203404a407181ee27d40ea8a09005a010c03880db006229745878a21009e023c406816f0cbe198434881871c9a14ac542864905960b5c53a8103146503de07c804381ee03bc02141e98be22a02021c0f714e605fc24689f5008629fc100818507920f3c1e88a7b1c9229f20c2c02701b6073c0c086970cca00c452e85eb1afa2a0c6b68a20808727d401381cf01b6060434b8665000227d401380db039e060434b8665008629ec1e680f514f903de53981cf01b600c452e848d141200b40c086970ce2199407b818513ea00041e481ed14f6158c1d3840f03d107b60188a5d0b0200b406d81810d2e19943738671079207b41cd8e13150107b61c881e98162001403641858b0228240bf848d03da356c26c8a7b047a157c2d083c907da061420c8a7c81ef282401680db14e6073c0c086970cca19c453f81e905a229ec5d680f703090b4616883e50bea29f2168c03d091a2e520f4ca7f14e62824016817f091a27d41008da100da000411e800507920f3c0588a7b081e388207bc3cb0e1d01c607b89f500e228cc06d803114ba124424681e914e6073c5da81ed1ab6241c53d849b10422a120f4c0f713ea00c452e8bb5037f07a46c040f780e2134c263806b028d010e24680431d860f2400040f1950a03863158a7e80e3036c2468493025200e44fa81d5008e29ec2ae8071141200b40c386970cca20345108001079a03ac53e40db85660aec5d88a7680e300fc756403183462dbc01882a505660aa45c187cf14ee0cac53a4031837a123401886970cca01c42ae85570aa229ec5408a7f0cae356c50489f5005a2f12038c1bf141200c40388a7b006a1a5c33281bd01b627d402880e11442093c53980f701e103864fa8a7b01c203c603783cd14f9036e0788a73049e036c51041bf806201c453d86970d2a1b0c34782af16de06f40df8bf305a20b9460842d1837e2dbc01886970d1e0abc0388a7b17e60d1c0bf82d1092612445c88a75053e050417142d182fe2dbc018868f055e1a5c0388a7b037e1a545f98b9114ea1b2c248849305a2313451982e502ae0a8c18a8354989b06f45b780310d1e0abc34b807114f606fc34a86c317e63046189838101f229ca168c48d092600e4168812897230d1c0d1850309a2134c13f82e905fe0d0c6088b90983f00e47564c11868e124c08881571b9a218a5f9ca770dce05045198c1f18222fcc5424c1f8346134426982ff14ea0ba40ba831506f5) (q (ReplayFast.packedGroup 6 0x244248848f14b22b3c06d85810d1e33440f885a70b5e152c2af8ad283e3081418a824703e1061e1c08186846b156c0c4418780c2061c1238235062a09ca0f8c491092607c211ac15701220a9411a42b18ce23aaa139c4910926092c0f8caa11bee2ada030c2030a0609fc0308347063a0d0c139818700c20c7428180a9068e080c13f834304e60e046f38271056216140f842b18922123c04b8ee7032e251c11f4273868e0244101827101520a940ab88550472062c4218273046b3aac6c2835083e3091451841cb848a29ba0bfc24514e1046e0bc8ab7156a161405ac491091e257a030c06102fe09fc05a82da80c3018413f8a4f016b18dc17040618496072c0bb80b506460c5413f82030152140c280848f0926092403081f10236029c5168585046a06446f6423589a6131c6c1814682370b5413f84d109a60bf43228ad5046a062c08d84a4846b05dc101809704e613640c981a90c76369a0f8c1770922123c16f8aaf144e15bc2c28d6d0a96079c2d981e9955617c4556406186f628a40308ab6839702d4191831504fe134426982ff048a0dec53240b584fe02440b982a5039607a434780db03e200ac081823505620a1c0ba85310a5a0b9417482050d4a19440268ce9016908d60b986b90d661a9c75f82050b4e14bc12282470cb2013411a82a38c8a299211ac491091e05e42c281b30a96064c170856714ad07c61528091039607a434780db0922123c51c8a2f02ee0b540f886b30d4e3afc1028a430b4e08ae122856b146216142a541f1948e17fc15286b7050628c417280610492286a0f4ccd1055e0814124852d048a0a0c14382e50206286c0308a308397092c04882a5148a2abc08181cb14b2036c3478cd1055e0814296828683970244248848f02ee0b5456a82b10d661a9c75f820515a6169c122856b0a9629bc08dc5810c562b3a06dc02d039e060205aca6314e20b5452440958aca00c428184d109a6025402180b503e2079c0c58ecd086a1d1c1668a8906862a1c52f831d128902d602180950062159406d811b016905be07f83f0823705dc0468559070e02442b28173046a08b45448a950b623b341668a87063a17fc10286a50e4615d42cf40db812a134c263814700620244152856502ee0b4c16680db155a2a7c18e811b0b0215ec536825d15a5046e2ff80310922123c2a58da70b4e081435284a905061adc1728d8914d9036e08d8030816b134c263819d008a051a021c095071e02a42b28501091a13ec13880db088202d40b78a01083a010c0ce896d008a126c4f8404394021074054802f047e3b5416389f1008627da0b7c0a904e2134c26381cb1daa051a021c49b008502d604a80db09a6131c05a80310aca079c0c5860909f6091451884350c7d036e04a817709a6131c04680db016a079c018816f05a6291412e8a3082df00c4125818b03ce00c428184d109a629145578a6f0e8e0b341a18aa1063a07a206dc095006205dc04680db02de0b340c3c24b148905be04a8177011a00c406d816f030e15641c380910a060d0c2b281770922123c26884d304962abc550831d0bfe08ac2d3854b0b020bfc53782e9121508ae1258173040a09243528245145a1c8c53785750949061e0bb808d03b6092c501416f85a608d40e589f081b7134c26380b58222051a04ac031012205dc6ce81f301b605bc116808d012a061c05a84190062092c07d8ac8816b00bc04884430d9e19cc12580b502ae2aba0c3c02f1512055c0c38edf0885061e20c8e05151d02560bb816f011a367411680db03e615641c38031012205cc0c3841904562a545448a35151e16c416683ed150e025418e85ff0aea15dc102422b8062092c1154261849600c2115c177011a07cc7028ac8830f07cc0c3803083db092c55041878ab200bc04885a307920e5c3678673016106161258aae82df036c6ce80a901f208fa08dc41d0ab200bc34c80f1872e03861e485a281b707cc6ce838f0152140424684fb04520b4c16382350882036c0708a9f146e2984543841d0936070c49840e189a2134c06d82ff015213ec1c78501088207cc070849b146a290c20e8a3103860ba448840e1815213ec1c78501088207cc017848d01c224c44ed804304e628d2070c1f3091a1344269841d1526036c17f8a6d03860ba448a40db83e63602021c11b088500c624680311496010c06d80e11b3a3ac46ad8233046a0b5416982c714f628245408a8514663be453a40e1976a010a06dc0430062292c26984c7028e1234249804505a604a2021c031149613ec078816f030e0b6402182370c7d010e0188a4b01e2061c16c8a8501c200c452581ed030a036c539817703ce023402141ed8062292c078818705b203da0c2c031149603c40c382d9030907a61748944830f03c453b80db14e600c4525817709f607a45408381012e062c0cb863f059e061c0f68dc90b02369a0f4c16f0062292c21084d3098e051c0b780db14e600c45258177006e07940f48a208397076c26c41998702025a0c3ca7501b629cc26884d314ba0bfc0e182e9121905be53b8a0902de28cc0ab80db14e603c40188a4b0702025c0c58197108a07740e18a7f196e29720b7c0db14e629dc5048381012e08fc0a08031149603c406d8a7314ee0e0404b818b0a060b341a18a7513d612344fa81db123224ac190831f125a) (ReplayFast.packedGroup 6 0x94455040b581b601540218031099e134426984c7016a162c0f2814682e3036c078c0551de9036e021803109a6131c06d821f1b3a051a06dc0a902e2036c02d8055030a06240bf82d102ae03c455f8ecd03e606620c4c05502e206240c24199891a213420e8391158e0fb44234189815213ec0b8850101b6110402d80550312055c52285e714850626424818b10b5061655685e7155d05c60218031058a3b3202dc1c300b5046e52c85e714ad03c620e85e71581016e02d80f114da01542f38a6e81e303c402d8a310372010c018848d0b6a088c2b588bf033a299c006821306b618d45318d9114e103c602d81b9091a29240e981d114d627cc6ad8a6701e210647028a6881e30a945248a31005615740c486970dce03c202dc05500b6046c0e781b91d8e296412b8a1c812b05ec248848f0129046e02d81cf03ba295202dc0430062016c0dc805503b605ec752811b1406129412b89ee8237123c249803b1ae1036e280848d09f613e466a83e3087d02d60bd8491091e16d42b5854a80b7076c2c0805b03ba27fa02dc043006200ec247849302f6016c00f809f0b0202d40ee8a2a816b160402a81dd04ae2b3a04ac5b5164d015604a80430062124405a821f03420b5460580db1a8e134426982ff008600c418a832d012e0dfc5328a2914762ae454d8171011e015401586b705d2040c35c87a50cb1036e26884d303d102d604a8043006216e40bd8491091e02d42c2854b0326065c2b78d8912d6351a05ac095008600c42dc817b0922123c05a854b0326065c2b280db09b102d604a804300620a942bd8185062a02d45318a3114d608ac0ab802b0d9a19c449e8a1f1816088c08d40b5830a15ec2ba8095008600c405a8c0b0332091205ac0db008600c40bd82a5091e124c0c58195040e007c02680b500b23b3205ac31503f2091410881570d921b3434f8671049a069405a82e5066a072a0c2c57b012a010c0188c8d1a8e088c0c5818503f209141c08157049e07c45154245849e289a0fcc24f1435072e42082e9049e28920c2ca6b023717c453640db8386077453540b5954a28ec63d8a28812b010c01885b902f609c4054811b03960b8c1218095016a16140fc8669030a0b6c0218031054a0c541448335048a036c5278a2f149229440ab82ed1081091634a86cb045609345528211147508ae5318a3104230e040ab8350830b09c4021803102f616e40e582e3012a046c0548243016a161433481f903da0a94646818501b61a5c3388211049e24f45318157146108465138a1b0702055c42241cb86be046a0bfca43083a28f208dc043006216e40bd84d109a6046c0bf82e1039607a617b82fd065a351a0e5c09504e201820c2ca1d049e29220bfc3311a8d046e02180310b7205ec13882db05c6351c14482f700c20256248848f160501860fc866909b1010e0218061030a025408d82450492091c151868d04e628a208dc061012a0b1c10182710152072a04ac06102fa0614248848f012a046c16780f70b6608aa08dca39030a02441528a2f05c6036c3478cd10c6a290c75f83190c8a28ea04ac061030a0a9404a817f01b61a5c33881e9048a0924123811a83d3024475540958152010c030817d030a080c1388491091e123416780950316065c11f85b3011a152c2c281e902ae0e040f88ad114d6070c426849b157a10bc27c41f183ba21120f4c1f11561025603082cf0086080c0cc8ab103d22a9c04a81f18c562aaa0f4c48d09f2335421783e303d105fe054820304e2293c1c08ee682372a945318ea1144d010e03082a500860b1c165811b03da05fc0f88a570be6294a0f8c0db039e1a5c338866503e217cc1228a69048e09cc55941f18122123456380b105a211e46ad8001140105fe0bf8acd0be62b120f6c02d005628ba08dc06100860b2c163817d030a0a94046811b005607b41588ac483db05f40468091091a133c263817f14aa036c34b86710162103c20c8211157905fe123862b157209cc0bf411b83da28fa021c061030a010c0f8811a84230844710803d07ed07c651f817d011a07b62fa8a40823728fc2f98a42808707b40218157155217cc556404389f602a428081ed087e080c138823f10b6010c554841b1559010e05484fb040609c40f6823f0a0210fc42d8061054a123408d81f1059e13e41688ac51596010c55d42d188322bfa0f8c02b012212340f8841908363aac52b8abf159a19b46ad8cc1140207440c041f1958e12f4529411b848e02a427d820304e207b411f8501087e216c03081f10b1a01840c285d504e2077417184d903f2080402d82d10236106c55942d185e233a20f8c58d10b6123442f84cf098e0b3c27c83ef10b218ac1c88ac283db01840be818501220a9404681ed158a07c416782b18c562b2a0f8caa90056294c32e82b10d2d07b6030817d030a02340f681570bea2aaa0f6c17d011a00ac04882a5015e19b466081ed15561974527862b05a107b6048802b015e19bc36582a507020d5a030c061030a091c3228a9a839708f413b8096830f298c12e8aae830b061412581ca830b01840c381ed03e20614165824b15a90b4616782c7156107c6030818703da05e41018491091e123431581f1058e2aac2c081e70aca010c6d3854b154e13e42e488be83e3018431582a5049607c2139c49109260cac6fb41f182f2))))) (q (q (q (ReplayFast.packedGroup 6 0x23c38342c9859214ba0cfc2cd033d06160138184831310740c444178052105a2dbc3791d9516c603586248b4f0c2418688c287ab164427383d48b1704f468d4577907a178205ac0b50b39159e05f8100821f0484087455f8c523a1a2aec54b0c2a0e9477d455b873e152a2abc48d09d636cc3138137107a0f0c181454982920b42298c3ff191d14be19586b08a5716f474f84fd0e861cd228ac6e30b6d0ce62ed8e4085971ebc19c8415096e0b2a0d7c1af0b6d12f62368d2b19fe149a16ec4fb1d310b6e16d82dc8963185c59b447788ee32d2210c0871c3d0d661ac8420894b0fac17f40818102343a221c34b069e262221ac12306be0654171443386be36aa218c5190e5110860c58dad05b7341c16d43eb89b608c4769417982f205dc0fb43b984ee0ef21b6c36f06d90e6e2768089090e0dfe0918e1c86fb184c6e2437182463bc2176c47305d90db613b81490d2634021b5c4290866141a1b4c01502661ec21abc34b069e23121a8c53f0a8a1782189c5950bf50bde2ed864a85c309dc23d85fa85af0dbc72141ed82920d2c1b48cd280e301c40f682d705ee0c241888915061a25ec46b808704ee193c38c87370e2e1c243898cb309ca11ec0a4836d101e0dbc4dc83b901be253c1af80c7098609ec0c58d0f04020f0c2c685fb0626175478342d783da01c418489ba83db07b403888f105ae2bf417042d78c9e1c7c36d8f0311b907b603881ed06a20bdc16b8afd06220c3448342d78c9e1c6439b8277061a2bf43e387c505ae388c1b885d51c1e26521a8cafd06a107b60f682f708f6193c38f86db1e061f9c3f4895b06de203c18683b9139a261c06383111242021c1ab41ed8292209441189cf06960da4781831104ee39142e08dc30da61b5449989e9096e130c06384150e12021c0f681f10a261a8c4b8811106ae386c4d08e8513c907b6732897080e3278c17b84e51a7e1c4c37a88e71c1a277c65986ed135e201c40281ed1c462bf42ea85df13220dac4ea84ed07760dc40448b1b090601c21b8c4ed06f2388c04383af052a23dc2cd8b1a86d705242728d3f0e321cdc38b87090e2a105423d850d0b22383c73e84c319f6094c06f41ed91ce139469f87130dea38344ef8cb30dda26bc0a487190e6e1c5c33c87090e2a105423d850d1386258c1ba8097018e355406f84c306d624ac2c982751cfa18b42fe85fb132218242df85d506be18fc64784fd13aa168c23183d301f603d420e81ec86d7270c4038805010e0d5c4c88db11cfa04442c88e1b13a90d5e13d835f1bb60a340c581a9190a08ec1218db918fa03d42ee846286a30c344d0407180e2167a198c4070b790c8e27683218112387218fc58d03c90c662728d3e862f068c73f42f783e20b4c4498311109a0c344378e7710bd0b4e169814b0a1a0bdc764809705a2230217bc1f105a6200c473864f0e2632cc4b180d11cca277a169c2d305ed0c4e2fe8de30c590bde44482f711260c3457e886e85ef21f4184889285a70b4c0f888dd0a1a05244e1836f04ee1a4c1c1834f12b6261c1888e7712410bb60688cee85a70b4c1768afd05c2239a176c8e70612235a173c35d041d0b8618688ca85a70b4c0f842d58182173c11e42d385aa0b4a16bc64f0e2632cc0a483b3061a267216ac2d515fa193c3898cb302920ecc186899d1cca250216acafd05aa0d7404b42d5812e26441bc8e230c4e04dc1078d2d061e24ac18081a91cca1782169c2d305aa19f418889151cee253a16ace3305a72b844d742d186de38f2165c7151bc102fe05d80be858f10c412141f183e2276a0f2c08903c907c645089e70c9e1c7c36d8309136a04dc781830d13960f7c4cc41cf83e22c340e78af4818b34bc20080c4858b31541558bb685872e2c1618bde818b002c00980c4856f0e2c1c6845f00e90ac641d80d1114d0a8e2468ef2838b2bc40e28bc084e705147568dbc84a300540058128807f00fc020878a848f13ac28b89fb0e5e3c32122c517096108ae5ce82ad1749084e1098b9b0556308a109c2bd055a2e62108c2ad1499083e28c87ac833f01147008539033d07e609a8e8e83e712142e8843c83e307540ed8bda83db2b6c0ea81db167a2d3c66a80ff16b60f345af41e98a2a1d320f2c4ed1635074e200869a8397052417d41a586d606941b8837711b5069673c88d08343068461682a917bd068615d82ad17a1067628b8e108333183c25141898aaa00bc1cb41858aa2076463b411b8a3210fa078c81f1c021dc2038c0710b45036e0d48300816b158c2b08700812b124c771405b856e0ad4251405585a22ccc563404380b618dc0218031012a016c19680db1b8e02d402a8185041a083c6c580130e59036e1af805a812b0154268864680b7016c05a863505c5016e152805b016a07b404a81810d2e19c402a80f101b6179c2f98a45155e2b240ab811b016d036e0f6848d155a290c56981570bda2b1c0c480db081e02da0c4cabf0aba09dc12f40f180aa03c46ee4171862a32a208dc48d081e107456080db8ac63b0204ac0b500aa296404a85eb14a9025605a809500aa046a04ac0b500aa29640218031012a16041288a48816b02d406d805b00aa010c018827109b2088c0b88dde816b036c02a80b503122b3c2f88ad2831302d406d805504e2179c6ef4185830a29bc1278a2c830b094412b8a1e82ff) (ReplayFast.packedGroup 6 0x41466c8071015607b40a4850d0c9e1c4c65982d1068e09b41b7816709861c5c384871519361054272818b02be0d640be808704f6376c68782010356005c2c68c850c5a090c30480a905c2380a136c1ed0156193c3898cb306de05240b384c102561c7c36d83110766041438b86790e2a326c26c826d19b201c41ef8f0319b20c4448f8e65123a399c1cd891a84db02ac327836f062213640a487131966059c260812b0766321c08287170cf21c5464d891319b2399403889111cce0e6c487420985120d620f6c0ab100607b418488cf0f021e0c0828311117601e445841ed820a2bf4055864f020a07b438c873706b60c243bf877d11720df413b818b010e09ec73b8ddb0402342c68788d30b1a1604033847b0bf632142ea85db0486235407a846483db041457e88ae820b02ac327871f0db63c0c08241b386520c943598284820b02ac10481490c9e1c4c659836f02ce13041d9830d036604140f681370e2e19e438a8c9b130a24dc7328277130611ec313826d00e2399c4c084ed09062a3c41e426d820a0c34055847b041209b40f681370c9e1c5c33c850d09ca0a446f78111130216242c88e371d19082613b820884db0414055864f0e3e1b6c18683111e0623fa0d9c1050156193c38f86db04e20c340d9820904f638ec1a58936841302ac327871f0db60c3408283570d6a23120d9c0ab061a0414104830d05ae0c446634105820a0dbc0d9420786ba37546428e6b0486081c69341b3867207b40d98379075e0a5471185d51d460c3408281490156193c38c87370e261ab465983b304da24fc3d085dd04ee1b741908961127509b609b83790c4e0c040d481a3075e0a541498c931c461754751835d04ee2a2c13682031cd60e2c1c486dd0f810ce60f681b3026e0de431383011c4617541868105029202ac32787190e6e1c4c659827104f607ac190c3b30dba24fc0f2893a83670c34082814903da02ac32787190e6e1c4c65983791c46189c2ea81b306de04dc188827715161b7418083eb09da240a0d9c0e904e2175409b83110602161436e83b30366240c482800b09da0efc648832085c304440ae42d78a1a13941b783bc852313ac2104105861a07b471185d50c4e0de43bd8779026e02ac32787190e6e09dc36e88c909da0a446498e1b075e0c040828295035222dc1ae8dd504f63214121823f03ce07946534291861a082618888ac83db07b41a780ab0c9e1c4c65985a7190e24d40a483470e321cdc38b86790e121c5464d850d06de0ecc0b387b712f2130426180c71cca25dc1c0847b0412182431582e10bfa17542df8c8f0c7e25d428b874f00e10826272862d1d6616340f28e6083db02ac28685490b4d057e30982908157057c055834b03da082409b86271ba60b5c57e895d0fd601e613d807885af04dc3138dd3069e0d1c22187cd12860de4711836f04f60ebc649830104ee0a4c14a8dd50b0a34cc6428b9f048601142ab8128841302ac1a5866903da02ac0af836f05ae33641a3837d00e2021c18483810fba1f644a8827b1cee062c6ed89b704021604642823b0412152c4b084b10ac626cc2d28c3a85af0d3c31241ed81560d2c48b81ed15fa195a0f6c34f076d057e055834f0696237c4668afd0cdd02ae16b80ab04ee057a0c0c3890a7501e60438ddb0352062c100828d00f20d7c64282431b72375429b811f1c3616720afc3390372144c038815f02920dbc2bc81111c3607b414681370c4e021c1c283d91ba605242bc841f0a22021c1c18dc30b82334c36a80cd0192130426180a90e1219e40c085191946172a0c0c115022606e41ea8813102a196432486970cbe25a40c0800106be062c57743d589c216441ea873f101a207440d872483db05241b78579022a044c20f85110f961f244c489971e0607b46e185c10daa023c06684c109861c2433c864d07aa198440645798a22392a1c2c149083e0e141b7857904f60d7c0c58ddb185e32246cd4579829239144b743859c8a267a0afc51300e2107c28884e1026e189c6e9808702920e1457e8379075e39141b78295133e0e0c2e08cd30da61b5426080a9082a19e40af81111c360f644cb85cb0b221cfc4cd4513826e189c6e981490f8613ac66c8421022204942ab830d13123914768899f0da610540af8513133639944a14339829204dc13b857900e2144420f83b707be0dbc188879d12461e7c76881ed1b86170436986d5011e033426084c3025a1054384867902be044408a84870c920ce4497457999b20c341dbc31112110ce632f880d07a902ae16b85cf026e0c3446683df11be0d9c0a58cd911e21444270828d04ee021c3c9878f0f221e346808cd30da61b5436b80a9082a19e439b815f0222044c08a8e1b07b223ac2c8833911de172c476873f0156383c3778579076e175c6f245cb8a32120447e85cb19e1155e275848d1b66145c31383791c46155c64985830a2b14542f045cf862222d216bc66f0c96336448b81b906de052418487d70fb626ec288827705ae17041c18dc302be04ac26084c3025a04bc36a80c9022204543848679090e19244d9865f0b9d19be18488d88cd30c244d3465d917a090a32bc3111245192e1868625861225f22f5c3e10b39173e03683d485230a4421943d589c2164468283d4868334541a045c9856e34d2258c35f096107ce06081f28a5f)) (q (ReplayFast.packedGroup 6 0x9ec0878e2f1c62085474585db18e508564c9830f1259043e03c83830db21b0408782150f32354415b421580f20c44423410f90761e6419440838c4e13ac2468061026e12e41af8cd90a8a36fa040c627026e374c03085310a2e13ac246810f06f2020418087e307d6069c04141e98f7601e43ad40bb8f2e01e43ab40a582f63452030c061091a13ac09b8b2280c3018431485410a7e14c409b84eb19b2029413d81a90156108411382ff1c0233842db40a58462336428b85790a86150403084eb091a14c405284ad19e603cc31a8db3078a03fc05d811b003e043c13e8c7d04810296090823119b2145c2bc86290a6a14c409b84eb091a137c29e80a50182136c31f8583094e07a410a40a58a6214d429e823119b2145c2bc86290a86150409b84eb091a029426d8241078a375229ec5170c6a17441d58efa89bf09f4030423199b20184275848d0c6e12b4118835d04f908c609b853f1c0218a425240bb8176101408d42278c5214fc18082ff0656380204cc8b300f2209a030c13709d6123411880610c5204dc180853f19b20bfc1958e010ab5018609b84eb091a026412382271a360182113c62903520faa04cc531091a13ac09b862909b60f1411385430a8214f426f82430476026400f810f1aa516d64228349108516c61a6891889bf123427581370462346c66c85170af2021c0ff445788ae17bc2f48c4a88af137c62242278ba214c409b84eb0a2e123422b82270c6a3bec591870288af18d42e8813709d6145c24684ad1df62c8c22b40a589d6123409b855f014a18a42a185411646136c2838cf3078a028c34042158a7a090471182148b5316c45fd8ccb15e514c628b81370a61156e31b84ac81033a8c311848d1bb2020426d83010546019c00f84090816156c1e345a7835237ea298c4eb0a6116862b28cb08b0b1b744344531824a3892189ce771cca212a145c275062504e624981390516129215bc8a7113a194c42742b58a6201d424182b6854f11f474940b7816e0ad41538b8c8af313ac66f8d3d1be23bea2b5cd2d0429110e71684430a650d062d8802085331b8c00f833f05320d02041c48d0f8613ac00f8db3010604941ec4457808e115a163c42f058d073e2c981ce8acf0cf46f9455783521672292ce5d0a490ee62c883b88a9314642e2439599220c8a1b8c3950c1a13da03ec4eb0e1a0dc403e41918246064229dc1131cb5012e23d84750ffe012c4ec452b8a0a118a289c52108fa165472e44ff8b4613b474144df8bc6311a25ec0ab0bc112c607d83ee88af335c32e419183220b8a224cea70b7216cc11d44438c120444171435989d60d62218c4df0e7d107e1908674816f0acc05b43e9804624f21f3c3211271091e66c824687bf0c846b342df86420b7a171c32105c50d86190836087ab0c846a143bf8a6e14aa1b4c0790f7d0b6e19082da86bf124c1b44273807209ca0d7c095035d0d6e28584bc86430c841ad835f10c10d3e068834e864301e4190435b864201e41af835b10aa0f5466c8321068e16a4190807906be0efa1eac367064102162768084877f1b643608c8110bd0ee61e9849b1d650ede3bb807910150ed64d8807910fd0e76474807910750e6e1b783b8870b11d42ed875086fb14d4690436d8c1e224a042c137024602140a3435982821c821abc14d11010d3e1768d0912c50d2e184885286731fdc03c876e8667239c03c8838865f01e4417432991c201e4419432589ce23ca190c35f012d0bf60a488da85c301e473142d780e2224a168c02703b20a6e1e88d9503090a1614282d08217042c14d42d198c62c541e78c5c827f01e44f0403d87d200f42d08bbd027e3b6a133c26715110ae60f38ebc852b0e7465741938af6064a01dc03b1be10a4627f873c8513096c6134285850a317c1e88b12850b0f2c1e68b1684db02dc5f082ab171d02de15482b9174d02ce09d82fe808301040248440800702cc00180b684cf010c50741ed87920eaa0e5c3e319ad06ae2b5822d07cd064e22b8ca6830309dc13a892c81a7112406941678b6a31f4133821482bf31f428341058212058a06dc1cb00e10206197833305f9002e005818d0101031618288d0815718a406d407983da052408280ab0c9e1c5c33c871519361c4c659850d06de0ecc0b387b702561304063826d018a3364146807107be01e404386271ba60db416887a912b20d1c0af828b0302064c4ab8e6712aa13b41dd84830509064e20084811a5e159a0c0c7a9010e336407f80f30356255c733828912a9057e3d486271ba60a3417f8d4f035223dc2a58c8f080e25542318e670902255a03cc0ab0a1a193c3898715193604140f68cb302920dbc0b3812b04da031466c807107be13940c5835f05b605f4043827b00f208041c5848f0301031613681ed01560524327871319660dbc0b3812f09820c446438105054a1c5c33c8715193614341b6827719b201c4062837b128a062c043827b1cee2f5458389a51cce2062062c10519b201c40f680ab0c9e1c4c6598c8704da0dbc3db80c70292059c260812b07661c5c33c871519360a3c0af87a30f4e2534043837d05220a5408080c51a1e06440c98eea852b1204241894b1cce2522148c0870f4e1e8c66c80ff01e606ac4a58e6712920a2627683bb050b0dc46e741ab8a32324420085cb08620ed402383d882bf) (q (ReplayFast.packedGroup 6 0x25fa1a9c35500f20d4a21bc9c500f2222a21ac435114e11cc44e443588fa11d444c44338bfa2be4294442d88063572215c087020109fe21b84f6809709fc1f5400b8016012a008c01100950c4e189804a85330a6402544219a46012a206c44900950b1e163804a87170e2c025440b9ca6012a103c20700950ffe21a804a87d710cc02542d585aa012a1f3ce65009507ce0f9804a87b7380c02543c79cee012a1e2cddb00950d7e1af804a85870b0c02543c38b8e012a11bc237009508b6116804a831b06340254195832a012a114c229009508ce119804a86bb0d7402542218442012a112c225009508be117804a8187030c02542238446012a10fc21f0095085e10b804a843b0874025421b8436012a10cc2190095082e105804a8317062c02542438486012a11ec23d00950efe2e6804a831f063c0254197832e012a11cc239009509ee13d804a817302e402540bd817a012a107c20f00950ede2e8804a874b0e0c2e440c18182012a1cfc62b18d1089e1138bcb055a2f3a09dc5b9056d029609d830080230044052429980220a621c6c0110a9101f6008807c871700442b340b3802202ca103c011040d02fe00880be870700441ff4369802238521b2c0110da10d8600887b286bf00446ea413b802204ea1a5c0110dc50d0600889608607004447b42e780222b92161c01119090ade008854a803f004400f427d85862f4a136c4d7099a23d2123c385135909064718079106908fe74589d708e62782108c23f0422296a11fc2a905762a8a11dc2a905762d5a118ca8d0e3628d2113c2bb0552308a10ac215057a0aac62b421597760ab45d5420997ce0ab4600410f80723a02009c10f0f760c1400987d083fb01e43b241e980f21d4a087c30d03d102de05b826c81e337f402540758476012a034c2e70095007629a8d3a80370f0c06b8068802f264c03c88708023005c03c801119b21f0c77040178ed6004466c8788802303c43bb801d002e004400d875f0a1213943b58c810e2a326c03a83110eb20c2418687630eba08241f34075803a005c008801b0ebe320438c87370e2632cc3aa876b00ea0e34247838b0ece0d942788763018e119c1c485d50eda09dc36e40f180f2201c07887fb0a3201e41db87871946320438987151966326c1b486ed0fa503c603c88070a2213841db847b0a461e1c38a8717193619e407880790f0e052423d851109c2123c1c5838906d21fcc3f083910b2239d2078c6850fa5025e11f804a8103270c4de8391137d018e03c836f10550176120804b809601e404b404b90c2018c42a805d08d2025c18488531c462bf40008851009611d423e819910ba216408885df09da02240f283bb07e2386c72a4063812e0d2c04b805d105204dc186831110a21364043870d009632043898cb309e2031c068885d00c208c202ec09700ba20a46b7871319660c244298afd10aa161c26084f1018e1c6439b87170cf21c5464d8cd9009609dc068885d00c221643a786dd10b617544fe4061810a0e5202ec30d10a1012e04b807910bd004e31381371ba5000631381371ba6018466c8517091a13ac6d98627026e004c6f7806306f2191404080011d6a12b42558e1b04b218dc31a83dd00ba0f6c2bc83eb1906012c2d480a1998e16d403c85b08003020403186450c4e04dc0098def0f860184051810f0e56012c24684eb1b66004c28b87c300c2020405180630c8a02746eb810f1df60f6c31381371bde01741ee8379079233640808001199a129417f827b03c60d84078809700f22142000ccd90a2e0bc4000408180c619141bc8627026e004c6f7839f079213ac3e180610a62336428b848d1b660a8c63e80811976375c20280a10816043c2a58efb0c0e0f7402e83db05e204040258001800209ec12381fc800300842bc834100021f5433088170d222f343f28c288097012c106c1af08de04fe09f88a6835f277403c88a2809711d4025847b016b01e444f408180c2145c09b84eb024212ac02e814680c7189c0098e29026e37bc3e180610a62145c2468ea70a2a189c00981371bde3a9c0308cd90a2e17840d783ae802713ac030853119b2145c2468db3016a004c1e1830301021754322845508b2141c1d7820d021a018a106c48d0a2e141c66c81211d6a375c65c8e011df614e43a08cd90a2e10fc1d285bf0c7614f404b807904ee083410a8227046311f442c422780f2218210acc630b222162106c95d033a11f42fc419d80f2220c1a48868810727141ba88e88103004c3e1848d09d636cc29880610786020428b80830242007c2e484090a0e028c0878efb1dfe145c3e18061002612342758db30a620f0c04080830242007c20485070146043c77d85c9033a14e42408740833b14c424684eb1b66004c1e183030f86018404080830242007c6eb85170812141c051810f0c7e0d841df8efb0b92152c2b880ff0479043e30a86110c6a3b142a54083802613ac29880810a2e27f467940818a6212342758db307860c0c03085170f86117422d89671ab20274256819d19e6184431a8e650a9608342de4063997212b2009c081091a13ac6d98061078e004c313835f0f86145c0a982a3010610342ae848d09d636cc03083c70026189c1af81530546145c6738083081a191c1b180630e3a02d466c86111df6109c215842d0c7e0d1c1b0810104e2) (ReplayFast.packedGroup 6 0x4a2021c03109f618fc022848d09260b6409440339c0e18fa018c50109f6123401b8cd501e611042818ecd07aa07bc07b856f00763c241528031068600cc5088aa7147a2a7401580528067134426982ff0066107403b8a9914c6015c174804280ef134426982ff00ae01e40ab89ab14620ba451b4033891a283c5028a0d00660c7404080790325015e424888f060e21e201bc037091a13e428084fb00ae08cc31d8f0080af015c03b8037091a356c2b8849109a6186c16c8c9e80ef00dc24684f902ee140424984cf098e01fc1fb83b700ee046a03fc48d006e121427c407780fe02fa02bc037091a083c27c4037830600dc166832105b213ec31f822302ee015c0c5809309a2134c17f8031014e02340a08076814f133c263814107e9024e0c1803706420b6427d863f044608dc0bb84910586011426784c70b020fd405383ee80ef0c840c380770a060c841018343063a024c03c838114be21ca049c9191346297c17481db13e501de543817f14c1015e0c1803705b20c8427d822d0c7d010e03c89aa806f134c64f8043030605bc1678321054a140c01b81ab146a2a345448a870066062c111823700620d0c5058053863a055c0c940378086060c0b782cf06420a941e48077006e00c410b8231146a2a345438a931416055c01581890dca19ec08c40378792060c190816f0086062c03b82cf054a05dc281848902e6080c1a181b51b4a00dc51a89ed151a2a1c5498a23020600cc1c3831d0aaa024c75f86a50952330c3288175050e0e641cb805700a60bac3008499092e10442628155032506d6190820301f2025a0c9c88110860c1c08c81930ced01de07c8a88808705dc249843b0386140c0c1816f059e0c8403b8343006210ec021827109a2134c5068267063a0e040c58919036a077417f8a1300fe35fa03bc43b0306010c0b7856f046201dc1118a1480ef124426784c704c20fbc03b85e7142d09861f685f1142505be0b780f502ee124c26784c703860fc2118c4391a89070e03d835e82df060c1908439079205dc26784c703860fd4118816f0896282c07b808d0ba6098450b444b8896099c1528043146a2a3428786e50d9e19ec3398811000e3aaa225ca1900862a5a0b7c4c7099e070c0b742318306131c26781c307e2112c07f8230889709c422a41c38306116c0d5844b038608c422ac455008628620e1c48d1126062c188884c836b010c0ee81c3142606d450342678642099a225c18308b606ac190844b08aa123403844558462010c22a445b83060c8407b4459842e00c222aca0509362842053c5030a02124c03d80e7014e007a225ca471432055c5584183899e131c0c18eb10961060e0c1843b89a6327a031c30d00c510e6242850109f610e411b843a889337ec1f884d709a910fe1558c2c886b0aac5ab42df821a041c16f43a1859a380218fc1e116310a0e0318866850311b44a94063802e01e4415830910c6189c09b82810baa00044378c810e261c6437a8737050621ac23d8e57107e09ec03182771a5216147678e9910d90a0e000813700f200241f3820f0c8a34b418884bd107d0a0614080c700f221c4415830910c6388c1aa84f1000232cc2d6886e8503005c03c882b0612218c7118355029a00044378c810e261c5438b8cb3193619e42c383b3098221b464783e710d2399c435423b89c611da005c27b001508be6a98074827700d41d0407782f604ea00dc077003505f60be8603056d089671084f90f56090a102c9d300f22262061c0c303eb063412141bd876e10f20c9ccd1055e0a0414180070a5a081209dc57b027503b603c8e4e807b00f411d80ed0ee20894113822f0342092406e8b68807b03b45f781bd0ee218ec0548193047a089c0768beb063e00f421a8bed087e02440fa8be5005e02c20fac56307c609ec363403d81da1dc431d8beb063e064c1138091015208f43c5843f0162008c0178aed17ca07d42b1803c887f03b43b8863b17d60c7c0c982270b5e2fbc2a986730cb6170a18fc78b081e107418f443584c609745b48b0f177d0c7e20d8be5197a08220dec62b17d1064e3b88219034203b431d8beb0be6179c2f8820917da2fa40c98b6904a619145f140ed8ee20aec154863b16da10d40768c23043206842f985e70be2314c62c831f03262de41298645189d03b611d87710c762db415482bb040608f40768b1101ca2de407e8c530a5e17940de8c591aee3052076c0910c762db40ea844b0d2e1994338802d05520aec058841b18a603b44068b78886b1dc415482bb045e08940d08227049203745bc423b84762cec1568b40863f0aa415d8c5485c335e463b42d38226211211fc095042106ce03c82d313c502d623d8475016a06ca0b0c23f00f210d2090c1b3024211bc0b041b388f611d44ec416182262782090c9dd02270c3400440df80f221ca056c121003d0026190801706ba10fc19082e110ce25fc0a687b90f7a0d1c1ba86370596193c0888713095a32cc36280710dda1edc0898115019a0324056800904c606ca056c2e1064225fc1ba88670a1a053427287b90f7a0d1c06880cd0192263c1f3898d08f634fc06f86850e261c5438c812d0d8a105439b8161015a00243598eef0492383c292831f13150b8619082e1064210fc2728079068e00044378509073510fe19088c700f220aa1aac86500f2)))) (q (q (ReplayFast.packedGroup 6 0x44c01e8055015a02bc00080db11d102be0b38008815b00241a380b30137000408c40558012015404ac0010205015644a889300aa128a01ec63b047a18dc08884ad0012025402281130c6e12b409b863b0c7a0c84009800f001201541878845031e386c66a888d003216442208e4708060b1401e860501560ada04ac111001201b408b810280db18dc25680710226224a02ac36d0011011608b8070807f00fc2f785e9180900fe5fe85e317fd00f631b803d095a0004004811303120314088836300120d1c1658166807b002418681190012225444988310c1e128c64081110e261bd4182830f10ea211470d888d00320bb4012c3e71121008e011814b05f9008e1ab883080430494056400f8c6e0084190800f00460d743584023801e00242568103061a0462007c0250c7a0084007803d06ba008c13d86270642021c09b81f70b020bc42ce806d09da107c2bb4025804200f419081370e4e168c6508e231c02121a010c009001e18dc108863d007e18ec022823d013606841ae82270f1600f41908013199a008401280550682025406e80f51d6a141c203817f00120484124820905762e1204ac72b085a0246083816280ab38242ce81450b0207da010c0090f16009401040458012003c31b8211007a09ec2cf85a300aa15fc1c440218b3e168c2768020807f002431b800f06ba08443c5863d007a0c84009803f008a0b9a01fc219001208443c5803f008b16ec1058eb50a0d00fe666800904221e2c1908013056e15fc2c0827303ee168c276858a804b0c840098009007e0d92011c009064208fa010c009064214fc68d8e01042100561ce847b0481003e00a804506423abc0078ca106ba0a8200ac0150c8a190419081e7008a3ac42d0835d00420c047748c9e804304dc085401586420634022803d06ba025431e806d0c86005401185eb07c214fc1d082a10042043471f83aa80470bcc0854021808a0d7431b8245002a0c8403686430c7a025431d80091abe0f840b78113110222344188019069e074c4484019911a224c744888e802b01141ae83210c7a18dc04a81e7037208a4119863b043e3ac401e801300120554172842b02520e8415080150032043406c85070662100415b834119ae15d40b78023030e0082011c023004a02446b9805104a902465a282bd1661009601280291669008e01180911ae601446cb86a081232e4c15e8c088047008c04880af0cda1a7c6618d730306092c5cb82bd1841060e6098c0d082e303a094c045064200f47588155031a14fc14b859d1c360004094415586420d7403682c9053a042c29f8c9f0b3901b63238ea70c410116190806d008a3abc0f38111030605540c4c00902070c340814183826e189c17f4155801205540b3c3050769055603c8009068e02ce272874b018901b60898009060a059c27280090c7618dc10a823302aa18f403680b3111e39cc69f841d11261c543078c9b1c5502ce0368637199a21d4313863d0012060c119863b043e0c8400981e7031a0be40598dfb0c8a10143a28e9f08820d0466a406d8c6e01b4004834702960bec256807082cf0c8431b863d001222541ce816f01b60c1466f8e730e6a0ed42d3829480db08cc31d821f0012055410a821301223afc35286a90d56334433186710cb601b4004863b042a087c10985af04660554048822906423ac40b382ad19ba2ea466f81e70f35059e2d580230162103c20d841d0c66072c5d9406d8012087c109823302aa024431d821504520c8475886df0056059c15e82ab162231440ed8cdf00da079c0288c1482ab05542a34187822639c444a416f80f2091408cc0db023100f601e807902de002400080710a221ce41878c9b0e2a036c47480990a42166c194403d822600f20bfc00904ee068201ec16f007a14e429b832100260024313817f0682060e187884482ff225400088930a12002430785610aca14e429a85a3111a14843778eb308fa1c5c44784bf19d619e4192811100d61e2c0fb83df0c8e0b541f38ca682eb01c443e416f807a15942b081750ac618f40b785350642021c77d81f704a206da0bac0090a720c8429b801302ea0d0402a41758aca158429c832100121e2c14f803d002a3c142d1403d84f600f40b7c055001100f62b085630c7a3bec190803d0a6a189c7538137060207ac6ff8d750b46094464f403d807a0de401e817f064209ec09b85630a72168c044848701fe09447008d7f089100f61bd817f064214e42b2856102ea0944004832d0656089c0b780090aca0cac2b0803d055214d43228c07036e09745e4417f8ac615842758f0c82eb00241908ae7053a1e2a0b9c0bd03e905be156803c82cf08ac15e843e82ab0af421a40db80120d1c06d4119801223a44188c9d0665028e0518caa82070c1443a40f7925a01e442740bf86c63a9c0d240a78472059c1214093804e36546b2407582ee05ec03a4081851a0b0a03fc1d903822c0203bcb0103822ca202bc4fd0b790156186830f060a2432029cbc71806073457b4043845e00ce2dc85b300e900c6116803109f608a401982cf0c7d00ce246822901ee15bc7484031845200c40798459155a2a7c50a848d006e335428084fb0882140c2678203063a0d0c07f80e900aa118456389c708e62722018c4fb0062078c114803301f23b32018c48d092600c402280430642) (q (ReplayFast.packedGroup 6 0x59a094c1f502b617c40aa4113822607ec09442038606119a0fdc3cf02dd07d62f385e3025100261f98009005500960338271004a03040338271112a0f9c4488cc91126164c1c240258056225404c802483df0b0411a41eb877600aa0f3c31100cd06264728079106d02ae09b83790312189c68e80ab075e324c149820683c71bd423680d11a5233b4279844683b7049c70f41d3862a061a0e3c1c703f6019a03ec13500f906e6246803719a9067e044802a833b0fcc015416b910e01e44e0414d811600aa095c47f03a6070a08ac36f01a211d42ed845102d60ecc22984c109ea113a07bc1490a1a11440b284b70982344429140458a2212540228db081db0eec24184ed011207941c483f109f61404281856306c1032e0c58200803300ac7448071003102ee1858066815f06540c940998bb611c414585130e6613bc37a82f680cb09d4033402b8056019403c830910ee2bf4031402b80ca01e4194836f04ee0c44033808700560c24272887704f6000444d8509077a06741e3818b078a02842ab80ca80cb00ac4468099135201940008afd13aa32744c54065865200ac446864f0e2632cc4de896301a208141f3888d00560ca432787150e2602644d48627137a32cc4b180d1040a00044ea8c9d13160a341ba8857025a130c25d812b019a03240638c9b0292143428d87f10fda1fbc4e8812106e2028418180af015a18242518065022a1afa057cc9b0de616fc31c82c30aea0f0423383fb0caa063421286310c5e1c2a056c3ff0356059c67a84fb09fa172423380f501fe03ec26483d90816064c0cf84a4814314dc30b83bf032e0ffc0c383a904f602b204cc02b111a2b84194402b8056275a033c0af00f203dc272809906de02ec0768067029a0004426850919020e6c38987150e2e02846598c9b0cf2161c0b483b30982031c425831300c22124733884681db02bc03c81e2817703b4057c0f7108a143445980bb03ce076c32787130e2a1c5c6598c9b0cf207ac033837512c6215c06389290982130c000892b0e7224041468061124a38bc759823b0c12249c0dc8481015d07ae42280f703ce076c57e8901193a000449541e7908a22cc0a48ad901ed078e57e830d107d07764d88247135d076e42080791219020e09b8133053d003e007808283ab04cc08f8146824339c423d847d0241074e2ee85df06d1074605481928013002414240a78012029a021c009008500ce00480328187002406141cd801208920e5c009067d0726004840c8387002410741bf801209f2078c00901e106ee0048420837300241c641b780120b1a0dac009071506ae0048682834300243b840978012025a0c9c0090485063600483448313002419e40b7801202da0c3c009045d060e0048d3882ff00245d1417d80122aaa0b9c009182d05be0048c3082cf002431f41638012319a0adc009187105560048c6a828b002411c4129801230d2092c009186504660048b4682270024582410b80122dea07ec009184902c60048b70815f100474d406b8012207a033c91900f2210a032c59309ca0fe46b7405d80e21d7a01ec009076e030402e402b80f22272013c00902aa2c64085806700ca31a40158bf1007a2df402780ff004e3192033c00900ca31a40158bf1021607640944065801200ac5f88067163207540048065021600f4089802b00ce2c642b18c610a9a2d645f8802d16fa04941e684190cce1c12033c009007a2df408581bf18320464004803d16fa042c0df806718310196004810b007a2df417a8c1900ca31b4033c64504ca316a032c009007a09a45be402b801200ac15c815a805700240158baf0216051460c81e31c0e0e7c637402b8012042c0b181e31d7a00ac07e8d77190500ae004810b02c6078c5928ebd18d2309c0898b59005601ac01e8b7d011e2c6407f8c6504c60f4463687051aea198403280670cd61b840588bc3081e02bc63041638012056e0a28c1882ab03e408541458012042c01e8b7d042e0a22035c009021601ac094c0f9163101ae004810b00d6309c59281c9183101ae004806b18d200f45be81b91d7a096c60c406b801201ac18f412581fe3192089c0f30217002401e8b7d186e044c0048c37007a2df4322825318b501d62b0817c807b03ac0048c6501ba2d640948c61083210f40748097013e090c61b80750bda00f413a827718da31a44938c8d021615ec322856502e60492085c00901d2037404b8c370c8a336c0858c5a8253002407480dd012e027c1218c65186e01d402485710bda00f46368c690af632346538645024b035c14c412180f2225a057ccd709f202bc47d411984d231b2089c25718d9042e1268c18820f23a44eb89e1069e271206dc4eb1a620d92065c27b0401031601682e08167223c60e8892804f009c14d40af8996032a056c5a30ae5026e0e881bb15f501b60e08c1280ab0b34737403d8bde17d461b400f86ce10da004c009001e00f41ce830501b600041da403d801e0d7431b834700aa12b40888c9700d9003e004800f061e09ec169400f801e002401e821f01360c3c16980870401026e1ae863700120d1c02a84ad000204440368c9702cd01b603c800911d2344c46d405580f2046201ec03d02260154054809b00120d1c30c806d0222056c20a87150c9e059a02ac113007a08cc0078009061e21140778200807b) (ReplayFast.packedGroup 6 0x4fc03c800b0002277c640871319661c5464d801d02d60dd442b812f0292105409684c309821c6439b87170cf2137424581370a1a1ff4400851f006e05740fd84a3005e156410a860b016a2764209841d0dd218c471a858f0bb217da01bc4dd0222121c0158161077100760078079001600044ef8afd0e72263a007c00f08ea02fc00e82410bb60c6438986f50e920ec438a8c9b0de601f401583fd008a002c31380790f0a04dc04484ed071223ec27d803700e2063439c838f118e0fd41f88afd011a03fc021401d888a01141a8801d001e02fc00583b701820554304800100e2186c13f83c7071e019c04281bc808b01a400780bf08ea176c226850d0a4e1c5420a80790016388c46d8061000200ac038828b008a019c1e388c680d3003c05f84750bb6090403e835b0632033c38987150dea326c3a483b10056002c0008389011201c45648a03006e29641b880ff012609d454a4061890a07cc060816316c233241c7815719ee0cca007c061086e052c222800b00f223a400780d102d2041c00086870d160224276807119361bdc28884e11c1a277470f8215163901862ed8445001601e4711801d06a223a40a480d115fa00044c980710c36144439c80690dfa277410784f30a39012e0e48186802f2bf44df400b80c2012c570806100f2002c185892c80170184025813102920ddc045807913ba05b409f80870dda1a2438486bd04f603dc04c802b00160c1400b400b89da021c66c800b1c39026630f84e70c5a0c14304899307d60c5c1e2408b80c2012c30f86ed06161a1c3448cb300ce326c38487130c9e022c015859109ce0854316408b881e022c04c81b30a22138410a84a1093a04441c7826d193d026603c8259024e0c144c9404b873a1394025850d00c201e405d809908d2148c38c8737090212140c4802b0182176c15383050b7e102c463409980c2012c05d8079010e030413d8101060a342c0c588c6810b09d4240848503120264015404b873a090403c83190e2a326c030804b005601f40c4830b00ce0c1413d8085118e33640e640858482143403c861f1d660c1430488c7095e0214199407d8bb611aa025c39d048201e418c87190e6e1c5c38487150de61c4c37a86bb002a143403084ed011201f40c485db0dfe346425a83b1098212cc185806704f602a41fa858d0bf618b4129824f060a1824177804b118d02a61c78c95050202a42df8133032501f60448061064e0794241858d09da090418c87170e1201e43c284e50c3e0c2c3168067060a1824463819103aa37ac03e801e80c304ac03c83b50a1a081c05f89ad077604e44d5831908f61c5438c86f30e6e120c276808903ca0fc42c6838f026601840638c8f1a0617541fd85fb0bee108c13885bf03a1018603c8207076a04e44d583190e2e1c2438a841508f6352425b84c300c104e603c83b5040e02fc1f389ac8257081c0a4802b00f20ed405f84e30f3226b438987150e2e1c641f38cb3082a1c2439b89ab00c2130c42b816504a609ac707406180f202fc4d6806101ef16342c881e50055018603c80bf135a14340a480610c5a39ec4b940bf88ea176c07b40618c9e1c4c65980790e2a326c66c807109ca14340a483e713f211ec042806700c209d42ea8524810b062c0058443064600aa030ccd900e213846f0871319661bb438b870900f2019c2c9827500c2084c0ee8363034a191c0d8828f0c3a006c31681b50c120ffa030ccd900e213846f087190e6e1c4c65986ed00ce09d404285d70bb2164c1c287170cf21c2438a8c9b00f204dc57e81e3017e258c42b80c7019a032426084c3025a18b4304860b0c1a070c0308e670056022464f8c8f022220043fe81fb0e161622030c0790ff21fd44ec8ce50a7601840fd839300550216033859319b201c428884e100f21b74292802b08f613b4044812b026e189c04281391c3e374c15a8111016a128c10ac609038504ae3e881dd025626aa109c14909c201e46f08bf70e261c5438b8cb3193619e43db8857018e034426089ad07ce323c4fc8e670055078e66c807100f210dc46d802319021c4c38a87171966326c33c821503c6191c1b187b719c6215c06389a3098203440b5806107ce00ac73389be83c7085466c8071086e01e464087131966236c0f1828d0425078e21b821919b201c464087130e2a01e40e189bf193632cc01188db0fbe144437681e3134605ac09b8303032e0efc221816705ba00aa10cc5d500f2236c3ef86170c260c0c0b5847501ef034407b421599b201c421b807919021c4c65988db0c4e084e37689a283f30b0c0b3413389f201242b88ae919b215e413d8211009206e427c8cd70ae22ba4109821509d205dc0a381f90266007c05180db012d085631a8e72842704f40cd80490ae22ba466b81b902ee084c0b383c305ce0f72109c4f9033601242b88ae919ae06e4109822d02cd084e66c857902ce0f0c74b8177000204f427482e71c5234da108c0890e22145c1ac41f587e600ac108821303ea2c2a109c3cb07a22c22108c3f30056310c58683cd187d083e23a846f13b9083607f8192814b189c052420b89da00aa03bc07700a5080610081cf00cd08262bf857b08c9081e416807911a103be0778192840b03d40c941fb8a1233e2094c129004d07d661e83cf1885056e1fa802a816b02d410641558a32))) (q (ReplayFast.packedGroup 6 0x3040388193003a062c070402580f609ec0338311004901ee06083b700f501f6105819f00f901ee03d843c811715f42cf407b8092064a03cc08b00f601e402480ff038e012407f808b00f601e40e7808b00d2012407a80ff028a336c0c986350ad20f0c078807b00ce032c05582e70c8e16940d0408b809203d407f81930116011c0db8569011a18d4256406b80d60b8c055408b8ad2031a024c049003a04ca024c1330092022c0cf40498182022c28c8571009202940c581b9013a04d40a38e07038502760bb81d5003e1014283809d00e204041168290811715c40248cd9011503162ca8c4281871a54365836706a5002e0058d9e816f002c6c7402580160092059c00b0165028e00580c4812f002c15840958016040a049c00b07d10246005825e8107002c6c3407580161da2001c00b0005017e005889080ab002c4524041801622a201ec00b10e900ee0058830803b002c01e83b70126010c0608283003a00ec13d80968077064c043803a803b004c01e801d076e024c021856d08060b9c2028519018223f4020819302020124052850100be0362020c27b010500f6005807504f6010401e8519076e064c061842900160a0c05b8ead0a0e025404840418016070c14180550442010401e85190146040c1d7800106f215aa052c20b09d6022a04bc30f00cd015602a8083801601d6033830f050501561db80c104f6025a01ec03d00e1010628c83b70a0206e4220403d838614641db801300aa14140868cb91ac2054419d8337007a01046f8834b034e029202ac055084e0a8c0e1856d1a19015606881c30a320154255800118f1015606881c30c0614641db8075063631e408280550106189c220803d0a02100419a8e950c8d01d6005828303860edc696837d195a164403a80df06d6083206fca4102fa0afc52a40d18386180c06884eb0c3503460e184cb098e14d429b856f007a0344086833b1971034628c879502be178419a86468197053406540af817a02ba044c4f9011202f40c940cf99021c5464d84a31c5a0444105819f1c3d033659685ef1655032618a81ba818f10bc0f640bf8016225205dc27b00cd02b6005888e8157002c14140a983d601a403e4085810a084401540a78606117a00ec0c1037900660f5806908c9003605680a7001a006400dc27b0195006600581e711010036005888103ce02b400e8123023e002c44083090036029c006827b078a062c0d380a90031007600580a711020c2400d80ad0156222421b8e1f0416320438a8c9b0622019c13d818b0402006422180c1003902b60058355061a2202010c4eb0042387a00cc58d0016220405384370376064c08085bf08d2006413b8115086605ac2718068815713ac0ed40a98172007a049c0c10125029e053800b1101029e21b808700ce067c07c80fb04ee11f42ca80e118850286015877500f902660f5846081270edc08d408d87920e9a045c3c9075902261e483a880570fdc015408587de00aa03ec3f1005501ee1f1802a80f30f940154071890a00aa034c483005501862cc802a808b0e8c01540378b3600aa018c07b005500a64d5807910f100764df80791109006e06f89a280330cbc46d4017935a01e443d400f83d21e12006c1fd0fbd002e0058001002e0ccc03c8017001a231c08b819911d1003600b8cd9066601e44748c810e2a326c005862709ba04dc286800f0312003400c801b07ce090400e84431c3e0dfc015401d801a002c00b807911d2143409b8cd9066613743138c810e2a326c00c801b0482110c0cf401b802e01e4005800f03120a3457e8cd906661e141d08cad1c3e070c07180fb0052090200cc2db05fe062c15c8067094a09d42c9803115210036005801719b20ccc03c88e9001e0624276802b001a33d416f86090f6a0072006c4ed0056131c00b8cd9066601e44748c810e2a326c0058afd001e062400c800d032a054c221879504810066276802b098e005c03c800b001e06241468cd9066623a457e87850032020401b81530f2a09043da801b0c12010e27e8166806f005c03c800b001e06241468cd906661e144748409003600761f38240803713b401584c919021c5464d8443032e0e0c10140198992005c00781890bbe006406a86f8803301e400b8785001e0624005801f035a006a00bc00b000201e400b89e30016202400e8149006e264c17d834d086e0f9c71189dd0bba177c0768018806f01e400b8809003a002c57e8037099e124428080430902120c07580a10405010e2808491099e117c2308c8d060603a406e8197028900de03c801700162bf44f18809026e00741f389dd008600a407480e301ba06ec099818b030213fc0fa402987ce0a3457e8137006e00ac05086ef0606182429580288087005c03c800b15fa00741f389dd051a03dc4f18627101204dc24180f501d603fc01580a10dde0c0c30480ad0c720204053855f0316050c0c085a302fd00a61ff8cf50749005e00e83e70016000409b807900e2139432780f7193a1c4c38a87171966326c3848679002e0dd44b18857018e033406484c1098604b43168037005604841928e6707a61fd43fc849b005216243988ea8806f0eec1ca848709da120c08740178c9e1c6439b800b00f2005c23d803706aa388c2ea85fb04e209d40558066806f002c57e81e2802f005c4c6401d801e) (q (ReplayFast.packedGroup 6 0xba006c30d0009000e002827700120e7400180190baa07ac00e4003800a001c005800901aa035c13b800d03d60e7400a807d01ba012418c8193028a1c642df8737000617f2006c00d006a0014003858d08f209dc007839d010e142c6e085bf0612081c01080891dda0cca006c005000e11e413b8edc801703a413d800b03d6006404c800d0412333c0ac80428017001c07980f904f6019c004844508f2165c0708b5f16422e040278093011e034a004c005004a002401a81eb0052082c03e80850ac603740164009805200240f5800b001b082c042400b829a02f40f58037041601f400580dd15d2123466c80190026190406d84da801300a405c8087017a0374015800d031e012401c8008801b05e4100800d0ac200e2006c1ab00d6010c6978463003e00cc322810903a60032015c087046e0efc01c8200805303c40188193028a00ec0b880290c6a021c10081f71a16160404682c280530014018803b03260efc033803503d6067c105802b01163b1c31a836f0136191401484db027a01aa01dc1930202050431a806a807308240ef403580ce0384003800508f209e40624009800a00241c081f480630014017818b03cd00be0318004805b1c9c00c4029899e22aa013c3110009009613d81e6804709dc00240118632001a002c007017e0c6438b86790e2a326c3898cb300760014008800105ae02cc2c880ab047601c426080230cfd00161058007017e0c6438986f5002201d401d8001000a04dc0cf81eb00d202a46d98e270142011428080a6803b082c003847b0a16149c38c80850e6e2fd2008c011007a007402f802703d5007605f803b014a001a008c025017e00f403a830b00ce009c008820b029a0072008c00708f6142c29387170e12187c272858d006e018431680950c1202ac04181f9056e004416180570c8a01ea013c007017e11ec28585270e2a326c01e830b00ce02540558cd90316110c16b4025817e00ec01e800706e6259418c401d805601e40ad4007800e02b2005c20b0141001e06f830901a200a400080c701b2137464087150e3e326c36d80071da20d24055831100ce021c13d83c5031606a416d808105e2012a003c07100c50016706805e800700bc2c8814d00ca1a74111821d000600145ec800701d601e45eb8aeb079e2ce401a8b66800f08740028223000603ec5ec40058d3a001410e8003169a001c07d8ad6800f0874002869d00062d3403c8b4b079e07646c9804f01d62cba002c69d04460874001858d005a001c005812503ea2c2c0368569030a076400286950d2e1b2c332806f013a00741a9804701f9002e036821d000e01e4047800b004a03ac5b9400b843a07640054025811e00142c6821d000e01e401380eb0049009e10e8d93001703ac56f40078c6a1544003808f00a5001e10e8003000e02c40738124800f000c10e80ed004e154400380fb16e9001e016869d044608740bd80e7013e312416081ef00161a3c0028007055e016408e8ba10072007c0848c2b0bfe03241434027987a039c5b940038bea000c013821d04461a7401880ed16962f5c2a8803f016e038c5b9403f856605ba018c027005f1634111821d0401009e2fa85ef004e00bc0018c4100921634100402f8bea000c2f780271882012407740278006086c10b80310bde009c5ae8bf90aa200bc0728d7716fe306c04781c1014500be2f784690b1a00bc58f402784f6000c10d8217006217bc0138b3f007e2b74168804d00a235d45a1403f842e086c2f78027167e09ec00180311aee2d0c0e08066804f009c047803f00db1544029c1d7014500fe01380f9042e17bc57b83d1006b024c336866303c21c12013c27b0006086c10b80310bde16340138b6b01ca35b40298066804f09ec001821b042e00c42f78027006a0afc160803f01ca35b403f8066807f2d940658b88806b154413d80030436085c01885ef00160014168803501f22b8a01ac5ef0b1a03946b6807700cd00c62f485ef08d216346388b63007e154401880b700162e1c00280e505a20332018c027057e0b045dc80cb18e900be1e8819c800700bc2c6838f08d20f2c0ce854f0bd217bc00180310436085c5b18b3f1aee2d0c0e080ba806300bc2f785f50a9e0f2c0018b5104422f7423484570b1a0e3c0ce8031029a019c6ba806c805f0f2c2a785f50bd2087434e800316a61a742fa8223043a153c1e58003167200d408c86450c6a2d245aa82c10276030c0484003883200bc1cb8cc5000503f607e82bf058218d45d240fd8c6a06fa07bc60f015503d6014844302e9007600e81ec810b007404240a1803a0282076c01d0421022600e80888053007401440b5803a02d2059c01d0165005600e801481bf00740d740d9803a37e2068c01d0671032e00e819a818f00740f840ad803a02b2060c08703cd02962728d410e2632cc75b409b91f2026c0e2409d81920402025c3150095008e18a8022801b072c006401180220032046c3d70019020e6e2800c80f7060c006407195fa0032012cadf16e60f3c5bb401d804a01c42c8807b011a00740c5806480f702340128071090201ec07a80fb01d603fc03c809d169e2ddc61f808f005e0074152818b03ce020a04ec1130216027412480fc813b088c0948cdb049e05ca046c02501fe03d41db819280f70edc03d827b004a0384038407b804a) (ReplayFast.packedGroup 4 0x4001839d001e0ccc00c802102221824013806707b60af40554003800600bc66c839d066606240048207000e008c3158384800701a400140018002003c0058023016a009c033808704f6001404b813f003a176c00f86fb0b1a1abc13781a303fd001613d80870016008c00980350022015438a84dd193600b402d80ab03160f1400d82db0b1a002429280170baa0bc47534001800601a4000802700ce09ec2758023000a01040098e8d001a16fc055818b04090016014802b0c1202ac0a183da8003000c03c846900d2008c000873b0d821bc46ab80148003008c2c880310bfa1bac2df8c9b000a002401383b500ce00040438e1f0082044401240318b22008c2fe85bf000a005600a8009076900562c88001026e189c0208027002a00c403383b104f63292002c0130a4200140048715004e003464d8067015609ec66c81d5031602bc1e280f50066064c0d380b900b900160608004800f033c0034035829e001a019c443000d00c62188006805b0ef4002402b9d12001a014c6ef000d009624f800680431ed4003401f80e6001a00ecd19000d00662998006802b0e4400340138a16001a005c36f0009002618480048007000c0058009000e0e7400783330a661ed40888609006a0f6c07b400f99b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22726 : (runProg 6 (evenMask 217) (s22726,get4 s22726 0) p22726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h12 h16 h22 h23 h28 h56 h60 h64 h72 h76 h78 h80 h87 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4563 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u92 92),Z6014,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1918 109),Z7477,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2911 49)⟩,⟨⟨(R u72 Z179 72),(R (R Z5138 u78 78) u96 96),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1275,Z6434,Z1275,Z1275⟩,(R u72 Z2079 72),Z3454⟩,⟨⟨(R u72 Z402 72),(R Z5342 u96 96),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1411 u92 92),Z6802,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2322 109),Z3710⟩,⟨⟨(R Z904 u22 22),Z5599,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u28 Z1636 28),Z7158,(R u28 Z1636 28),(R u28 Z1636 28)⟩,(R u113 Z2605 113),(R Z4210 u79 79)⟩⟩,⟨⟨⟨Z35,(R Z4656 u112 112),Z35,Z35⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,⟨Z1964,Z7564,Z1964,Z1964⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u65 Z233 65),(R Z5166 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1305,Z6522,Z1305,Z1305⟩,Z2178,Z3505⟩,⟨⟨(R u76 Z489 76),Z5367,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1473,Z6869,Z1473,Z1473⟩,(R Z2456 u64 64),Z3765⟩,⟨⟨Z934,(R Z5638 u112 112),Z934,Z934⟩,⟨Z1772,Z7232,Z1772,Z1772⟩,(R Z2677 u120 120),(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5076 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z6214,Z1146,Z1146⟩,⟨Z1994,Z7669,Z1994,Z1994⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u72 Z289 72),(R (R Z5216 u22 22) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1325,Z6642,Z1325,Z1325⟩,(R u43 Z2223 43),Z3582⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5437 u22 22),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1516 u125 125),Z6944,(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u113 Z2513 113),Z3860⟩,⟨⟨Z993,(R Z5710 u96 96),Z993,Z993⟩,⟨(R u107 Z1827 107),Z7403,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2737 56),Z4436⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1163 23),Z6358,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2044 u111 111),Z7778,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3352⟩,⟨⟨(R u72 Z383 72),(R (R Z5268 u79 79) u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1357 u92 92),Z6742,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u60 (R u43 Z2245 43) 60),Z3633⟩,⟨⟨(R Z695 u16 16),(R (R Z5465 u22 22) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1566 u78 78) u96 96),Z7024,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u113 Z2550 113),(R Z4143 u78 78)⟩,⟨⟨(R u28 Z1009 28),(R (R Z5769 u96 96) u112 112),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1869,Z7435,Z1869,Z1869⟩,(R (R Z2836 u87 87) u120 120),(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4570 u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,Z6050,Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z7499,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2946⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R Z5142 u78 78),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1281,Z6458,Z1281,Z1281⟩,Z2102,Z3463⟩,⟨⟨(R u65 Z440 65),(R Z5347 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z6822,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,(R u45 Z2330 45),Z3719⟩,⟨⟨(R Z908 u22 22),(R Z5603 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7168,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2617 113),(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5058 u22 22) u78 78) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,Z6138,Z1132,Z1132⟩,⟨Z1973,Z7621,Z1973,Z1973⟩,(R u107 Z3045 107)⟩,⟨⟨Z247,(R (R Z5178 u78 78) u112 112),Z247,Z247⟩,⟨(R u28 Z1309 28),Z6578,(R u28 Z1309 28),(R u28 Z1309 28)⟩,Z2202,Z3524⟩,⟨⟨(R Z510 u78 78),(R Z5375 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1490,Z6874,Z1490,Z1490⟩,(R (R Z2460 u16 16) u64 64),Z3810⟩,⟨⟨Z971,(R Z5663 u96 96),Z971,Z971⟩,⟨Z1779,Z7241,Z1779,Z1779⟩,(R u49 Z2682 49),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5080 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1151 23),Z6294,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2009,Z7676,Z2009,Z2009⟩,Z3317⟩,⟨⟨(R u23 Z314 23),(R Z5238 u79 79),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1339,Z6662,Z1339,Z1339⟩,(R u107 Z2228 107),Z3601⟩,⟨⟨(R u45 Z622 45),(R Z5445 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1520,Z6974,Z1520,Z1520⟩,(R u113 Z2517 113),Z3868⟩,⟨⟨(R u28 Z997 28),Z5725,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1837,Z7409,Z1837,Z1837⟩,Z2770,(R Z4449 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5118 u78 78),Z139,Z139⟩,⟨(R u23 Z1167 23),Z6378,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2049,Z7787,Z2049,Z2049⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u28 Z1362 28),Z6779,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u107 Z2270 107),Z3641⟩,⟨⟨(R Z748 u16 16),(R (R Z5476 u22 22) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1575,Z7071,Z1575,Z1575⟩,(R u113 Z2554 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z1021,(R Z5838 u112 112),Z1021,Z1021⟩,⟨Z1879,Z7439,Z1879,Z1879⟩,(R u56 Z2846 56),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4600,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1091 u87 87),Z6074,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1949,Z7507,Z1949,Z1949⟩,(R u126 Z2978 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z5150 u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z6474,Z1287,Z1287⟩,(R u109 (R u107 Z2140 107) 109),Z3489⟩,⟨⟨Z459,Z5355,Z459,Z459⟩,⟨(R u60 (R u28 Z1431 28) 60),Z6837,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,(R u45 Z2336 45),Z3756⟩,⟨⟨Z923,(R Z5611 u96 96),Z923,Z923⟩,⟨Z1742,Z7200,Z1742,Z1742⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5063 u78 78) u79 79) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1136,Z6178,Z1136,Z1136⟩,⟨Z1982,Z7653,Z1982,Z1982⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z5197 u79 79),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1317,Z6594,Z1317,Z1317⟩,Z2206,Z3553⟩,⟨⟨(R u43 Z531 43),Z5391,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1497,Z6903,Z1497,Z1497⟩,(R u49 Z2502 49),Z3823⟩,⟨⟨(R Z984 u87 87),(R (R Z5667 u96 96) u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1784,Z7263,Z1784,Z1784⟩,(R u49 Z2694 49),(R (R Z4332 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5089 u22 22) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1155 23),Z6318,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2020,Z7716,Z2020,Z2020⟩,Z3321⟩,⟨⟨(R u23 Z320 23),(R (R Z5248 u79 79) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1343,Z6682,Z1343,Z1343⟩,(R u107 Z2233 107),Z3614⟩,⟨⟨(R u109 Z664 109),(R (R Z5449 u22 22) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1540 u22 22),Z6978,(R Z1540 u22 22),(R Z1540 u22 22)⟩,(R u49 Z2526 49),(R Z3934 u96 96)⟩,⟨⟨Z1001,(R Z5753 u96 96),Z1001,Z1001⟩,⟨Z1856,Z7423,Z1856,Z1856⟩,(R u126 Z2780 126),(R Z4474 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5122 u78 78) u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1201,Z6394,Z1201,Z1201⟩,⟨Z2054,Z7827,Z2054,Z2054⟩,Z3378⟩,⟨⟨(R u72 Z391 72),(R (R Z5298 u79 79) u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1397,Z6785,Z1397,Z1397⟩,(R u45 Z2301 45),Z3658⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5494 u22 22) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1583 23),Z7109,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2558 113),(R Z4164 u78 78)⟩,⟨⟨Z1028,Z5962,Z1028,Z1028⟩,⟨Z1885,Z7457,Z1885,Z1885⟩,(R u56 Z2853 56),(R Z4555 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4624,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,Z6094,Z1123,Z1123⟩,⟨Z1956,Z7535,Z1956,Z1956⟩,(R u126 Z2991 126)⟩,⟨⟨(R u65 Z226 65),(R Z5158 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1299,Z6498,Z1299,Z1299⟩,Z2173,Z3496⟩,⟨⟨(R Z480 u12 12),(R Z5363 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1468,Z6852,Z1468,Z1468⟩,(R u126 (R u109 Z2363 109) 126),Z3761⟩,⟨⟨Z930,Z5626,Z930,Z930⟩,⟨Z1755,Z7216,Z1755,Z1755⟩,Z2664,(R Z4276 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5067 u78 78) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,Z6198,Z1142,Z1142⟩,⟨Z1990,Z7657,Z1990,Z1990⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u72 Z276 72),(R (R Z5210 u22 22) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1321 28),Z6622,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u43 Z2216 43),Z3560⟩,⟨⟨(R u107 Z554 107),(R (R Z5433 u22 22) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1506,Z6934,Z1506,Z1506⟩,(R u113 Z2508 113),Z3830⟩,⟨⟨Z989,Z5687,Z989,Z989⟩,⟨(R u43 Z1801 43),Z7287,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2720 113),(R Z4429 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5093 u22 22) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1159 23),Z6338,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2034,Z7730,Z2034,Z2034⟩,Z3325⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5253 u79 79) u112 112),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1353,Z6725,Z1353,Z1353⟩,(R u107 Z2240 107),Z3618⟩,⟨⟨Z691,(R Z5457 u22 22),Z691,Z691⟩,⟨Z1550,Z7005,Z1550,Z1550⟩,(R u49 Z2530 49),(R Z4128 u78 78)⟩,⟨⟨Z1005,(R Z5761 u96 96),Z1005,Z1005⟩,⟨Z1863,Z7428,Z1863,Z1863⟩,(R u56 (R u23 Z2794 23) 56),(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5130 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u56 Z1219 56),Z6418,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u56 Z2061 56),Z3415⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5317 u22 22) u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1407 u92 92),Z6794,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2312 45),Z3686⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5591,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1611 127),Z7126,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2587 49),(R Z4202 u79 79)⟩,⟨⟨(R Z1037 u92 92),Z6005,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1889,Z7470,Z1889,Z1889⟩,(R (R u56 Z2864 56) u64 64),(R Z4559 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4564 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,Z6018,Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z7479,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z181 76),(R Z5139 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1276,Z6438,Z1276,Z1276⟩,(R u72 Z2082 72),Z3458⟩,⟨⟨(R u1 Z414 1),Z5343,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z6812,Z1412,Z1412⟩,(R u109 Z2324 109),Z3712⟩,⟨⟨(R Z905 u22 22),Z5600,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1649 u16 16) u64 64),Z7160,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2613 113),(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4674 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z6122,Z1128,Z1128⟩,⟨Z1965,Z7586,Z1965,Z1965⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z237 65),(R (R Z5167 u78 78) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1306,Z6526,Z1306,Z1306⟩,Z2195,Z3517⟩,⟨⟨(R u76 Z499 76),(R Z5368 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1477,Z6870,Z1477,Z1477⟩,(R Z2457 u16 16),Z3769⟩,⟨⟨Z936,(R Z5653 u96 96),Z936,Z936⟩,⟨Z1773,Z7233,Z1773,Z1773⟩,(R (R Z2679 u120 120) u124 124),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5077 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,Z6218,Z1147,Z1147⟩,⟨Z1995,Z7673,Z1995,Z1995⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z292,(R Z5235 u79 79),Z292,Z292⟩,⟨Z1326,Z6646,Z1326,Z1326⟩,(R u43 Z2224 43),Z3585⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z5438 u22 22) u112 112),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R Z1517 u125 125),Z6955,(R Z1517 u125 125),(R Z1517 u125 125)⟩,(R u113 Z2514 113),Z3861⟩,⟨⟨(R u28 Z994 28),(R Z5711 u96 96),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u107 Z1828 107),Z7405,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2759 u22 22) u62 62),Z4444⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5115 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1164 23),Z6366,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2046 u111 111),Z7782,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5269 u79 79) u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1359 u92 92),Z6744,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u43 Z2247 43),Z3635⟩,⟨⟨(R Z697 u16 16),(R (R Z5466 u22 22) u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1572,Z7031,Z1572,Z1572⟩,(R u113 Z2551 113),(R Z4144 u78 78)⟩,⟨⟨Z1016,(R (R Z5774 u96 96) u112 112),Z1016,Z1016⟩,⟨Z1875,Z7436,Z1875,Z1875⟩,(R u56 Z2841 56),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4572 u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1078,Z6054,Z1078,Z1078⟩,⟨(R u109 Z1936 109),Z7504,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u76 Z187 76),(R (R Z5143 u78 78) u112 112),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1283,Z6462,Z1283,Z1283⟩,(R u45 (R u43 Z2103 43) 45),Z3464⟩,⟨⟨(R u65 Z446 65),Z5352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z6823,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,(R u45 Z2331 45),Z3733⟩,⟨⟨Z920,(R Z5608 u96 96),Z920,Z920⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7190,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2626,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5060 u78 78) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1133,Z6150,Z1133,Z1133⟩,⟨Z1975,Z7637,Z1975,Z1975⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z256,(R (R Z5193 u22 22) u79 79),Z256,Z256⟩,⟨(R u28 Z1310 28),Z6582,(R u28 Z1310 28),(R u28 Z1310 28)⟩,Z2203,Z3525⟩,⟨⟨Z512,(R Z5376 u96 96),Z512,Z512⟩,⟨Z1493,Z6875,Z1493,Z1493⟩,(R u49 Z2493 49),Z3813⟩,⟨⟨Z972,(R Z5664 u96 96),Z972,Z972⟩,⟨Z1780,Z7244,Z1780,Z1780⟩,(R u49 Z2686 49),(R (R Z4329 u22 22) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5081 u78 78),Z87,Z87⟩,⟨(R u23 Z1152 23),Z6298,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2015,Z7682,Z2015,Z2015⟩,Z3318⟩,⟨⟨Z315,(R Z5241 u79 79),Z315,Z315⟩,⟨Z1340,Z6666,Z1340,Z1340⟩,(R u107 Z2229 107),Z3602⟩,⟨⟨(R u45 Z628 45),(R Z5446 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1522,Z6975,Z1522,Z1522⟩,(R u113 Z2521 113),Z3869⟩,⟨⟨(R u28 Z998 28),Z5726,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1849,Z7412,Z1849,Z1849⟩,(R u126 Z2777 126),(R Z4451 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5119 u78 78),Z141,Z141⟩,⟨(R u23 Z1168 23),Z6382,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2050,Z7788,Z2050,Z2050⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5280 u79 79) u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u28 Z1364 28),Z6781,(R u28 Z1364 28),(R u28 Z1364 28)⟩,(R u107 (R u76 Z2272 76) 107),Z3653⟩,⟨⟨(R Z749 u16 16),(R Z5481 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1577 23),Z7078,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2555 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z1022,Z5903,Z1022,Z1022⟩,⟨Z1880,Z7440,Z1880,Z1880⟩,(R u56 Z2847 56),(R Z4536 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4601 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,Z6082,Z1093,Z1093⟩,⟨Z1950,Z7508,Z1950,Z1950⟩,(R u126 Z2979 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z5151 u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1292,Z6478,Z1292,Z1292⟩,(R u109 (R u107 Z2141 107) 109),Z3491⟩,⟨⟨Z466,Z5356,Z466,Z466⟩,⟨(R u28 (R Z1434 u12 12) 28),Z6849,(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,(R u45 Z2338 45),Z3758⟩,⟨⟨Z924,(R (R Z5612 u96 96) u112 112),Z924,Z924⟩,⟨Z1746,Z7202,Z1746,Z1746⟩,(R u60 (R u56 Z2646 56) 60),(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5064 u78 78) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,Z6182,Z1138,Z1138⟩,⟨Z1984,Z7654,Z1984,Z1984⟩,(R (R Z3127 u62 62) u63 63)⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z5198 u79 79) u96 96),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u28 Z1318 28),Z6606,(R u28 Z1318 28),(R u28 Z1318 28)⟩,(R u43 Z2212 43),Z3555⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5403 u112 112),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1498,Z6906,Z1498,Z1498⟩,(R u49 Z2505 49),Z3826⟩,⟨⟨(R Z985 u87 87),(R Z5675 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1789 43),Z7276,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2708 113),(R Z4338 u22 22)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5090 u22 22) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u23 Z1156 23),Z6326,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2021,Z7721,Z2021,Z2021⟩,Z3322⟩,⟨⟨(R Z322 u8 8),(R Z5250 u79 79),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1350,Z6690,Z1350,Z1350⟩,(R u107 Z2234 107),Z3615⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R (R Z5454 u22 22) u96 96),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R (R Z1541 u22 22) u62 62),Z6979,(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,(R u49 Z2527 49),(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z1002,(R Z5754 u96 96),Z1002,Z1002⟩,⟨Z1858,Z7425,Z1858,Z1858⟩,(R Z2783 u120 120),(R Z4476 u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5127 u78 78),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u23 Z1206 23),Z6402,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2055 56),Z7834,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3380⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5314 u22 22),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1398,Z6787,Z1398,Z1398⟩,(R u45 Z2309 45),Z3672⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5588 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,Z7111,Z1584,Z1584⟩,Z2574,(R Z4166 u78 78)⟩,⟨⟨Z1031,Z5974,Z1031,Z1031⟩,⟨Z1886,Z7459,Z1886,Z1886⟩,(R u56 Z2856 56),(R Z4556 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4629 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z6102,Z1124,Z1124⟩,⟨Z1959,Z7548,Z1959,Z1959⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z5159 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1301,Z6502,Z1301,Z1301⟩,Z2175,Z3498⟩,⟨⟨(R Z483 u12 12),Z5364,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1470,Z6857,Z1470,Z1470⟩,(R u45 (R u43 Z2383 43) 45),Z3762⟩,⟨⟨Z931,(R Z5627 u112 112),Z931,Z931⟩,⟨Z1756,Z7225,Z1756,Z1756⟩,Z2670,Z4288⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,Z6202,Z1143,Z1143⟩,⟨Z1991,Z7660,Z1991,Z1991⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u72 Z277 72),(R (R Z5211 u22 22) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1322 28),Z6630,(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u43 Z2218 43),Z3572⟩,⟨⟨(R u107 Z558 107),(R Z5434 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,Z6935,Z1509,Z1509⟩,(R u113 Z2509 113),Z3831⟩,⟨⟨Z990,(R Z5693 u112 112),Z990,Z990⟩,⟨(R u107 Z1815 107),Z7288,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2726 113),(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5094 u22 22) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1160 23),Z6342,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2035,Z7772,Z2035,Z2035⟩,Z3328⟩,⟨⟨(R u72 Z380 72),(R (R Z5258 u79 79) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1354 u92 92),Z6726,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R u107 Z2241 107) u111 111),Z3619⟩,⟨⟨(R Z692 u16 16),(R Z5458 u22 22),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u126 Z1552 126),Z7017,(R u126 Z1552 126),(R u126 Z1552 126)⟩,(R u49 Z2531 49),(R Z4138 u78 78)⟩,⟨⟨(R u28 Z1006 28),(R Z5762 u96 96),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1864,Z7429,Z1864,Z1864⟩,(R u56 (R u23 Z2797 23) 56),(R Z4495 u112 112)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5131 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1239 72),Z6422,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u56 Z2063 56),Z3417⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5319 u22 22),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1408 u92 92),Z6798,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2314 109),Z3688⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5592,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z7140,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,(R u113 Z2602 113),(R Z4204 u79 79)⟩,⟨⟨Z1038,Z6006,Z1038,Z1038⟩,⟨Z1890,Z7474,Z1890,Z1890⟩,(R (R u56 Z2865 56) u64 64),(R Z4560 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4566 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1067 u22 22),Z6034,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1925 109),Z7483,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u76 Z182 76),(R Z5140 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1278,Z6442,Z1278,Z1278⟩,(R u72 Z2088 72),Z3460⟩,⟨⟨(R u65 Z434 65),Z5345,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z6820,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,(R u109 Z2326 109),Z3715⟩,⟨⟨(R Z906 u22 22),Z5601,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1678,Z7161,Z1678,Z1678⟩,(R u113 Z2614 113),(R (R Z4214 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4676 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z6126,Z1129,Z1129⟩,⟨Z1967,Z7600,Z1967,Z1967⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u65 Z239 65),(R Z5172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z6570,Z1307,Z1307⟩,Z2200,Z3521⟩,⟨⟨(R u76 Z500 76),(R Z5373 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1487,Z6871,Z1487,Z1487⟩,(R (R Z2458 u16 16) u64 64),Z3773⟩,⟨⟨Z960,Z5655,Z960,Z960⟩,⟨Z1774,Z7236,Z1774,Z1774⟩,(R (R Z2680 u120 120) u124 124),(R Z4323 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5078 u78 78) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1149 23),Z6222,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1996,Z7674,Z1996,Z1996⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R Z298 u78 78),(R Z5236 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,Z6654,Z1327,Z1327⟩,(R u43 Z2225 43),Z3589⟩,⟨⟨(R u76 Z606 76),(R Z5443 u22 22),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1518 u125 125),Z6957,(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2515 113),Z3863⟩,⟨⟨Z995,(R (R Z5712 u96 96) u112 112),Z995,Z995⟩,⟨(R u107 Z1830 107),Z7406,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u126 Z2768 126),Z4446⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5116 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1165 23),Z6370,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z2047 u111 111),Z7783,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3357⟩,⟨⟨(R u72 Z385 72),(R (R Z5270 u79 79) u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1360,Z6758,Z1360,Z1360⟩,(R u60 (R u43 Z2248 43) 60),Z3637⟩,⟨⟨(R Z746 u16 16),(R (R Z5467 u22 22) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,Z7049,Z1573,Z1573⟩,(R u113 Z2552 113),(R Z4146 u78 78)⟩,⟨⟨Z1018,(R Z5802 u112 112),Z1018,Z1018⟩,⟨Z1876,Z7437,Z1876,Z1876⟩,(R u56 Z2843 56),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4592,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u87 87),Z6058,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1939,Z7505,Z1939,Z1939⟩,(R u60 Z2960 60)⟩,⟨⟨Z194,(R (R Z5148 u78 78) u96 96),Z194,Z194⟩,⟨Z1284,Z6466,Z1284,Z1284⟩,(R u109 (R u107 Z2129 107) 109),Z3465⟩,⟨⟨(R u65 Z449 65),(R Z5353 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z6824,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,(R u45 Z2333 45),Z3735⟩,⟨⟨Z921,(R Z5609 u96 96),Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7191,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2628,(R (R Z4233 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5061 u78 78) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z6158,Z1134,Z1134⟩,⟨Z1976,Z7641,Z1976,Z1976⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z265,(R Z5195 u79 79),Z265,Z265⟩,⟨(R u28 Z1311 28),Z6586,(R u28 Z1311 28),(R u28 Z1311 28)⟩,Z2204,Z3536⟩,⟨⟨(R u43 Z525 43),(R (R Z5377 u96 96) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1494,Z6878,Z1494,Z1494⟩,(R u49 Z2499 49),Z3816⟩,⟨⟨Z982,(R Z5665 u96 96),Z982,Z982⟩,⟨Z1781,Z7246,Z1781,Z1781⟩,(R u49 Z2687 49),(R (R Z4330 u22 22) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5082 u78 78),Z88,Z88⟩,⟨(R u23 Z1153 23),Z6306,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2017,Z7703,Z2017,Z2017⟩,Z3319⟩,⟨⟨(R u23 Z317 23),(R (R Z5242 u79 79) u112 112),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1341,Z6674,Z1341,Z1341⟩,(R u107 Z2230 107),Z3603⟩,⟨⟨(R u45 Z634 45),(R Z5447 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1525,Z6976,Z1525,Z1525⟩,Z2522,Z3875⟩,⟨⟨Z999,Z5732,Z999,Z999⟩,⟨Z1850,Z7417,Z1850,Z1850⟩,(R u126 Z2778 126),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5120 u78 78),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u23 Z1170 23),Z6386,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2051,Z7791,Z2051,Z2051⟩,Z3375⟩,⟨⟨(R u72 Z389 72),(R (R Z5287 u79 79) u112 112),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u28 Z1365 28),Z6782,(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R u107 (R u76 Z2277 76) 107),Z3654⟩,⟨⟨Z750,(R Z5482 u22 22),Z750,Z750⟩,⟨Z1578,Z7089,Z1578,Z1578⟩,(R u113 Z2556 113),(R Z4156 u78 78)⟩,⟨⟨Z1025,Z5907,Z1025,Z1025⟩,⟨Z1882,Z7441,Z1882,Z1882⟩,(R u56 Z2850 56),(R Z4553 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4603 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1094 u87 87),Z6086,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1953,Z7520,Z1953,Z1953⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1293,Z6482,Z1293,Z1293⟩,Z2155,Z3493⟩,⟨⟨Z477,Z5357,Z477,Z477⟩,⟨Z1466,Z6850,Z1466,Z1466⟩,(R u109 Z2360 109),Z3759⟩,⟨⟨Z926,Z5619,Z926,Z926⟩,⟨Z1748,Z7204,Z1748,Z1748⟩,(R u56 Z2647 56),(R Z4254 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5065 u78 78) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z6186,Z1139,Z1139⟩,⟨Z1986,Z7655,Z1986,Z1986⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R Z272 u22 22),(R (R Z5203 u79 79) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u28 Z1319 28),Z6614,(R u28 Z1319 28),(R u28 Z1319 28)⟩,(R u43 Z2213 43),Z3557⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5431 u22 22),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1503,Z6910,Z1503,Z1503⟩,(R u113 Z2506 113),Z3827⟩,⟨⟨Z986,Z5681,Z986,Z986⟩,⟨(R u43 Z1792 43),Z7281,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2714 113),(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5091 u22 22) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1157 23),Z6330,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2028,Z7725,Z2028,Z2028⟩,Z3323⟩,⟨⟨(R u72 Z330 72),(R Z5251 u79 79),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1351,Z6702,Z1351,Z1351⟩,(R u107 Z2238 107),Z3616⟩,⟨⟨Z677,(R Z5455 u22 22),Z677,Z677⟩,⟨(R (R Z1544 u22 22) u62 62),Z6980,(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,(R u49 Z2528 49),(R (R Z4124 u78 78) u79 79)⟩,⟨⟨(R u28 Z1003 28),(R Z5755 u96 96),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1861,Z7426,Z1861,Z1861⟩,Z2787,Z4488⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z5128 u78 78) u96 96),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6406,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2057 56),Z7849,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5315 u22 22),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1399,Z6788,Z1399,Z1399⟩,(R u45 Z2310 45),Z3680⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5589,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1586 23),Z7112,(R u23 Z1586 23),(R u23 Z1586 23)⟩,Z2575,(R Z4168 u78 78)⟩,⟨⟨Z1034,Z5978,Z1034,Z1034⟩,⟨Z1887,Z7468,Z1887,Z1887⟩,(R u56 Z2859 56),(R Z4557 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4631 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z6110,Z1125,Z1125⟩,⟨Z1962,Z7552,Z1962,Z1962⟩,Z2999⟩,⟨⟨(R u65 Z231 65),(R (R Z5160 u78 78) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1302,Z6506,Z1302,Z1302⟩,Z2176,Z3500⟩,⟨⟨Z484,Z5365,Z484,Z484⟩,⟨Z1471,Z6863,Z1471,Z1471⟩,(R u45 (R u43 Z2393 43) 45),Z3763⟩,⟨⟨Z932,Z5632,Z932,Z932⟩,⟨Z1768,Z7227,Z1768,Z1768⟩,(R (R Z2675 u120 120) u124 124),(R Z4293 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5073 u22 22) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,Z6206,Z1144,Z1144⟩,⟨Z1992,Z7667,Z1992,Z1992⟩,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5212 u22 22) u79 79) u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1323 28),Z6634,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u43 Z2219 43),Z3575⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5435 u22 22),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1514 u125 125),Z6941,(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u113 Z2511 113),Z3854⟩,⟨⟨(R u28 Z991 28),(R Z5708 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u107 Z1818 107),Z7399,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2731 u125 125),(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5095 u22 22) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1161 23),Z6350,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2041,Z7776,Z2041,Z2041⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5262 u79 79),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1355 u92 92),Z6727,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u43 Z2243 43),Z3620⟩,⟨⟨(R Z693 u16 16),(R (R Z5459 u22 22) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 Z1554 126),Z7018,(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u49 Z2532 49),(R Z4140 u78 78)⟩,⟨⟨(R u28 Z1007 28),(R (R Z5763 u96 96) u112 112),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1866,Z7430,Z1866,Z1866⟩,(R u127 Z2827 127),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5132 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z6426,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,(R u56 Z2066 56),Z3451⟩,⟨⟨(R u72 Z398 72),(R (R Z5322 u22 22) u112 112),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1409 u92 92),Z6800,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2315 109),Z3707⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5593 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u28 Z1626 28),Z7141,(R u28 Z1626 28),(R u28 Z1626 28)⟩,(R u113 Z2603 113),(R Z4206 u79 79)⟩,⟨⟨(R Z1039 u92 92),Z6007,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z1892 45),Z7475,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 Z2866 56) u64 64),(R Z4561 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4568 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z6046,Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z7486,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5141 u78 78),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1279,Z6450,Z1279,Z1279⟩,(R (R Z2096 u112 112) u120 120),Z3462⟩,⟨⟨(R u65 Z437 65),Z5346,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1418 28),Z6821,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3716⟩,⟨⟨Z907,Z5602,Z907,Z907⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7167,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2616 113),(R (R Z4216 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5057 u78 78) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z6134,Z1131,Z1131⟩,⟨Z1970,Z7601,Z1970,Z1970⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z244,(R (R Z5173 u78 78) u112 112),Z244,Z244⟩,⟨(R u28 Z1308 28),Z6574,(R u28 Z1308 28),(R u28 Z1308 28)⟩,Z2201,Z3522⟩,⟨⟨(R u76 Z501 76),(R Z5374 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1488,Z6872,Z1488,Z1488⟩,(R (R Z2459 u16 16) u64 64),Z3774⟩,⟨⟨Z970,(R Z5658 u112 112),Z970,Z970⟩,⟨Z1778,Z7239,Z1778,Z1778⟩,Z2681,(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5079 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1150 23),Z6226,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2008,Z7675,Z2008,Z2008⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z300,(R (R Z5237 u79 79) u96 96),Z300,Z300⟩,⟨Z1338,Z6658,Z1338,Z1338⟩,(R u107 Z2226 107),Z3598⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z5444 u22 22) u96 96),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1519,Z6973,Z1519,Z1519⟩,(R u113 Z2516 113),Z3866⟩,⟨⟨Z996,Z5717,Z996,Z996⟩,⟨Z1833,Z7407,Z1833,Z1833⟩,(R u126 Z2769 126),Z4448⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5117 u78 78) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1166 23),Z6374,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2048 u111 111),Z7784,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3359⟩,⟨⟨(R u72 Z386 72),(R (R Z5271 u79 79) u96 96),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u28 Z1361 28),Z6762,(R u28 Z1361 28),(R u28 Z1361 28)⟩,(R u60 (R u43 Z2250 43) 60),Z3639⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5468 u22 22) u96 96) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1574 23),Z7070,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2553 113),(R Z4148 u78 78)⟩,⟨⟨Z1019,(R Z5823 u112 112),Z1019,Z1019⟩,⟨Z1877,Z7438,Z1877,Z1877⟩,(R u56 Z2844 56),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u87 87),Z6066,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1943,Z7506,Z1943,Z1943⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5149 u78 78) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1286,Z6470,Z1286,Z1286⟩,(R u109 (R u107 Z2139 107) 109),Z3488⟩,⟨⟨Z455,Z5354,Z455,Z455⟩,⟨(R u60 (R u28 Z1428 28) 60),Z6833,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,(R u45 Z2334 45),Z3737⟩,⟨⟨Z922,(R Z5610 u96 96),Z922,Z922⟩,⟨Z1731,Z7193,Z1731,Z1731⟩,(R u60 (R u56 Z2633 56) 60),(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5062 u78 78) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,Z6174,Z1135,Z1135⟩,⟨Z1981,Z7652,Z1981,Z1981⟩,(R u45 Z3124 45)⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z5196 u79 79),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1313,Z6590,Z1313,Z1313⟩,Z2205,Z3543⟩,⟨⟨(R u43 Z530 43),(R Z5385 u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1495,Z6889,Z1495,Z1495⟩,(R u49 Z2500 49),Z3817⟩,⟨⟨(R Z983 u87 87),(R Z5666 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1782,Z7261,Z1782,Z1782⟩,(R u49 Z2688 49),(R (R Z4331 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5083 u78 78) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1154 23),Z6314,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2018,Z7710,Z2018,Z2018⟩,Z3320⟩,⟨⟨(R u23 Z319 23),(R Z5247 u79 79),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1342,Z6678,Z1342,Z1342⟩,(R u107 Z2232 107),Z3613⟩,⟨⟨(R u109 Z663 109),(R Z5448 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1531,Z6977,Z1531,Z1531⟩,(R u49 Z2525 49),Z3881⟩,⟨⟨(R u28 Z1000 28),(R Z5738 u112 112),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1853,Z7421,Z1853,Z1853⟩,Z2779,Z4472⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5121 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1173 23),Z6390,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2052 56),Z7792,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3376⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5293 u79 79) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1386,Z6784,Z1386,Z1386⟩,(R u45 Z2299 45),Z3656⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5489 u22 22) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1580 23),Z7101,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2557 113),(R Z4158 u78 78)⟩,⟨⟨Z1027,Z5958,Z1027,Z1027⟩,⟨Z1884,Z7442,Z1884,Z1884⟩,(R u56 Z2852 56),(R Z4554 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4604 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,Z6090,Z1122,Z1122⟩,⟨Z1955,Z7534,Z1955,Z1955⟩,(R u126 Z2990 126)⟩,⟨⟨(R u65 Z225 65),(R Z5157 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1296,Z6486,Z1296,Z1296⟩,Z2170,Z3495⟩,⟨⟨Z478,(R Z5358 u112 112),Z478,Z478⟩,⟨Z1467,Z6851,Z1467,Z1467⟩,(R u126 (R u109 Z2361 109) 126),Z3760⟩,⟨⟨Z927,(R Z5620 u112 112),Z927,Z927⟩,⟨Z1754,Z7212,Z1754,Z1754⟩,(R u60 Z2648 60),(R Z4274 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5066 u78 78) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z6190,Z1140,Z1140⟩,⟨Z1988,Z7656,Z1988,Z1988⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5209 u22 22) u79 79),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u28 Z1320 28),Z6618,(R u28 Z1320 28),(R u28 Z1320 28)⟩,(R u43 Z2214 43),Z3559⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5432 u22 22),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1504,Z6915,Z1504,Z1504⟩,(R u113 Z2507 113),Z3829⟩,⟨⟨(R Z988 u87 87),(R Z5682 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1793 43),Z7285,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2719 113),Z4424⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5092 u22 22) u78 78) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1158 23),Z6334,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2032,Z7728,Z2032,Z2032⟩,Z3324⟩,⟨⟨(R u72 Z333 72),(R Z5252 u79 79),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1352,Z6719,Z1352,Z1352⟩,(R u107 Z2239 107),Z3617⟩,⟨⟨Z688,(R Z5456 u22 22),Z688,Z688⟩,⟨(R (R Z1545 u22 22) u62 62),Z6990,(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,(R u49 Z2529 49),(R Z4126 u78 78)⟩,⟨⟨(R u28 Z1004 28),(R (R Z5756 u96 96) u112 112),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1862,Z7427,Z1862,Z1862⟩,(R u56 (R u23 Z2791 23) 56),(R Z4493 u112 112)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5129 u78 78),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6414,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,Z2060,Z3412⟩,⟨⟨(R u72 Z395 72),(R Z5316 u22 22),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1401,Z6789,Z1401,Z1401⟩,(R u45 Z2311 45),Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5590,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1589 23),Z7113,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2579 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z1036 u92 92),Z5986,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1888,Z7469,Z1888,Z1888⟩,(R (R u56 Z2861 56) u64 64),(R Z4558 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,Z6114,Z1126,Z1126⟩,⟨Z1963,Z7554,Z1963,Z1963⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u65 Z232 65),(R Z5165 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z6518,Z1304,Z1304⟩,Z2177,Z3501⟩,⟨⟨(R u76 Z488 76),Z5366,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1472,Z6865,Z1472,Z1472⟩,(R u45 (R u43 Z2395 43) 45),Z3764⟩,⟨⟨Z933,(R Z5633 u112 112),Z933,Z933⟩,⟨Z1771,Z7230,Z1771,Z1771⟩,(R (R Z2676 u120 120) u124 124),(R Z4295 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5075 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,Z6210,Z1145,Z1145⟩,⟨Z1993,Z7668,Z1993,Z1993⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u72 Z286 72),(R (R Z5214 u22 22) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1324,Z6638,Z1324,Z1324⟩,(R u43 Z2222 43),Z3581⟩,⟨⟨(R u76 Z593 76),(R Z5436 u22 22),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1515 u125 125),Z6942,(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u113 Z2512 113),Z3859⟩,⟨⟨Z992,(R Z5709 u96 96),Z992,Z992⟩,⟨(R u107 Z1819 107),Z7400,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2734,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5096 u22 22) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1162 23),Z6354,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2043 u111 111),Z7777,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3351⟩,⟨⟨(R u72 Z382 72),(R (R Z5263 u79 79) u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1356 u92 92),Z6736,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u43 Z2244 43),Z3632⟩,⟨⟨(R Z694 u16 16),(R (R Z5464 u22 22) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 Z1563 126),Z7022,(R u126 Z1563 126),(R u126 Z1563 126)⟩,(R u113 Z2549 113),(R Z4142 u78 78)⟩,⟨⟨Z1008,(R Z5768 u96 96),Z1008,Z1008⟩,⟨Z1867,Z7432,Z1867,Z1867⟩,(R u127 Z2830 127),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5133 u78 78) u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,Z6430,Z1254,Z1254⟩,Z2076,Z3452⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z5341,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R Z1410 u92 92),Z6801,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2317 109),Z3708⟩,⟨⟨Z883,(R Z5598 u96 96),Z883,Z883⟩,⟨(R u28 Z1630 28),Z7154,(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R u113 Z2604 113),(R Z4208 u79 79)⟩,⟨⟨(R Z1040 u92 92),Z6010,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u45 Z1899 45),Z7476,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2902 49),(R Z4562 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22726 ok22726)
