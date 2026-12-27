import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s14339 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 122606687879206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015777091751) (lf 1892455) (lf 1008906378532012067)) (node (node (lf 711647915559436422) (lf 828753601639153702) (lf 711647915559436422) (lf 711647915559436422)) (lf 8412670170696942895236) (lf 8523800631) (lf 1135017067461279768)) (node (lf 7969714099905612644488) (lf 114912724066449) (lf 3244331) (lf 138553498271784)) (node (lf 57727112241189) (lf 614427) (lf 3441023) (lf 17047715966))) (node (node (node (lf 10000375941) (lf 1071979317867429924) (lf 10000375941) (lf 10000375941)) (lf 8120639529) (lf 66527500738601) (lf 83572547584016)) (node (node (lf 114909770817679) (lf 1071961175657136190) (lf 114909770817679) (lf 114909770817679)) (lf 99135754527527676485877768) (lf 16980598971) (lf 12483543070)) (node (lf 1302559) (lf 102762974726248130400632900) (lf 3506497) (lf 123157785968736)) (node (lf 163834346430498) (lf 6510321749) (lf 13087522846) (lf 123157785542752))) (node (node (node (lf 40133852274697) (lf 1004410481391730744) (lf 40133852274697) (lf 40133852274697)) (lf 8523341879) (lf 1639370194860933196) (lf 1144008873016803344)) (node (lf 1677893651) (lf 100344827939109294114947084) (lf 2072801) (lf 14227767336)) (node (lf 123156108132504) (lf 1827033) (lf 3440993) (lf 113261912113206)) (node (lf 11879686289) (lf 778271) (lf 1409187) (lf 1004407179635572744))) (node (node (node (lf 5167521805) (lf 6494001586253917896712) (lf 5167521805) (lf 5167521805)) (lf 1597507) (lf 7852679219) (lf 1008900884732313624)) (node (lf 12282175639) (lf 8781650092016033906830) (lf 3391773) (lf 113262180548648)) (node (lf 1315106069256880132) (lf 8120967257) (lf 3211631) (lf 16913072200)) (node (lf 99517816152213) (lf 1925315) (lf 13691805772) (lf 1071979316256817164)))) (node (node (node (node (lf 1204363) (lf 122608298491966) (lf 1204363) (lf 1204363)) (lf 9076653869361651925158) (lf 6912794663) (lf 1144021519950659638)) (node (node (lf 927828394321764486) (lf 1044931881311469616) (lf 927828394321764486) (lf 927828394321764486)) (lf 13893181639) (lf 1144050111280365750) (lf 10603528222)) (node (lf 7969822190145161560200) (lf 15101206729) (lf 3162419) (lf 1523884)) (node (lf 31338833174537) (lf 1810643) (lf 9663963152) (lf 1144026467618766924))) (node (node (node (lf 13221798021) (lf 1044957720237375526) (lf 13221798021) (lf 13221798021)) (lf 12416630964) (lf 15638241481) (lf 9664004112)) (node (node (lf 114909770817677) (lf 855774096402137124) (lf 114909770817677) (lf 114909770817677)) (lf 8560262142083443769480) (lf 16980549853) (lf 16912728094)) (node (lf 10551960982613777399822) (lf 9003002018649834406084) (lf 3457353) (lf 1523892)) (node (lf 1053936882281627786) (lf 761941) (lf 1597480) (lf 1135020369485873228))) (node (node (node (lf 84122371432581) (lf 1071979319209607224) (lf 84122371432581) (lf 84122371432581)) (lf 140200551866551) (lf 1648386740300103758) (lf 116557896908816)) (node (lf 117108257235091) (lf 936861435992506508) (lf 3293443) (lf 17046683688)) (node (lf 303139) (lf 2023635) (lf 3162467) (lf 16912924726)) (node (lf 11289920813158002606098) (lf 1826975) (lf 1474723) (lf 1004384090159480844))) (node (node (node (lf 112709673787525) (lf 8560081958509419560968) (lf 112709673787525) (lf 112709673787525)) (lf 1630403) (lf 2007157) (lf 109961363914776)) (node (lf 12282224791) (lf 44535523155985) (lf 3440927) (lf 16912957480)) (node (lf 1026915284114751620) (lf 8120901657) (lf 3375481) (lf 139651667968076)) (node (lf 134702591025301) (lf 8929278100447367282850) (lf 15033720928) (lf 1004399483456716814)))) (node (node (node (node (lf 2483101701) (lf 1004393987374891044) (lf 2483101701) (lf 2483101701)) (lf 9076653868811560468630) (lf 16040911015) (lf 918844288233209928)) (node (node (lf 44533509398543) (lf 855785095008075832) (lf 44533509398543) (lf 44533509398543)) (lf 1646665) (lf 13872496543863466033208) (lf 927828389891735582)) (node (lf 10671579283) (lf 8265082710607389065360) (lf 3326259) (lf 1409144)) (node (lf 26940786647049) (lf 1827019) (lf 10201096216) (lf 138550948839478))) (node (node (node (lf 2617368583) (lf 1004403883784994864) (lf 2617368583) (lf 2617368583)) (lf 855786745484361882) (lf 8255299691) (lf 927820693310341136)) (node (node (lf 7674638256168252850312) (lf 8560118003799113007142) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 13758980235) (lf 14093884496544902398014) (lf 102265185566750)) (node (lf 8191210140627843104910) (lf 729159) (lf 3457359) (lf 14228553812)) (node (lf 95119232770189) (lf 16980386013) (lf 13087703080) (lf 1004379691844468744))) (node (node (node (lf 1138699) (lf 1071979319612260414) (lf 1138699) (lf 1138699)) (lf 1144019321196298398) (lf 1958121) (lf 139647641436176)) (node (lf 2080579607) (lf 100949364644900102929465414) (lf 3490065) (lf 139650057355304)) (node (lf 1351843) (lf 1826967) (lf 3309923) (lf 13825949774)) (node (lf 133602945179827) (lf 1585320401457348688) (lf 12215148598) (lf 1004399483322499084))) (node (node (node (lf 17043571204107) (lf 8560117987306438590472) (lf 17043571204107) (lf 17043571204107)) (lf 117111747322053) (lf 139104664576181) (lf 10201530392)) (node (lf 10330428896601853558792) (lf 53331750395921) (lf 3178789) (lf 1144026463994478632)) (node (lf 127005875298439) (lf 15101272265) (lf 3473785) (lf 14228062292)) (node (lf 1098979476296319124) (lf 7315693605) (lf 1597560) (lf 1004417075643023374)))) (node (node (node (node (lf 4630814725) (lf 1004407181514620964) (lf 4630814725) (lf 4630814725)) (lf 8120639543) (lf 1908841) (lf 1144026468625399884)) (node (node (lf 10035389090457605750796) (lf 101165808058424) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 57729259970569) (lf 8523833459) (lf 819749700785061918)) (node (lf 12550627467) (lf 1990867) (lf 3350935) (lf 139650057732222)) (node (lf 31339370061833) (lf 1663131) (lf 138551552573464) (lf 1008918479200059468))) (node (node (node (lf 11208351879) (lf 122607358541872) (lf 11208351879) (lf 11208351879)) (lf 1126002723126591642) (lf 15772246187) (lf 1143993478645350416)) (node (lf 3422740499) (lf 59928820162573) (lf 9408965512754617893054) (lf 1523752)) (node (lf 123705863954585) (lf 974919) (lf 3440987) (lf 17047126142)) (node (lf 96768634421388) (lf 1135030266232471756) (lf 116553870237736) (lf 1004393985495842824))) (node (node (node (lf 11476787339) (lf 1071984269629177960) (lf 11476787339) (lf 11476787339)) (lf 516153) (lf 1908913) (lf 10200875032)) (node (lf 3691241495) (lf 8781650092566125297862) (lf 3424537) (lf 1008906378532012072)) (node (lf 1351717) (lf 6510288981) (lf 3178861) (lf 2064570)) (node (lf 133603213631667) (lf 1892581) (lf 1523875) (lf 1004410478438940684))) (node (node (node (lf 113809185431687) (lf 792721504743063564) (lf 113809185431687) (lf 113809185431687)) (lf 125908377247941) (lf 134705544077493) (lf 1135007171856482328)) (node (lf 88520954912905) (lf 14027448521) (lf 3162407) (lf 1144027563506122792)) (node (lf 1035927981061849222) (lf 1007709) (lf 3219847) (lf 16913268832)) (node (lf 93696104730989123407855654) (lf 16443580645) (lf 2064579) (lf 1004403881905946644))))) (node (node (node (node (node (lf 1597573) (lf 122607358967856) (lf 1597573) (lf 1597573)) (lf 105015642841255) (lf 7449944167) (lf 1008906383028650038)) (node (node (lf 7600770206283894702214) (lf 801737501433020464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8412670172895966150788) (lf 16577880247) (lf 1135020365996212248)) (node (lf 7969822190145161576596) (lf 15101206733) (lf 3178801) (lf 1144037459110920232)) (node (lf 31339370061863) (lf 1007643) (lf 3473791) (lf 123157786034272))) (node (node (node (lf 13221601413) (lf 1004399485067329574) (lf 13221601413) (lf 13221601413)) (lf 8120639513) (lf 66527500509225) (lf 1134990678644949008)) (node (node (lf 88520417976457) (lf 127554087125096) (lf 88520417976457) (lf 88520417976457)) (lf 128106595131529) (lf 17114816699) (lf 116558836432926)) (node (lf 17044242358287) (lf 102762089264516544363790356) (lf 3522881) (lf 1144024268058640456)) (node (lf 1342130965958639626) (lf 6510321741) (lf 327715) (lf 139650460008568))) (node (node (node (lf 40134926082057) (lf 1004417078461595704) (lf 40134926082057) (lf 40134926082057)) (lf 8523341855) (lf 200118431989836) (lf 12080775184)) (node (lf 5704458261) (lf 100344827939107644646129676) (lf 17047716064) (lf 15033172008)) (node (lf 123156108132496) (lf 1777863) (lf 3490145) (lf 116560447045686)) (node (lf 1466419) (lf 1843423) (lf 139649520787582) (lf 1044957718224109576))) (node (node (node (lf 95117487743115) (lf 6789149491433807593480) (lf 95117487743115) (lf 95117487743115)) (lf 565315) (lf 7986896947) (lf 12080840728)) (node (lf 10671546515) (lf 1712209) (lf 3440925) (lf 116560715481128)) (node (lf 99517413499013) (lf 6510288921) (lf 3482023) (lf 139651399532616)) (node (lf 134702322573477) (lf 1925283) (lf 13826023502) (lf 122606285078542)))) (node (node (node (node (lf 1335435) (lf 122609506451536) (lf 1335435) (lf 1335435)) (lf 9076653869361651925142) (lf 16040927463) (lf 109963645616163)) (node (node (lf 927828394254614662) (lf 828760198708920370) (lf 927828394254614662) (lf 927828394254614662)) (lf 13490512007) (lf 66528306077753) (lf 819741997224230942)) (node (lf 1269787) (lf 123709085524113) (lf 3195187) (lf 13423181896)) (node (lf 57728185999399) (lf 1810635) (lf 9664225296) (lf 123157382889568))) (node (node (node (lf 7231862348606289805445) (lf 1071979318001647654) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416630936) (lf 128108541542600) (lf 819734300642836496)) (node (node (lf 97317584773257) (lf 6789194543922755797030) (lf 97317584773257) (lf 97317584773257)) (lf 8560262142083443753096) (lf 139105000128732) (lf 139648580960286)) (node (lf 10551960982613777367054) (lf 8117540287063797563540) (lf 3391821) (lf 13423247432)) (node (lf 1053944578863022218) (lf 761933) (lf 12079923235) (lf 1144030862041350228))) (node (node (node (lf 110511187370117) (lf 1004410481794383934) (lf 110511187370117) (lf 110511187370117)) (lf 140200551866527) (lf 16040911055) (lf 123154966773776)) (node (lf 99516071190661) (lf 990906280989769868) (lf 3350935) (lf 100067638165544)) (node (lf 319523) (lf 1728663) (lf 3195235) (lf 139650191573046)) (node (lf 1378164161560985618) (lf 1843297) (lf 1474627) (lf 122606285062156))) (node (node (node (lf 112711552868493) (lf 6789203534629336137736) (lf 112711552868493) (lf 112711552868493)) (lf 1663171) (lf 66528306159701) (lf 113259898847256)) (node (lf 12282159239) (lf 53331750412361) (lf 3473695) (lf 139650460008488)) (node (lf 10847144912192706764834) (lf 15101272277) (lf 3408249) (lf 16913121358)) (node (lf 134702322458773) (lf 7315726437) (lf 15033172035) (lf 1004403881503293454)))) (node (node (node (node (lf 2483134469) (lf 1004399484933111844) (lf 2483134469) (lf 2483134469)) (lf 1515577) (lf 16577781927) (lf 927851487487967304)) (node (node (lf 26939175837705) (lf 882806692772347960) (lf 26939175837705) (lf 26939175837705)) (lf 57729259987013) (lf 13872496543862660726840) (lf 1008893184392364062)) (node (lf 10671579275) (lf 696403) (lf 3359031) (lf 2064556)) (node (lf 57727649128485) (lf 2056415) (lf 13087473688) (lf 1144016572148334646))) (node (node (node (lf 4765048839) (lf 1004407182319927344) (lf 4765048839) (lf 4765048839)) (lf 1126004372998078634) (lf 7449960523) (lf 1008885487810969616)) (node (node (lf 7674638256168252833928) (lf 828755797172748330) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1679437) (lf 14093884496544365527102) (lf 1409064)) (node (lf 8191210140627843072142) (lf 974937) (lf 3391829) (lf 15033860192)) (node (lf 97318390243469) (lf 14832804045) (lf 112155286634531) (lf 1004380791356112904))) (node (node (node (lf 2885804043) (lf 1099000917376532542) (lf 2885804043) (lf 2885804043)) (lf 139650796044446) (lf 1958097) (lf 8264961079325340647440)) (node (lf 3691192343) (lf 100948774286038799349235726) (lf 3522833) (lf 918834384642424872)) (node (lf 1368227) (lf 1630359) (lf 3342691) (lf 14228602964)) (node (lf 102816485367955) (lf 1585320401457315920) (lf 12214362166) (lf 1004403881369075724))) (node (node (node (lf 43432789811215) (lf 828737105475076104) (lf 43432789811215) (lf 43432789811215)) (lf 112713432342661) (lf 134706483601589) (lf 16912678936)) (node (lf 10330573028832560988180) (lf 53331750363153) (lf 3195173) (lf 1008919572671741992)) (node (lf 100066766635142) (lf 15101272217) (lf 3506553) (lf 16913170516)) (node (lf 1098979476296204436) (lf 7852564549) (lf 2064419) (lf 122605076840462)))) (node (node (node (node (lf 10000343173) (lf 1004417077119418404) (lf 10000343173) (lf 10000343173)) (lf 31339772715033) (lf 66527500755017) (lf 1008922875703066708)) (node (node (lf 10035389090457605750792) (lf 936853186835775550) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 99135754527527676485877828) (lf 8523833451) (lf 1008900885134966814)) (node (lf 221197) (lf 1728659) (lf 3375425) (lf 900819992575541302)) (node (lf 57728186064937) (lf 2056347) (lf 1144021517937393688) (lf 138552156831820))) (node (node (node (lf 13356032135) (lf 1071979318672736304) (lf 13356032135) (lf 13356032135)) (lf 9224227823600260169882) (lf 1126030764498567338) (lf 11543904272)) (node (lf 3422773267) (lf 59928551661581) (lf 2089213) (lf 13422362664)) (node (lf 123705863954577) (lf 581655) (lf 3318163) (lf 12483739702)) (node (lf 1450033) (lf 794719) (lf 116561319460904) (lf 1004399483054063624))) (node (node (node (lf 13624500363) (lf 134155384815724) (lf 13624500363) (lf 13624500363)) (lf 516145) (lf 1712305) (lf 138548665974808)) (node (lf 10268893331) (lf 8191291231262545068174) (lf 3473689) (lf 138550679355432)) (node (lf 1315073083908046852) (lf 8120901717) (lf 3195245) (lf 17047175294)) (node (lf 8929061900174174208146) (lf 1876163) (lf 1523779) (lf 1004417075508805644))) (node (node (node (lf 113810124972175) (lf 738678309751390228) (lf 113810124972175) (lf 113810124972175)) (lf 117111747289221) (lf 2023543) (lf 102264782913560)) (node (lf 119307817394325) (lf 123709085573265) (lf 3211559) (lf 1008922871206674472)) (node (lf 26940786663461) (lf 761883) (lf 3416479) (lf 139653010145376)) (node (lf 93696104730989123407855638) (lf 15638241477) (lf 17046986878) (lf 1004407180440879124))))) (node (node (node (node (node (lf 1138823) (lf 116010826072120) (lf 1138823) (lf 1138823)) (lf 135802505322663) (lf 7047274535) (lf 1008906378532118582)) (node (node (lf 927820697673220230) (lf 828759099197292592) (lf 927820697673220230) (lf 927820697673220230)) (lf 5302198343) (lf 17114783927) (lf 1135023664531144728)) (node (lf 7969822186296669536392) (lf 123709085556881) (lf 3211569) (lf 1474732)) (node (lf 26940786663433) (lf 104576584825608356753915930) (lf 3506559) (lf 1008916279774150728))) (node (node (node (lf 11074183301) (lf 1004403883113906214) (lf 11074183301) (lf 11074183301)) (lf 66524279021593) (lf 13282128667113555558440) (lf 711647908646338576)) (node (node (lf 97316510998665) (lf 134151156957292) (lf 97316510998665) (lf 97316510998665)) (lf 7969930299079227113608) (lf 16846315707) (lf 123155906297886)) (node (lf 10551960965571011592206) (lf 102762974726248130400632852) (lf 3547567) (lf 1144026467081896012)) (node (lf 102815948431499) (lf 794717) (lf 1335336) (lf 8265096218100487585864))) (node (node (node (lf 84122371432583) (lf 1044957721445335096) (lf 84122371432583) (lf 84122371432583)) (lf 69823216672799) (lf 200118431940684) (lf 100065222246416)) (node (lf 5704425477) (lf 990906280989769924) (lf 3252619) (lf 983080)) (node (lf 1008894837821472912) (lf 2023641) (lf 3514795) (lf 123157516910646)) (node (lf 1378131176212152338) (lf 1827023) (lf 139651064365182) (lf 122604674187272))) (node (node (node (lf 112709673787531) (lf 8560036922513145774088) (lf 112709673787531) (lf 112709673787531)) (lf 581699) (lf 8255332403) (lf 100065759117336)) (node (lf 12282159251) (lf 44535523156041) (lf 3359007) (lf 123157785346088)) (node (lf 125906229502117) (lf 8120901705) (lf 3178869) (lf 123158993305676)) (node (lf 101716973625493) (lf 1990851) (lf 14228676692) (lf 1004392886386851854)))) (node (node (node (node (lf 1597579) (lf 14966587500) (lf 1597579) (lf 1597579)) (lf 9076626847213796245654) (lf 16577798375) (lf 123158390063200)) (node (node (lf 1187857) (lf 936846589766008882) (lf 1187857) (lf 1187857)) (lf 15503843527) (lf 13872496543863466164312) (lf 102265184911390)) (node (lf 253979) (lf 14027399313) (lf 3227955) (lf 13691617356)) (node (lf 57727112241161) (lf 2056413) (lf 13087408144) (lf 1008908583326974006))) (node (node (node (lf 1105927) (lf 1004407181917274154) (lf 1105927) (lf 1105927)) (lf 12416614552) (lf 7449976939) (lf 102264245387280)) (node (node (lf 6493974569610265067656) (lf 8560081975002093977638) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 5302231115) (lf 2089087) (lf 98966650683422)) (node (lf 8191075032088930599054) (lf 9003002018649834406036) (lf 3440973) (lf 13691682892)) (node (lf 97318390292645) (lf 15101305045) (lf 12080930856) (lf 138553498468448))) (node (node (node (lf 110511187435657) (lf 1044957721847988286) (lf 110511187435657) (lf 110511187435657)) (lf 140200551833759) (lf 17114718415) (lf 9664659472)) (node (lf 117110136316053) (lf 990906280989720716) (lf 3547567) (lf 112162266251304)) (node (lf 352291) (lf 1827015) (lf 3228003) (lf 13423296584)) (node (lf 102816619602099) (lf 12986944728738600517712) (lf 1597620) (lf 1004392886252634124))) (node (node (node (lf 918813498284261508) (lf 7010591485112017682440) (lf 918813498284261508) (lf 918813498284261508)) (lf 1613893) (lf 66528306045013) (lf 116558433779736)) (node (lf 1253401) (lf 53331750412305) (lf 3490079) (lf 1008918473160097832)) (node (lf 10847144904496058220550) (lf 14564368585) (lf 3424633) (lf 139651802185806)) (node (lf 828761849185206420) (lf 7852597349) (lf 15033983072) (lf 1004407180038225934)))) (node (node (node (node (lf 4630618117) (lf 1004400584444756004) (lf 4630618117) (lf 4630618117)) (lf 3825655849) (lf 15503777959) (lf 1144024269602144328)) (node (node (lf 44533509398537) (lf 936849888300892216) (lf 44533509398537) (lf 44533509398537)) (lf 57729259986953) (lf 13872496542763149099064) (lf 138549068627998)) (node (lf 12550660251) (lf 1745107) (lf 3424567) (lf 17047060606)) (node (lf 31338833158153) (lf 1826971) (lf 138548665933848) (lf 8265096208204882935862))) (node (node (node (lf 9597689991) (lf 1004417077924724784) (lf 9597689991) (lf 9597689991)) (lf 1126004372998078618) (lf 7449960491) (lf 79172890591248)) (node (node (lf 1204243) (lf 8560118009296671146032) (lf 1204243) (lf 1204243)) (lf 59928820162629) (lf 14093884494345342271550) (lf 1474600)) (node (lf 8191210140077751713934) (lf 729111) (lf 3359063) (lf 1474680)) (node (lf 96768634470564) (lf 16980353237) (lf 112155286855720) (lf 122606285029384))) (node (node (node (lf 9597722763) (lf 122608700719172) (lf 9597722763) (lf 9597722763)) (lf 139650796011678) (lf 1958065) (lf 138550948528144)) (node (lf 2080563219) (lf 100949364644900102929465358) (lf 3375385) (lf 927841584031383592)) (node (lf 1400995) (lf 2023575) (lf 3211625) (lf 15033909344)) (node (lf 133603213615283) (lf 8302034753247350751392) (lf 13087719478) (lf 950363984375562252))) (node (node (node (lf 87420906365067) (lf 738678309214519308) (lf 87420906365067) (lf 87420906365067)) (lf 125908377215173) (lf 139104664461493) (lf 139648178307096)) (node (lf 10330573028832560988168) (lf 14027448525) (lf 3227941) (lf 113257751363624)) (node (lf 126456052375714) (lf 14564270233) (lf 3539321) (lf 139652204838996)) (node (lf 1499191) (lf 7852564517) (lf 2064547) (lf 1071979316391034894)))) (node (node (node (node (lf 11074084997) (lf 1044957720103157796) (lf 11074084997) (lf 11074084997)) (lf 66524279136297) (lf 66527500754985) (lf 1144030866671910996)) (node (node (lf 88520417992845) (lf 1044939577892864062) (lf 88520417992845) (lf 88520417992845)) (lf 99135164195684672269221896) (lf 16980599027) (lf 12080889886)) (node (lf 172045) (lf 1744981) (lf 3408193) (lf 1008906383632629814)) (node (lf 57727649128457) (lf 9224371956932425629850) (lf 94568603475998) (lf 1008922877246570580))) (node (node (node (lf 1122313) (lf 1044957721042681906) (lf 1122313) (lf 1122313)) (lf 1564735) (lf 1639370194860933196) (lf 98967590404112)) (node (lf 7748434236364146507923) (lf 100344827939109294114947140) (lf 17114833121) (lf 13690830888)) (node (lf 123705863905425) (lf 974871) (lf 3375457) (lf 109963377180726)) (node (lf 3288670225) (lf 778319) (lf 123156241842216) (lf 1004400582565707784))) (node (node (node (lf 1155085) (lf 747685508200841224) (lf 1155085) (lf 1155085)) (lf 466993) (lf 130857454665904) (lf 11543969816)) (node (lf 10671562903) (lf 8781650092566125297806) (lf 3490073) (lf 1144014369366392872)) (node (lf 1315106069458231330) (lf 5973385241) (lf 3244397) (lf 116561655005256)) (node (lf 101716973740197) (lf 1925351) (lf 1597626) (lf 1044957718492545036))) (node (node (node (lf 113810124955787) (lf 747685509006147604) (lf 113810124955787) (lf 113810124955787)) (lf 7822338331541218279556) (lf 8523817079) (lf 138550948593688)) (node (lf 101715631349897) (lf 14027448465) (lf 3326247) (lf 138552692867112)) (node (lf 31338833174565) (lf 1007699) (lf 3359103) (lf 2064504)) (node (lf 93696104703966975552176150) (lf 16443547845) (lf 17047249022) (lf 122605479493652))))) (node (node (node (node (node (lf 1597575) (lf 122607895838776) (lf 1597575) (lf 1597575)) (lf 7010591510958326464662) (lf 7449927719) (lf 138551552819254)) (node (node (lf 927828394321764490) (lf 936845490254381104) (lf 927828394321764490) (lf 927828394321764490)) (lf 6912860231) (lf 16577781943) (lf 1135030261601009688)) (node (lf 7969822190145161576584) (lf 14027432081) (lf 3244337) (lf 12215222326)) (node (lf 57727649128487) (lf 1827037) (lf 139651063988259) (lf 1144024268595511368))) (node (node (node (lf 13221666949) (lf 1004407181648838694) (lf 13221666949) (lf 13221666949)) (lf 101717107974297) (lf 15638257865) (lf 810734804009205776)) (node (node (lf 97317584773261) (lf 7010591500505180471332) (lf 97317584773261) (lf 97317584773261)) (lf 8560226109437932765320) (lf 16846250171) (lf 10604183582)) (node (lf 10551960982613777399830) (lf 134704470204565) (lf 3424585) (lf 12215287862)) (node (lf 129205167038635) (lf 6241820749) (lf 548904) (lf 9371900862525073948744))) (node (node (node (lf 110511187370119) (lf 122607895412792) (lf 110511187370119) (lf 110511187370119)) (lf 105015911309471) (lf 1957999) (lf 12483428368)) (node (lf 99516071190675) (lf 8117504253868195217548) (lf 3285391) (lf 2064424)) (node (lf 123156108083344) (lf 1777815) (lf 3539297) (lf 12214796342)) (node (lf 1378164161762451490) (lf 2089183) (lf 1474595) (lf 1004380791624548364))) (node (node (node (lf 95117487743109) (lf 6789194527430081380360) (lf 95117487743109) (lf 95117487743109)) (lf 1614019) (lf 9224480056519836713138) (lf 12483493912)) (node (lf 10671546503) (lf 53331750412365) (lf 3408159) (lf 12483231784)) (node (lf 125905692565637) (lf 5973286937) (lf 3252619) (lf 16913104972)) (node (lf 134702591025317) (lf 1597603) (lf 15033172003) (lf 1004393985898496014)))) (node (node (node (node (lf 7158066364012550996100) (lf 130856850292846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653869361651826838) (lf 15638257831) (lf 16913031354)) (node (node (lf 26939175854089) (lf 97867273175090) (lf 26939175854089) (lf 26939175854089)) (lf 13893165191) (lf 13872496543863466164280) (lf 918821190502776862)) (node (lf 2080595987) (lf 15101206673) (lf 3277107) (lf 15033794656)) (node (lf 31339370061861) (lf 1810587) (lf 10200834072) (lf 102266796179510))) (node (node (node (lf 2617319431) (lf 1004400585250062384) (lf 2617319431) (lf 2617319431)) (lf 105015911276715) (lf 7315742763) (lf 918813493921382416)) (node (node (lf 7674638256168252850316) (lf 7010591501604692099110) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 13893214411) (lf 14093884496544902529118) (lf 1144013272002838558)) (node (lf 8191210140627843104918) (lf 9002984002601856041108) (lf 3359055) (lf 13825900622)) (node (lf 97318390292621) (lf 15101305037) (lf 12080144424) (lf 139654889193592))) (node (node (node (lf 684626317392527492) (lf 122608298065982) (lf 684626317392527492) (lf 684626317392527492)) (lf 139650796044470) (lf 1144045712696983758) (lf 16912613392)) (node (lf 1237015) (lf 61028331806735) (lf 3457297) (lf 116560312827944)) (node (lf 417827) (lf 2023647) (lf 3260771) (lf 13691732044)) (node (lf 100617462112403) (lf 1585320401457348696) (lf 12214255651) (lf 1004393985764278284))) (node (node (node (lf 1171471) (lf 7231952413996934955016) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 1675405039932162148) (lf 123155503644696)) (node (lf 31337759285257) (lf 53331750395977) (lf 3522847) (lf 112158239719464)) (node (lf 88859811120682653817520134) (lf 14564368537) (lf 3449251) (lf 123159530176596)) (node (lf 1098979476296319140) (lf 7047258149) (lf 1335416) (lf 1004410478573158414)))) (node (node (node (node (lf 2483200005) (lf 1004403882979688484) (lf 2483200005) (lf 2483200005)) (lf 3825655833) (lf 9076870068535266164902) (lf 927853686511222860)) (node (node (lf 10035244958226898321416) (lf 1044936279357980728) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 57729796874309) (lf 2056315) (lf 11544018974)) (node (lf 12550627475) (lf 1728707) (lf 3506487) (lf 109963243782216)) (node (lf 57728185999397) (lf 2056395) (lf 138548666195992) (lf 9371954895824997842998))) (node (node (node (lf 11208302727) (lf 1044957720908464176) (lf 11208302727) (lf 11208302727)) (lf 1126004372998013082) (lf 16040943787) (lf 138548129103888)) (node (node (lf 3422724115) (lf 855785091518414904) (lf 3422724115) (lf 3422724115)) (lf 59929625501773) (lf 115457101795695841518534718) (lf 12214255656)) (node (lf 88521357598865) (lf 778263) (lf 3424599) (lf 2064564)) (node (lf 96768634470540) (lf 16980353229) (lf 116553870016547) (lf 1004392885984198664))) (node (node (node (lf 11476770955) (lf 127558314983528) (lf 11476770955) (lf 11476770955)) (lf 1144019321196298398) (lf 1908945) (lf 86871619387416)) (node (lf 2080563207) (lf 100949364644900102929432590) (lf 3408153) (lf 954863182198259752)) (node (lf 1466531) (lf 9076798002143725928598) (lf 3342697) (lf 1523832)) (node (lf 102816619585683) (lf 106994141370981130044981282) (lf 1523747) (lf 1004407179904008204))) (node (node (node (lf 87420906365063) (lf 747685508469276684) (lf 87420906365063) (lf 87420906365063)) (lf 117111478853765) (lf 139104664330421) (lf 900818891721736216)) (node (lf 10330573028832560971784) (lf 123709085573321) (lf 3326245) (lf 138552290164776)) (node (lf 126455045701766) (lf 761931) (lf 3187075) (lf 15033368672)) (node (lf 93694038668630720082395158) (lf 6778560549) (lf 2064451) (lf 1004399483859370004)))) (node (node (node (node (lf 13221568645) (lf 122606553235492) (lf 13221568645) (lf 13221568645)) (lf 66524279136281) (lf 66527500738633) (lf 1144037461594194016)) (node (node (lf 97316511015053) (lf 104464342941758) (lf 97316511015053) (lf 97316511015053)) (lf 99135754527523827993837576) (lf 16980599019) (lf 100066161770526)) (node (lf 1279072873453092876) (lf 64327135043605) (lf 3440961) (lf 1144014372453990454)) (node (lf 57728185999369) (lf 1810525) (lf 94568603738142) (lf 138552693702740))) (node (node (node (lf 22541666230281) (lf 1004407182856798264) (lf 22541666230281) (lf 22541666230281)) (lf 4228309023) (lf 200118431989860) (lf 819749699845537808)) (node (lf 1220629) (lf 100344237589254090412032012) (lf 2089185) (lf 13825065000)) (node (lf 88521290481808) (lf 103367511432038938879508502) (lf 3408225) (lf 112162400469046)) (node (lf 167129056083984) (lf 1040479) (lf 123158389325864) (lf 1004403881100640264))) (node (node (node (lf 1140957189) (lf 828750301493657608) (lf 1140957189) (lf 1140957189)) (lf 175926021652528) (lf 1990771) (lf 819749700382408728)) (node (lf 10268893319) (lf 8781650092566125265038) (lf 3522841) (lf 112162668904488)) (node (lf 10773348921001831055364) (lf 6510288969) (lf 3342701) (lf 123158724870216)) (node (lf 134702591025331) (lf 1892547) (lf 13423370312) (lf 122604942622732))) (node (node (node (lf 113810124955783) (lf 792721505279934484) (lf 113810124955783) (lf 113810124955783)) (lf 8412634141899923931268) (lf 8121147447) (lf 7822320290746845429784)) (node (lf 6789122479188201341064) (lf 14027432137) (lf 3162411) (lf 1144030862041055272)) (node (lf 22542605918217) (lf 1007691) (lf 3383707) (lf 17046683768)) (node (lf 93696104730989123407757334) (lf 15369543845) (lf 139651064430718) (lf 122606553661476))))))
set_option maxRecDepth 524288 in
private def p14339 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf0449c85430a8a15cc110836108fa090c249859d084606740de870b10be013431d41798d6612ec31f83c1127214fc2bd84e104420e9408683b7095205e411381cd113207bc0f888e3017e224c1ff811e82f30f0449c85430a8a15cc290853d0afe15f411083610e3211f412184b5092616740bc84470832108c38b81bb061a117231fc3c1127214f42bf84e51182150c2a2857304420d84086871f08fa090c24981290b3a108c03781bb037a1c6c31f804d061a02c223dc47b067a23fc105469b878224e429e857f09ca23043834699878224e429e857f09ca043411e812701a21972320c64100c21c92330c3c1048a22f2292c313017e0c9200ec4c10039134e29284d28a5f15fc29740f789422472078c0f7066a03c2138c31504e118f603082e90131170618a88f2803b12ec00e459f839a23d22cec3bb1229142618a83b508ee14220d4c4850352249a00ec01d0e21144e1ae893a883b0c541da8932845703741e48137025a041c081807504550f66456819f10c108ae0638942803b1c5420e86970942045411a8157038600740e6870482f3088412f81bd0c79007600e82410e0d0076359822108fa0efc2ce822b003a1c74330836901a607ec28981698afe146c2b484d504be124c0ce80f4803b08841b089390a861514290857304be124c0ce8187032621b445788a7006e05e400e83d902d116761e4847d077e236c09b870f04420d8449c853d0a8615fc2a285130a4215cc12f8493037a061c0fc863e883b10741238696883b08f4359847d04420efc2e0859d0b3e1a6c34c8361127214f42a1857f0a8a144c2be85210ae612c412f84910926126424d83ed083a061c2a9c3d7126e154c28c85108b8308f43598221077e04544af857f0a261704115847d0e1e1c1c32e870501a607ec0e189548b8308f41df86b30b8204dc4b045c181ba0efc35983c9025a17044b0c2210c761c3c0de8915922a24e22e0c3bf08fa01dc35982210b821c3c0b983611272150c2a285210ae6097c2498423033a061c385804d10b9257e29e89390e1d257606981fd031a03d24adc3b7095523d611388f492b30c5449941a98946092408a81a912ad10e61df843884130da41044945928a12424abc3c901d2045409a495586c20eec1d283cf0a8615142b98491127a24b24a9c3b509552546030811e929f0abc1ce494d89ca15f409383830961082607988ef0921081e1038355041110e621c8126929703841b7810292930e341c78234865b0c5423b832c92130f2448448f9824e23e412f4911849224424a3c04d11a12516466856a92870124022800e928315fc28945358afe14d419f4915922a097a485c3831215148e29285228a63158c298493f808203d249ec0bf08d207c249dc0c301e524e61b083a5079d06a60d48236926f07e40ff80b9039524d61e4824b118924ce066832c92630e9448344f5862a13d2497c90701a2151c09384ef8a4a13ba28ac56f0a2924b61d28363120e03cc495c541125315bc26c49038afe240a47bc8f70af9246e48d84e4924f0f1c251824b0971249618a832c84e309c41944923862a0ca2490c5450a8516162c280f2923f0734118491d839a08d248cc3bf1231246e2bf853c92070efc4814919879e14f42bf890389ca15f44814917822601d4096490586ba0c4c48249158a86151429049138afe15f2488c1cd0415243e1df8481048212c2486c53d117d242e1df8481048a12c2484c24701d22312483c363079d241619280f30a6714cc2bd84d69207049c19e84b09203038408144ed8a8a13b247fc23d024d23f62bd84e091f7150c2a2857291f3139447bc57f0a3523d607084850415236e06e88c482bf0f0c46d40198032057a479c3b304e20caa20ac22306d203d21f1c41508260d5a1eec3e307ba00dc0bb48f187e21102477c5730a8a13720d1c4df09e1014e21a8053034513d61d6832c887f13d42b3855d087d23b6145800e91d705241fa815c91d310b421f48e786da0d5a1fec02707f91c3608c8117001d14261b6832c89bf15dc28444cd899a137a2afc42d080610fc1eb85590aee1522141c2670505143e01c81768997132c2af44f98aee13e2281c3d70996154a0edc4f90aee140a004c009034a076a263c4c70a1d0ffe15d870c84ff099c01483ff04fd2396133802907fe0a0227fc57709fd142e27d82cd8af2142a164c2cd07160b22471c15100520ffc0b448e18aba237e2b384f48a9b0fc400b81608a03140421a84c5898a15341eb41a980b210dc0d448dd89fe15dc2ac48db875a0dac1ea40898afe1392043c33f09d215bc29b4005810e001404448d9805e10140b6405b80b60e7246bc47d09260dc612f856d0ade147a185c3c306e20c2c1ea47d58faa1f5c1ab48d5878e095440c44a7894e12941f442ab8226003a153c2ab06860a9a1fec267064e0ff414148d386ea0412468c375020d233e29f88cd8af614ca465c3a5023e0f34270857b0a7d0cde15682be85ef0cf419b84b085bf0f0c17b828905bd232625084aa90c32184433818b10d1231e21b81aa8b0b13942bf84d4887312c4119c4ed0a8a1612084c439073903fe084834701fd08c6119839b046110be217843e91830f0408688c0918b045409748c386d2087c24848c1847e22f245fc3bb06b20e841e748bd81b2049a45dc3a305e20afa45cc14902bd) (q (ReplayFast.packedGroup 6 0xcda16ac4d30a8d0aae467849284e30b541bb83cc81d70e8c1e6402981d61092012c02500520caa104c0d908fe0d8412288c70e320f3a0fec54b12520822098c36d04e2170423480bf0261053e0a5814f03f908ce1b480f284130da428785c501e504c623f820880470914119866080430084011832a81cf038c38480e3026604c407382aa8a33109428c84f6866f09bc1d083370a5615ba477c11502610a3e28788fb065101e6147807905b5038e08880e3025d15e61d0857891c70c340594539822214e246dc0d30775236615682d48b870ea406985c291ab1cec12286a08b0b03442c286b2804f009c1414225844a0f32468c0d301e5233e47d83cc919711f423f8796918f0dec1bc84388413034c10448c585120be415442258ace14f2078c225007e03c2461c3b7058922f606183ba8e331c6429e48af84d60e72456c3a10799145e22682d8846708cc25a44ed8a2e145427687178b021c5a453c11501ed21ce23e849090df0734430c4a304690e06039838105a9044e039812480fb044c03e812c8cc3043433042a18a96149c19f84930542033c109886089df13bc2ba45738ae621b649083ce90d7128c25c4861807a041a160c37f05810d56137889284fb008c13e410386aa040a168c28505a115de1d0835905de09bc2bb45798af20c9242fc48b11312016211863a8e4b076418c438187020492391c0d3043e144a38fc94506491c76242824d0971149623485248e37120c0e8831889630e0c25847198112244c38bc90b0cc11c5620c845c8e17045409a45558aaa23bc287469988fa12c22e2c4690d3115fe10f85c48aab034c10f80f481d714dc2aa40e581d603922bdc8cf064115e6466853f079d15de19188cd0adf14fc1e6456d825a0454127453981c602f2000c0010a71158e494854b06d214ec289455b811214f40e542d1855a0b422abc1cd040d154600d801f06550cbe23480bf065d0396072800e8437086c4ae40c986de03221ddc3bb125915361dd88ca87ef0f2446a401987ee00622a2c3bb1271002e1f588e88013002c00443d3831a23621dec1490a9904a61e0812883970eec1e941c9829e07220e3c14f038d07160a781ca8343053c0e2416d829605b20b5c14b02d505360a681a082bb05240ae416182920582169c3bd05a50c96189832486430c4c19043d187760f42258c3bf096104961e0812482570f0409544b3877e12ca257c3bf095d12de1df84b685af0ef416b42d1877a0b4216ac3bd05a9056e0a4815a89a3151426845378af214da279c57909e5153e2bc855a899f158c267433f8ade0cfa2a5c56f0ad914ae2bd852a8a3314642ab45498aee15221ebc54f07ad15262a483d68a7315441eb45378a960f5a1c2c53907090cfe29b833e82df10140a5816e8ae30364093c3c1024d150e1b183cd87760f32138c36d076609c2294c0dd025d12d61df84b48a1f11fc4614053829a014a233c1530a1d0c6e0aa88c68503099c14043198632119a05ec31b01790f561e183d482ef054c0bb417582a605d20b9c15302e50cae18a832a865f0c54197427d84ce09f216dc3c505b506ae0aa81aa85bb0f1416e42d9878a0b62170c3c505c112e61e384b882670f24099412d879204b226ec3c9118904be1e4812e82630f24098442b848e255a09ac3c902690a7e211829e881b103421540c98206041c064894289b30f2448b43398776241c2a185410a8a15bc2b984d90afd0ca61dd8930853f0c540218369044a15c419e833901ea136c26e85630a8a14a42b9829f092a09b423483288e1301d403b800e8aff0da41128043084615fa383c0dd12690f3e1dd83ce843b087423f84908ae30c541b4822508461c1c249833b0ae215cc2b185450a52137414f80f104da02fc195470786d20894021842301ea23bc249470582722422359c3c101a2049a34dc8f704bd1a6605f89248cbf0e3c1cd84aa8a4f15bc2934641925603c22bfc53b01e9007600e87088afb124c2b485678afe0efc2be84b08a1b159c286463f92320cd419984388c7708742e2c47f09250ffe1b783fe80d301a4007432386260c8a2e1c0c312090076260801c8b3f0f0447c44e58782097c28d851f0afe15bc272856d024e14ee19e84928993088412f43ab8756254200ec01d0e1d05a6121847d04420f04068836902d22532000c0010a761322270c2490b3d007600e871088430e94086841d878224ba1ffc477083905e606880f2803b00741e089390a8615142b9853d0afe1394359822106c2043409084bb02f205040a1869b01c2108438c8227039a11ec24984910832108c234872303de013418683fe88f70f0423d4421878224e42a185450ae614f42bf857d0d6608841b083a5021a11f41218919096a124c248859d09321084234819d0e0a089c0e681f103de03e4471886b10de053c131855f10e50ffe47182a682f312ec00e83c1127214f42bf84e511821acc11084a102f20ffc34c84e1039a252438a83c11272150c2a285730d6608841b0847d09521242270c22d1122090c38c43ff8782197c38f80d108fa090c4a64179897600741e089390a8615142b9853f0af61384359822106c20e9408684a10c7e03840bc8705044e201c40283ff0b8a170c31d84230e460dd44688103009a011c02580bf018e047c007864102320ac41ce463b892a12a623484aa87ff) (ReplayFast.packedGroup 6 0x62048c227028901561e183c910121f0407e883e803300b40188055013e02941e183c90172029c054825d002e13c427c82b703b5005e0a4801902b60574475801707de02420edc7e30fd603f607e814482df1a343f340b98f661a340df40a9805a00c404f81bf00620154054868d04b60f1c1e480b90fce1fb412e825504021faa05cc3c50792001404e85c11001029604f83c5079202940df808d011e025419640a58022056c27b84cb013e02e414880a50022056c27b84cb02de0fc4474416f88ae215a05cc3c3079202e4159806b0286203421688f081730f141e180a7062102a601881bb004e06d2053c08d037d02961f784030a32057204fc1490a0e237c04f4055806206ec01381b8806300b4013834d069e0f1c1a883c90682029c05480a509e213dc27c84cb00aa06bc3ef87d507e200c43e780cd0fc210b412a8203040207b40f787df07220e1c22d84410fb60b2c15a83fd0fb100c60d783c70792076c3e38031056e1f840e587dd017205ba15bc0310809076e1e283c90382001202ac02d0152029427884ff014e0f141e4810f0fae20b422a885100a601543f6410f878e0f2415b82548153009c0da80a7005a20cc1e383c9015202e60fa825481530f2434483c70d9220e41f8815d09e2137c41983c70792094c117882f038e068423184650172043c21c40a7872a0e4c11e86b9046a07341e383c90d6e1a2412286c8814b052404fc01902b60574008801707de0fd4048c3f110ae1f143fe885b10aa0c9c00f4055813e0012016c0270f9a00b40da80a906a20d0405380a500aa02440ed83a1844e041a054c3c5079200141d087e503b6139c0544405880e05b21d0c3c50792001410487e4856f139c1294209878a0f1c1e486ab0eda01cc32841db872a0e4c1e383c907ee095411b80ab87922352054c3c507921a843a880730c8d02461e183c902821ffa016c027005a1f32045c031080a05b2016c1af1026015c1e283c90152072c41080ab1022101c04887e5000a022c046802d03b5024601881db0122115c40d40ab839620841e285c10fca1a3435f80ab0c5102a610485c10fca03340d7868d0c5202a422e40cd878a0f1c0664209835e0f141e482090fca001404e87fe8413204440e88130d1a156a066c437019902ae16780aa83970f141e384370816113a055c81b015302a43ff4055878e1b22013c027036217141c983c306a20f241c38341036612ac0f381eb015601520d9c3c70786130a077c3c70792095201ac10d074a047a013c5c5004e00d4055c3c3079205040a180fd01561f4c12e87d0806b009c2e28395072600d411c86e907260f0c1a883c9070e0d0425581e703d601560828140806b1ec41c98351070e0d040f081e303ba1f24255810501de1f4a013c5c5072a0e4c1e181b3004e072c01a820904721b9201ac3c907861a4c1e286f3014618cc03987e900aa00d20e5c1b3004e17141e2839307920e1c0e582b703c6082425580a30d2a18dc03986f6856f0f141ca839304721044370862d015201ac41a82e70dbd08263dd839306a20e1c1a081e103c607743fb84ab1062041407741cb8366009c2e283c507921fa404e800481df03bc32d40278b8a0f1401381cb056e08241d084e70c5a02a4035809d0dbe1fc417386e089cf0e541c986e2865b00143f84209865a139c1e280d9048a082409584eb011214c429e86250ae21bd2312c20900d618d22b8c5710c5e18c41d182ad079a0cc41694571815202743f882e70ddd0cb61e283c70df218e4054806b013a0cb437844e7878a0f243488625015201ac04e832d0d1d0e861e2862b0daa02a4035809d0da60cb617387f0856f072c01385c502ca058c1e383c307920e1c1a087030d2618cc054806b013a1bb43f987f1056a0adc08687ef05060e8436c82450ae2139c47e811f017e0cb438043a187860e541c986e30dc9072e013879b078a0e541c983c707860e1c1a081cb0e061be437582ed047208dc0e681e103c608f436e892501b2210437f41cb872a0e4c1e1838703961b9411c81e309561c020e5c3950726072c11e82370d71072e1e2839507260e8419e84810256022429e81cb0dc21b54371c1cd0471072e19982ed03950e8642186e9078a1b841768393070e12ac23b86e70dc60d841d0844b07060892421c3c5072a0e4c1c38341047207340f081e30956249437b86db0dfa0bb406c884186b222b448d812a8f370f2434440278b8a009c05186290d1b0f141e4868900e61afa208c3c507921a3403986e0804f009c2e240cd8822113a013c3c30792050c0b28393078e0f0c1e48387015201ac0a080270107079c25584c2804f0e541c98351070e0d0408281eb03c203342558239004e0974423884310820ad43cd4035806a020a318c3c5078618cc31882e70c5d1f2e1e183c902811c660d681b10fa117163e581b103661714401825d100d1c2620884668b8b0e541c9838703ba079c11c84ab0dd117061e283c900b200e404541f983f221144188193102d07e60fc8837032e204a0fcc18f033620720fbc1f9067a07da2b7c3f10ade2384220456f802622e22adc031080a076e0df81db02d9112e03982ed0ab604a2151c28505d60b4a146c44b051a0b6213cc3b3055e0bd413c82c4803f0a8c1fd801f05010d7e1af81ca8abf0fac2af442585fa070422e433785de))) (q (ReplayFast.packedGroup 6 0x5be1b48223092505ae134831706ad036e0318067001d02f60e980db0179040e1a2810282c3055c0a9820c82bb0aa415283fb0505056e07083a082b3123c1998494829b0efc489853506fa1a620a4c2fb07aa0d0c1a382db073204b202ac15300a903f60a980fc828b0da42aa410f849221ba082c3690afd03be12388a6805f0dac01740cd862a239a05cc485122102d608a83c909420edc1ce40ab822a04b2054c13701ba041c26c8942814f0dac1d68922814b020417040a3861a013a04fc33d024d02461838052811f12841ce408381060b9c17786128107185c175861080a7099c13588c2809f099c134804d06ea0a92022c26b04d2145a01bc6190c2a09bc30e4031844608ca017c3ad065500b61bc83830839009e2fa85f907d1007e0ab81550471006e0a583d2802703dc2614011886a0532005c365066d00160e6825480070f1c1e184c3003a001407780110006002c002801303760e541c9838702ba02ac0fc823503c612aa009c013072a0e4c1c3834103ba079c0f2892501de08d4055882710a61fec0c281870f82213400f884b063e1d4a009c3c7079205d40b9840f006e05ac0ee8255072a0e4c0ed4005801605940a8800300220f1c1e48013000a089c00d825d04a6043c40381a703621f4c013822702a20e4c0f580f90e3603f40b5400580060f0c1e4800504ba0504403401b869e0d440a4820b02de074441f819b033221343e083dd01f90016009800b072a0e4c0ee8201046a1f2c002401380260d3c1a8820f041a029c087401380160e4c1e383c3070e020a005c003037600441e183c90172002c0cf8013044e00b40bd801b0ffd00b60088003037602e400982270016067c0dd83c30792200400dc145014606e2009c0110006002c1e383c9002605ec12a825b104d004e001825b07ed002e005817502e6103c01b8013103a06743db401383260644054400b837602e4100814902de20640c981910089000e1a78351000600b4017810f014e0834066800b106221240d681af102e211c3e983f1085a004c21f8160801700bc087802d06a20d3c00180a7041a03340aa83c9078e094c0d381a50036058c0b281ad105e20ec41c800b02ee01540e581eb0062200a005c1f507be103c0b8800f106e02d400581a10a1a157200dc04f005e043c0168351069e000c053820d019a05541e483c704a6069c0d281f5002207b40f788151042207c029808f07be103c0b88105103a006c005800f0ab202d426f81a0811f05dc02a803707f20412029c3c7078611c4261404f805a0d441a78003005e043c053820d02aa0f241e38253034e06940fa801102b2065c0ca80b903da07bc0d7804f020a1f143de87b1081e0fe41f8801300aa058422f8090809f00dc00d817707be103c00788570fba20f405a83f1002606840d18160805f00b40018011069e0d440a4802f041e05bc41f8819032e0654022c84d008a1f02016c00300220f1c1e48255005a00bc0278259014a201a027c83f103205f40cb819502b500be0168395072606b411b816f013d00b60018011072a0e4c05c883303661c640b7823503c200ba001c00300220e4c1e383c3070e130c255883903ce07a401688130fee20ec1f883bd085a10fa001c455000500160b7880880070f141e481c1000a000c3fa804f10a205bc0a4818f0411013e001845910b200441e383c904aa043c10081ad10560604410400387920f140e0800500220e4c1a6834f078e0f0c1c3845900a605540d6808f03be09541298201044e069c2618417095611d423883e9000e000c02788010ffe05fc3da41df870e0e540478393101205bc11a814903be12ac0fc4053872a0e4c087823702de213c416884d0fda0fac21788dd00a507e61e383c90f021aa41228748807300e40b941db846a02ac0ed41cb87260d3c1e383c90e360c640ea825682d7072c0b587c283b71f040ce884c839706740cc8844836720cc1ca8393046e05ba0cfc19f02f606143db419f8f720644408418f8486090434f416f878e0f243ad82430d4102ae1e380ab0eb505ae0cd819d0f7d0576419883f030606640cd815b8152209a0a4c39507262472082c105033e065440e41058f86065c3db40fd881e015205cc1f9020a03f4418817d032a02e2082c1f91026205c0c18199102201143db40fd82f6063c0c88825008a1efa05cc1f9104601143dd40a982ea05cc20780370f85011601b840f02ed00b60da81cb019a00b40228811032620a2022c18702f62072016c813106e06044114011805a004402e80450371029e1e383c9045e094a04fc1c1013d011602280a58382023a022c02d00221ffc0228455101d0116406842d0089027e0478808812313c426f81c6811f0f0c1e48142808b116c2b782b9101500c61e1835107920d040a08143008a0412016c393070e00b4018405582ee001c1f44031895606ca016c6b900220e541c981e703c607ac11c81ad005a00be08e87f6805b0974013c11d0ff100660b8820c802f00bc20240118062006400b802d0022056c2798505037e0f141e4808d011e025400287f508a61fc200bc0310376009c0da8019006200b400b84f30a0a029c12d83c9078a00141e3801704ba13c402a84f904a609540d381f5012203342278401037e05ac0b7409187860f244248091101d0066018802d078a0f2404f80a7000a) (q (ReplayFast.packedGroup 6 0xd94015848d08d207c405f811f04ba017400e81c1111202b622b80ae80cf010c3378221006a108c02182cf06ca15142a0854b092611f433a4043806a043405682cf00ce010c38140ad844603441b283c108fa05d412184390ad21354359837d0926105410084e8808700d41678067044603440868365008603d426a808903ce049a033c3a506320ce436440498a9e158201ac035098200aa01ac16103c6012401a82cf0e66028c1ba804d00560ffc0ad80b1015a0c3400e81c10166074c06d806702b902b615988cb03d2187c30d85bd0c060d6c05640b1818e02f2056c0d9033e13b40be854b03fe061c31d40358092058416785450a7a022401a80ff0a8a14f404481c7021a0d841ba804d0b3a04a409381bb00de033c05880ad02020b8c02e80bf0a9903fe46082430e9500d62a2853f11fa14f404481c7021a0dd402680e102b6040405f803500ba0b4c07f41c78a8a14f4044810d0426251c06782dc81ff1674117812880931d7c141872b0056078c0b080ff00920b7c2a2853d0112043407081f5044e073423d81c704421aea0e3c5450a82152c29f88fd06c2222c248849308c211a41f6801d038e07c40f78511017e059444c84cb006a0a0422282bb11250b7e1ff872a81ff0a0c395816101c2078c0ad8227039a0d1407f820b017e08f4015810d0a8a14f429f808911fa04a401a806f00ba02b40e0801c8507151429e808911821cf20f1c1610e9a0a0c1ba804d00560b7c086878d03c6036423f8219118208fc27487830a9614541ff81ff0f3a0d6c24981870dc90b7e0ad8782850705843a682830a8a14f404488c10e750b7612c8126850701341ba815b0e510646121819082c300ac0b083b1061619a40b0802b07620c2c395802b04460da40b083b1061612f416e810d0b0a02fc06182830eb90b761218762850711dc104416182c219bc0b082cf0ef605a4361416185ba0d840b085450a7a15042a389130a96148c167828304421962141c30d0506097c0dd867508fa12d424984470e290b7618c82dd059e1ce2118c15702aa08c216ec1610632088c068802b059e0b7445e877485bb034428480bf07750b3e25d802a81670c0405942b988ee254a0b0c1610ebe19a445f85411252034413dc2230a2505860b08785005619dc18c84bb0f0d09de1da84771191058601581610cfe1e9418c84bb0f4d058601583b508ee23243a64103844e038407f810302c1068613d82c6824711cc38d406d86ca2012015c02b06661b1c015827700da05f406c874880db06f4327833f04ee090c0158169037a048c0d08373062209dc3a4847d095a048406c81cb038601b20d0c33f04ee090c01581bd08fa1e4432a80d9033e13b40ff80b70a96061c196879e824711f433c862301b2067c27681ff016e152c0c3832d0d0902f608b80bc80570d0c1a08277048611f4256873704be05f415a81810a361474290833501a203541f6891302e223f44908699096a01bc09183790936126422383cf0342089c44284c308b60dcc1ea8895113200ac181838b059e02fc16e82b90f510686201844700de07d4343865b0cfa16542cb8423039a0f5c34084c706120b7c0d0888d059e1a0a1a0c34106870884363434186820cfc3638277095a1cdc11383730056031c121889102b604840de82530e2617e42fa864f039a250c1878119034a0f541c6823886830cfc13b867301a20da40d9816902ea11a426a8179017e144c10486fc867f09dc19bc4ad09850cce11082190db50cb61ad8492864f032c07f423f847e03642cf42b98572047a13bc27705cb12fc3c0429b8a92159213bc77904ee151429e808911821d2213bc2770f021cdc270875884ef1e0433984850a8a1504494853d011204340688421024a105411e806f007a1d6414d886b08aa1134058876b00e6193a036c255129100ae113890080430084036402584ee1544010802500550b4617282d086330d84121847d01a205d401682e98a7a0ba421c4303875e0c0c1ea4311861e0f52059c06b01650ba61bd83ce85c30f2c26142d384861ce2166c221037a097a165c44d04910b0611082190dad0ade11086ce856b090c15a4233855a08ca15ac47d02fa0cd414442b38442086436c42a5837a1b0a14dc4c308a60926242824910d508be037822e83a707040e9429588ea11c41f4428b86ca0e9c137832109160a6a144c37109210a0e121867484af129c1ce423385d20b4a117c1bb015908261b584f4840709a44764201852a0cfa0fcc51f04bd06ce111836908fa090c0d9407985f601e205bc30f02bd00c623f82190921006e111854b12521454082850f006210540fd81ff08c202dc00d41e9848608fc3cb401b838a142c00d41e784861dea0f2c4fb059a0712002c239000a08da0b9c089122605ca0f1c23f0f1907861ef83e5091205aa0efc35b0e3d076e170845305b5074e02688e283a3244c25a41cb89da09140fd41b3892215a4044891309621aca0d8c345068e082a0d7c47f08fa1b720b0c161128503ae17380ea8347069411b419f89d21c5a066c3c5051203320cbc16303710656177826f0af60f3202dc3c70946016c11b415d851605720c8c23f0f250606121817d066a235a0bac089122605d20bfc379058105f623e824304be167c28d83830acd05d612181738d320e0c35941718112244c09483830d31) (ReplayFast.packedGroup 6 0x17942a28541125206a40f0c0ef0b9906a61e481e1019e037413d859282d7020c1e5826b062e02d426140f387c20f941ef83db004d021611288ee8107128c057839f0be20d841e7853d0a5e12ec1e583c901e603a4215871d090a0214037844702d60ee41b6808281e709640d484a3015e0e7c2f88361079e1504494854b0a7a14bc13385e504e21754287832f01e509c625180af0766092c08a8345068e0db44938135088e01bc04141a9894602bc1cf85f106c20f3c2a0892909760f2c18e83b9010a09643918606810b099c1f3800d000e10ac0d4806b0109096625d859904960454006800701ba05dc13840838bc6020c46c82d7050a1842047c3c304d60c5c1d8808e8357164c05185de809b0134469407384b222f2028c0c303550126068807305da0124028406b860e01ac164415782ae097a138c0850269084e25080af87920454057404f85c6013c041414b8296101c28141958482034c0ca814d09a9080e15482a704e6080a081c4710425010e021820107e6040a12ec22d0e12083a12bc22b1219071e10c81c684a303642768172805311b4235802882b3088c0ac423b842e170a084c10904750566086835d02b1018e1d98062847f229442f88a2820f06f4083422f827a0052095c0d3025508ae121809e844b051c0a180dd0e15087e1b082eb043e0a8c29785310a7a160c1e683790d31087e1b0847d06fe0ddc112421584be06f435a4213893a1c6a100c0c3064507fe1218420815b02b419440438752010a0fec3a90186047a0fcc11501ba04dc09740ab81ba04dc05541e980de025a0f1c92903f1055e268852082a7055c0a9820683a70454251824b046d074623e84b482c30884211847d02c1072e32083ce839302fc10441c7821a08fa0aac15702aa08ea0dfc70f034713043894047808e012c007870d034505de09b8706807700ec0bb40f381a6087c079415d82ba12143848210835f15b412a417b835e21fc43d817b10f906be0d7811d10e906be08e887902f621da0d5c21711a106561b3893e81cf039c4a183268293155c105841308cd04b617d814881bf037c09b80770259064624081ca82c30d84155409982c20b5404c405980b206aa0bac36f12b100961b6802482e712040ff416187460bc41e84111827203742b6811082bb121425c414980f6052409d838b071e0b6c1a9812c8267150423e80d30482006a088c0dd027204ca054c22b022202a20acc0c30b090496121891301120492024c4eb009214c419882d6829304ec0a4413189061c92095c21f03f904a610f81308193036406441278486240a092c12902560e0c17b412185e60d7a04fc089122612cc25a8383013d041e10a825e82070a6c23740c9890210e2016c02d01a20d8423e817305d102f6214842707d102ce19c874c815f0c5c45740ad83a214f2031c315078a0abc17a828d00c5019e1e2894e80c709e412b4051824a0e041bd852f0a7a150a024c4eb011214c429e82708087030c192403588d22322015c3b71191005600a802b098201243614015815a04340248043006a0d9401583a50a8a14f429f8541011223342a58527118202bc25d8015035e1b74365824307fe049c160833b00c61b4c1db830711920974234801d091a0c840e08297110d005601580350086012405685450a7a14fc46684bb074a0d9400a830700a60144121817100de019a028c3b70da20ffc05888c90dfe11a4190832504da02fc16282b10205005602180e1005600d4024810d015a151429e80890a7e23342a08527015e12ec10983a506ca0f0405e847d048618fc093837d0936126419d80d701aa02cc2d685ab0b5e16c436682ef05160adc1b7894b0192041c15080bf00a200f420f841b0a9a000400a829c816704342a2853d011200ac01a83650086012405683a5015e084c29f88cd0a82149c46084bb017a090c09380d5067605c4037863f0932126c23e83ff039a02cc20f841b024216d42d9854907ae1564263843d0392223a090c2ef051616dc2dc83d7098e0724446845b04ba220a05ec6d10de20ffc0e686ff0aee24f40ca40af805600d402484bb011a1b241d2810d06ca090c31f80ff0b3a126c24c841f083606fc28385a30b4e1312056c0490d71019e00e81c100d602ba031c2ef0515012601a83650846019c08682cf0442010c01584c10092048427281bb003a05642a28745021a1dec23e80bd09260de42b4856b02e223f403787330bda089c0588063015a225a031c05d00c6047c05f810282b314f42a080890a9614ec0934121806a0d942118067059e090c3a582430056012425084c1059e088401a842302ba04841db877b0a8a15042a584a902b1057601a84230056096c00e81c102b90486121802b09820b3c3bd8243059e088401a80430056096c00e81c1110a221c11382ef0f11012601584c1006a0d942118067059e04840b082510322227422884571142227c44d80490f19058601584c1044200d4211804306ca0a440b0847d0486060407f849303761c842b481710f0601bc1ff82270f3a225c22b80af00d609f41aa879882c30b3c3ad415d88ae2222024c42d0442108c1b280ff05d60bbc22480490885056e436852081ff11f405e849306f215ca05ec47d0af9019e46084ef0c75010e01584c10086019c32c40b3842615142a0854b0a7e23f41d2810d006a)))) (q (q (ReplayFast.packedGroup 6 0x10a010c021005e057c187864e80430234017815f075a0dac181830908b61cdc05a81a3075a0dac0dc81b500ae0082017c02f00ce193c021834300c600bc39b83ad02ea11a402182e501160ad2031c02f02721aa2017c759005e010c339822305ca03ac354402f808619cc39b802f075a0dac08e80c108f2029c13a8078805f1d2408a813b00860b943398223075a0dac120812b0a3e138c2c0852d04be243c1c1837906fe125c057801f0c9e018c3b38061075602fc017820904da11a415f80950289018e23e83690446018c094876b0ec20a140ca40c1822a0eb41b583c3062a0734074824704620304252812281d7010c1b4810d0366090c23481c90b090196169869c80c7018c1cd811500ca04fa060c0c1090e03aa07ac06f046502de10c872680f31b1c14f87608087010c3be4067827a02da032c305075a0c54157806700f2045c03281a10e19010e260873501ea010c256810907fe130a021c0f5008606243d583ff0f5d0426021877081eb19c408480f503b6054c0ff86b082a71e84084c0f503b604240a981ff0d59054e3c581098212076c07a81ff0d4d0426021806904ee1eb207ac6710eae03d408480ef0e6904260c484c281eb062408480f50f41042608487350086046e13b8068821306243d6877f002e1d1a07ac78f0cf6005c3d140c1894e04241f440ad80160bf40a9401786521504494853d122625041b184810482085c069815b023605cc48780ad03f603d406080168237085c46d4043808613043be410b8216046c0f48134830b089c1274101827a037426c812d0016250c00780cb0201010e39a80430ead02ee137819a8087010c0e6877703b622fc29f88cd06b206241d487110efa17bc2f88103094203bc0c286a701c2089c0588257008a02ec223816303c2001400cc3990e1a10ec00c83e88087010c3ab418b8942045400f81990016065a021c0430e22076c3bb88bf0a8e148c29e80890e8e062c2f785f10482065c32681070d89010e0ed8747008619c205dc0bb03dd01560e6891f040e06c409281a707c601520f0c1a7034a0fa40078019890e006203fc1cd123e252410381b1024a069c1f1807e808b11d402241978162070409b811501ba136406f80db032e003a0edc1890efd072e065816303d907161208744835706f436441a9848219120cdc0611175010e1df835d062608ec0698051042e1204120816909aa135c494853504c60fcc4a08913119a05cc0a7804303f5066603d80aa80471204011403b80760832021c409008502ee29281ec80770d5c1f1803a808711841ae83bf07520c4c021846f0936159425b84df0866071405d838483230904028821703c503661208664810f12041df866101b2021a028c35d00a1063618f82c283171d1c46086a6831312ec3be415d849a03a40ae842a830b19c435380730eed05a61d485130a660462099c3e308cd01ce0688073084101fe14a88c880fb01f403f800e80d31dc4336813302d21dc43368069026712ec3b9406983121d4c0c287750ede151409980690e850626261818589821dca042c24b010905a63ba86a302d21b02048c0610121060e1cb8399046905e6065816303e505ae09b8908806b00d4439415d839a128c0ae406981de1cc2032c06500d1056e120821706c6056a00bc499030a079400b415b82d6097c1bc815a82d7243c10b869a816b09fc05a410186e604e406e810080cf0ebc033416586c6072a0b0c4a104710536135814c82a709a413582d900150536134814d001500b636186c90d8a19640168688829b0bf416d413182a61742092c34b0692082a090c3b51191009e125802681d70f8c108408b837a1b1a040c1870115014e00e8712808b05940f74037844208643454027822a2182006c5f9001a12ec2fe400d8016009c17a85e105fa163403082f90bbe04742f681210a7e14ac29e8913001a177401b85e504de173445d80ef06fe243c2ea400d8016009c17e826b04d20034003808103b5009e2f880eb008a17f4135800b04d20b6c08e85ed07c20f941ef83db004e014c2f082f105de16340d5807b06321682075c0450bfa04742f6800b04d209ac16c844705b601bc1f083e507be0f6c01380530bc20e8c2f88361079a14f4489812503a2168412080eb0bb9047626085f881ff0d8407f408386b2020a08cc35d04010116022800a81e711f40a640c581b2064202dc11900b502661b1817881230bc404c408f894a04c202fc05f011e0f640cd819910c9023e02f886311560674458405f80be023c0c2818710e1023e02f8867031a22d202fc18303160624434404f8752017c062811e801703cc260800b021a12ec2f685f10016178c2fe824306c2112c04783190be216342c983a5009e06ac0b085a8811f02442c6400b811e002c30684c10c1e023e08e85a1022a023c079411d801617b205ac92303d60caa041c0c30af1002e2d085dd0796020c00584c3006f0ed4109400b8016084c2fc400b81060b841358317016a05ac1cf80830be2178c01b85e1001603ae0f085d48017178c2f8836101d615042a581330b260dd42ef806d0b7615dc08e800a806f09ac18b80b506c209842c3861d0c320ab417380eb0a7a14fc2a0852f0a56152c49485ff01de182423f821900621c8c249846b0b360dd401b8615057a157c168416b82d6020c2f883cb0772) (q (ReplayFast.packedGroup 6 0x176439d813709b2089c04280e68057004400f804300ae15042a5836110e611a423e84930832025429e8913095a074434c84990c8e175c2ed8759026e157c32f8529030a08fa008c01f0086015c2a0854b06c221cc04a80dd0056090439d822701020ffc3a9846b04b6010c02b853d12260d8423e85410a96124c04085db0bae08f4439846907da197c09a806f01221d3c4ad8497093e12bc02c84030abe22cc28080108057010c02b85470a460b3435c401f812a12b4010802b003e08f412081f90062191200fc02b010e025408a804300ae15042a5836110e611f424983ed0a7a244c4a084ad03a21a6420184970936126400f803301de0034058801d0072065c3144039801a03740ce8187014e04dc26c80ab128600e442e40a78b1616242a986448057021c12d8087037a010c02b85410a960d84439847d0926025429e8913095a00840e8869908060dfc24d84c307fe11a402b853f0a56010c36085a30b4e00ac01480bb0d79021e02180570a82152c1b0887308d2025406e8067047a09040fc870b00de021c0d4809100db01b43a44095812a010c04fc2210d6902563948095085605ac0378643013e096c030409f8086015c2a0854b06c221cc23487370056024439640958e52010c05b809480c3010c02b85410a960d84439846908fa124c20c85470a4614fc295853d1226097c0e886990e6e06ec22384970932172c2e3895b0abe117439682e300c205fa04ac04306c211f402b85410a96124c2a385230452025409b81f9015608f401c825f1102061c35a4095812a027c04dc09b0c85027e12086b68137015c2a385230429025604a82410e4d025602b85470a46010c1668642811b19240de86fa811712642af404b808e004c0108079009602543aa407b801601ec0a6404b80421d5403c804b01ba008408a80b1001a06fc2f4864b026e136405580df001e036c36180390196058c0e0817a810b031c0e785388097012c03c8021010203bc3aa408180420cda025c07900421de41ff804300421de40e282b30e8a010c010808d009e097c28d89130d32125c28f854b008600842f585e70ede0d6c025808110e5011e023808509761d62042c75b008f004c02380850976138439b40858856091c06e83c90e72073411381b1024a04cc2ab4047807e004c023809a80db00ac39f4047897605dc3278737016205dc010808500de0454251824b02aa015c2a384d30a82152c02183610e26009c0e981d5034a069c3a4847f0432124c20c86c7011601b43b0800d06ea011c462809f0ed618f43b3409f86ea0bfc02380bd0405026e01f801300661ce404d818b0039026e32880330356015c2a385230a82152c021836101ba1b243a5821d059a11a411e802b0e161da40378090812f08843614095848e021e21580dd039a089c0a4408188d2256c3b2407d80421d5203cc0210e6500fe010803f0ef5013e152864a807f12ec3bc403181de130a009c65d0cce00840098141008600c400a8656806300fc02b85470a46010c009804f0cae188412182cd0cb1004e08a804f095a008401882470026198a038c06908d20482018c071007e015c2a0854b0a7a244c4a0804306c2013c23e80d90d32074424d8499088e19942c785910382086401880670926106420183ed08ba10941eb8537061a19ac26384fb0cd2087c040893680e300fc02b85470a46013c0108147121203643328621020e1962027c673097619d201fc0210cdd00ce01084c2800306f400040238626090c021810d0432008c06280c9005e10c423280328037010c23e805101a613540b4894104c6053c00d402189820b9401f8043009e08bc1218021014e01a2027c0430686193c172803f009e17cc2fb808b0001013e01087728003090c086804302fa0ad40c0825f01aa035c235846d0a361474489809f02e223f434c840300e2013c24d80008067008c03c8407033e152c23e835b0922124c043846d030e0994019814b09fa05b2025c06104820ea4021835b08fa0a2446b825f08d6146c28e891311fa14ac48781d107060dfc2af818d0755006e02180c304460ea404a835b08fa09040c8872301a6006c26a84cd01e605a42c089410aea243c0e881730926126c2018187016900fe17284ad007e0dcc025813d0d5217d439b800d0152089c08880770202025c071404b807e193c354804b0e0a1d62025c37302720c0c3b380dd008600843b9835b001a1cdc2fa82e5095a1d240888219048201bc3ac80b101161b1c46b809b084610643b5876100fa012c462409b82ae18f204bc0b1049d00fe01f802100d20ea4021835b05ca11f435485f30bee19cc096813b0186088c3b581df0eb224243a4824103221c8c069801b09aa13340798581128215d414282870d3205cc082849b030e00a201fc02100d2010c060864f0d521cdc33980e901861d642158247039a01bc045894903061b1c078803f09ae136c47e88cd099e018c085809b012e09b41d582e300ba0b1c3b340c180860084034835b05ca11f432785f30bee19cc3a482230482064439185c301a6006c0de84d5099a03cc0b48581128215d434c81d102e6124c24d8407016b0a4c01440af84421a22053c67302b2010a04ac905067a077a010c4c1004101e6122825080cf167402140638752046202bc5450085006e069801a808f08c4023402f838e) (ReplayFast.packedGroup 5 0x88c07680210ef61d543a2801b0235001600184bb000201e439c80170e4d000e3a4803900ae1504494854b0a7a250404480330002010c1b4847f1182000c3ac86a9004e070c10d86c6800711fc10c8492800300bc25d80030026007c011822700160004008804304a600ac08680570a7a010c2eb85db0eb6090c093822b01fe022c45b4003805e007401784a10046007c0e68013044e038405c80b102060034005800100ae14f40218011008a072c00182210b4a1b240f0822b000a111c00c4003803e000c0098023044e03840178103039a011402a823d0396002c086800100ae14f4044847b017202c400685410a96010c1b08491000e11a42fd865f03c20582017c7590046004c00f822701c202e401940238002015c29e808900162304086801f0a8e148c2a0854b0086004435b873b0e9208842e985cf06c212ec12a874b0486049c11580ff006a132424c855f0326252445b81dd1151002e00886a1003e000c0088013005e07d40708227001608f4098800d0d2e01fc354400b805e010c01180110d5200740578007803e004c11381cd008a010c00080570a7a244c0e884470d320e0c07080b10a8e148c2a0854b0a7e23f41d28361002221cc12f84690376023c0f881ef017e032c0a8811f00ba23240db838b034a07840038269001602b4052402f804612b400080570a8e148c2a0854b0a7a250402183610022063c01b825504be21cc07f86a908d223244a481c30d3e1a240c381f680470044355801109761aa200fc001003e1cdc25d80570a7a0b4c2a3852300861ce4115844700461ad411084c901fe06ec20c842308ba0c3439540238086027c04d401f80221a72000c0430042025c010875500720074009807907fe000c00f8043007e12b40088021016212840008015004603841138103039a011402a802f0752011c0dd804b08d207bc0bc865f03e223240a8800501f603e41c481e1007616fc0518205081a017a025c35b08fa077c43980bf0ad601340f688cd11ca0c84035876504de1d7a023c227039a011408180e1094202c412184ad04be0ad428d8469045607bc0bc865f088e054400280ad03c100be01c807900260ffc010876e804700fc00f801300f200e41ff80210e8a0084011876e800300e4250801d002601e41ff801f008600fc25680110042050c0008227039a013c15a888508d207bc32f81ad0009000601780210ca6180430286d900021e52017c02100460234017403980421de2018c0210d49007e01086a50023004c023804b003e010c008802b84421ae200fc0430022086411080950d8e03bc35b4011812a037400f8011005608f4120800d0c8e))) (q (ReplayFast.packedGroup 4 0x26003800301d20004021800901de002c02b8541000a152c32f800f08fa05bc20c80110382004c11e812f026a028403a809d08ba0c6c0db40138002010c02b85410a9611f40b7841904460da4439853f119a14f448983a501da1a640e884970936111c20182b908ba01a418680c300c602cc0b282630532182c01440118002010c00580570a82152c007847d02de001c00480050cbe14fc47e853d12260e9400180ef01d2088c0768021028e04bc11e80670d320e0c24b82b900d2030c0fe816501260674316400f800e002400180ef09761d6a005c00700060024077807c8013001c001800101da008439480e90942091c08a842b121208c411a8237028e07640eb8009034e070403d80a1013a01dc0dc800f02ce08b41f4848704ba083c07e845c800f1d64010800101da001c0a080330072010c00182cb0492111c354876b002a01243274007800600cc39b815d0eb1001600080ed08d211dc04180688007000c25d8003000a001c005873b0086000411180570a82152c1b4874b10e611a4036847d02de106418c869f094214fc466853d0a5e0e940768021057201a445e80c300c615dc067833b02ca09b439e803d054e0c3417c81470c8a1d0426e80f5035d002e02b8541125200040768043002e0a3c02880710eb5001e00180010086) (q (ReplayFast.packedGroup 3 0x1c00680050cbe043a007c0090d420084005800700860034002865f00ae15041d280090006000411180ed04ee03dc034823d0186158c0338165033a00b2006c00d000e008400784bb03cd003e006804300420004076800902820054068810d0446013c2cf400d801200c2005c021000203b400481410086003c03c80570a8224a429e80890006002c24280070002010c11180ed00220434068807308420264394841500d208f405f800d0c8617240208315076a044c395805b004a1cbc07280cc8023002434e400b8086008400080ed00120504005800f802a1a72005c04300f20024000822300ca108431380610d5d) (ReplayFast.packedGroup 1 0x53000e12ec00080ed001a000c039806903fe002c00382770eb5000e007800300121a82001c0030016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14339 : (runProg 6 (evenMask 217) (s14339,get4 s14339 0) p14339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h32 h64 h78 h84 h87 h96 h118 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s14339 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6240 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1391,Z2575,Z4493⟩,⟨⟨(R Z347 u87 87),(R Z7310 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1781,(R u43 Z3018 43),(R Z5027 u62 62)⟩,⟨Z613,Z2088,Z3521,(R (R Z5410 u62 62) u84 84)⟩,⟨Z993,(R u45 Z2310 45),Z3883,(R (R (R Z5586 u23 23) u62 62) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6340,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1431 32),Z2643,(R (R Z4737 u23 23) u87 87)⟩,⟨⟨Z388,(R Z7374 u16 16),Z388,Z388⟩,Z1862,(R u109 Z3141 109),(R (R (R Z5224 u23 23) u29 29) u87 87)⟩,⟨Z724,Z2176,Z3618,(R (R Z5459 u22 22) u29 29)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R u45 Z2330 45),(R (R Z4200 u23 23) u87 87),(R (R Z5744 u29 29) u124 124)⟩⟩,⟨⟨⟨Z159,Z6544,Z159,Z159⟩,(R u32 Z1579 32),(R (R Z2757 u22 22) u56 56),(R Z4812 u22 22)⟩,⟨(R u14 Z460 14),Z1967,(R u128 (R u120 Z3304 120) 128),(R (R (R Z5334 u23 23) u84 84) u87 87)⟩,⟨(R (R Z826 u78 78) u96 96),(R u107 Z2227 107),Z3760,(R (R Z5525 u23 23) u87 87)⟩,⟨(R u120 Z1243 120),(R u45 (R u43 Z2395 43) 45),(R (R (R Z4314 u22 22) u23 23) u87 87),Z6000⟩⟩,⟨⟨⟨(R u14 Z262 14),Z6794,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1678,(R u49 Z2902 49),(R Z4961 u22 22)⟩,⟨(R u107 Z548 107),Z2048,Z3452,(R (R Z5366 u29 29) u84 84)⟩,⟨(R (R Z908 u22 22) u26 26),(R u43 Z2248 43),Z3820,(R (R (R Z5557 u23 23) u62 62) u87 87)⟩,⟨Z1341,(R u113 Z2516 113),(R (R Z4392 u23 23) u87 87),Z6092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6264 u16 16),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1408,(R u49 Z2591 49),Z4512⟩,⟨⟨(R Z351 u87 87),(R Z7338 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,(R u107 Z1815 107),(R Z3047 u124 124),(R (R (R Z5194 u23 23) u84 84) u87 87)⟩,⟨Z617,(R u120 Z2092 120),Z3553,(R (R (R (R Z5420 u22 22) u23 23) u29 29) u87 87)⟩,⟨Z997,(R u109 Z2314 109),(R (R Z3993 u23 23) u87 87),(R Z5631 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6384,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1461 u84 84) u96 96) u124 124),(R u120 Z2666 120),(R (R (R Z4785 u23 23) u84 84) u87 87)⟩,⟨⟨Z394,(R Z7464 u118 118),Z394,Z394⟩,Z1888,(R u128 Z3196 128),(R (R (R Z5233 u23 23) u62 62) u87 87)⟩,⟨(R Z748 u16 16),Z2202,Z3656,(R (R (R (R Z5510 u23 23) u26 26) u29 29) u87 87)⟩,⟨(R Z1091 u87 87),(R u45 (R u14 Z2336 14) 45),(R (R (R Z4260 u23 23) u84 84) u87 87),(R Z5821 u62 62)⟩⟩,⟨⟨⟨Z178,Z6560,Z178,Z178⟩,Z1611,(R (R Z2811 u23 23) u56 56),(R (R Z4820 u23 23) u87 87)⟩,⟨Z489,(R Z1992 u118 118),Z3325,(R (R (R Z5339 u23 23) u84 84) u87 87)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2233 107),Z3765,(R (R (R Z5530 u23 23) u62 62) u87 87)⟩,⟨(R Z1278 u26 26),(R u109 (R u107 Z2421 107) 109),(R (R (R Z4370 u23 23) u26 26) u87 87),Z6036⟩⟩,⟨⟨⟨Z286,Z6824,Z286,Z286⟩,(R u113 (R u65 Z1720 65) 113),Z2946,(R (R Z4970 u23 23) u87 87)⟩,⟨(R u107 Z557 107),Z2053,Z3463,(R (R (R Z5371 u29 29) u62 62) u84 84)⟩,⟨(R Z932 u84 84),(R u43 Z2252 43),Z3858,(R (R Z5565 u23 23) u87 87)⟩,⟨Z1349,(R u113 Z2521 113),(R (R Z4402 u23 23) u87 87),Z6124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6296,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1412,(R u113 Z2614 113),Z4592⟩,⟨⟨Z363,(R Z7354 u16 16),Z363,Z363⟩,Z1837,(R Z3075 u64 64),(R Z5201 u84 84)⟩,⟨(R u109 Z657 109),Z2097,Z3561,(R (R (R (R Z5428 u22 22) u23 23) u87 87) u124 124)⟩,⟨Z1001,(R u109 Z2319 109),(R (R Z4067 u23 23) u87 87),(R (R Z5661 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6456,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1513 u94 94),(R u49 Z2692 49),(R Z4792 u84 84)⟩,⟨⟨Z404,Z7526,Z404,Z404⟩,(R u109 Z1925 109),(R Z3234 u64 64),(R (R Z5265 u29 29) u124 124)⟩,⟨Z774,(R u43 Z2212 43),Z3684,(R (R (R Z5515 u23 23) u26 26) u87 87)⟩,⟨Z1127,(R u109 Z2358 109),(R (R Z4264 u26 26) u84 84),Z5956⟩⟩,⟨⟨⟨Z194,Z6620,Z194,Z194⟩,(R Z1621 u96 96),(R u128 (R u120 Z2871 120) 128),(R (R Z4825 u23 23) u87 87)⟩,⟨(R u43 Z519 43),Z2017,Z3397,(R (R Z5351 u26 26) u84 84)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2237 107),Z3773,(R (R (R Z5535 u23 23) u29 29) u87 87)⟩,⟨Z1284,(R (R Z2459 u16 16) u64 64),(R (R Z4374 u23 23) u87 87),Z6056⟩⟩,⟨⟨⟨Z302,Z6843,Z302,Z302⟩,Z1768,Z2979,(R (R (R Z4976 u23 23) u87 87) u124 124)⟩,⟨(R Z586 u16 16),Z2064,Z3488,(R Z5396 u84 84)⟩,⟨Z982,(R u107 Z2273 107),Z3862,(R (R (R Z5574 u23 23) u87 87) u124 124)⟩,⟨(R Z1356 u94 94),(R u49 Z2529 49),(R (R (R Z4412 u23 23) u87 87) u124 124),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6320,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1420 32),Z2628,Z4648⟩,⟨⟨(R Z377 u16 16),(R (R Z7358 u16 16) u118 118),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1853,(R u45 Z3117 45),(R Z5210 u22 22)⟩,⟨(R u109 Z664 109),(R u109 (R u107 Z2140 107) 109),Z3613,(R (R Z5442 u22 22) u26 26)⟩,⟨Z1006,(R u109 Z2326 109),(R Z4116 u62 62),(R Z5727 u29 29)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6480 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1517 u94 94),(R u113 Z2726 113),(R Z4798 u84 84)⟩,⟨(R u1 Z420 1),Z1959,Z3263,(R (R (R (R Z5329 u23 23) u29 29) u84 84) u87 87)⟩,⟨Z810,(R u43 Z2222 43),Z3737,(R (R (R Z5520 u23 23) u26 26) u87 87)⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z2381 u78 78),(R Z4291 u84 84),Z5976⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6680,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 (R u30 Z1626 30) 32),(R u128 (R u120 Z2884 120) 128),(R (R (R Z4938 u23 23) u84 84) u87 87)⟩,⟨(R u43 Z531 43),Z2043,Z3434,(R Z5358 u84 84)⟩,⟨Z883,(R u43 Z2243 43),Z3810,(R (R (R (R Z5540 u23 23) u29 29) u62 62) u87 87)⟩,⟨Z1293,(R u113 Z2506 113),(R (R (R Z4378 u23 23) u29 29) u87 87),Z6076⟩⟩,⟨⟨⟨Z333,(R Z6920 u16 16),Z333,Z333⟩,Z1774,Z2992,(R Z5000 u62 62)⟩,⟨Z602,(R u120 Z2081 120),Z3498,(R Z5402 u84 84)⟩,⟨(R Z986 u84 84),(R u45 Z2300 45),Z3868,(R (R (R Z5579 u23 23) u62 62) u87 87)⟩,⟨Z1382,(R u113 Z2550 113),(R (R (R Z4416 u23 23) u62 62) u87 87),Z6196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6248 u16 16),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1397,(R u49 Z2576 49),Z4494⟩,⟨⟨Z348,(R Z7332 u16 16),Z348,Z348⟩,Z1782,(R u107 Z3041 107),(R Z5040 u62 62)⟩,⟨Z614,(R u120 Z2089 120),Z3545,(R Z5411 u84 84)⟩,⟨Z994,(R u45 Z2311 45),Z3884,(R (R Z5603 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6356,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1432 32),Z2648,(R Z4749 u62 62)⟩,⟨⟨Z390,(R (R Z7388 u16 16) u118 118),Z390,Z390⟩,Z1879,(R u109 Z3147 109),(R (R Z5229 u23 23) u87 87)⟩,⟨Z735,Z2177,Z3619,(R Z5480 u22 22)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u45 Z2331 45),(R (R (R Z4257 u23 23) u84 84) u87 87),(R (R Z5751 u29 29) u124 124)⟩⟩,⟨⟨⟨Z161,Z6548,Z161,Z161⟩,(R u32 Z1582 32),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z4813 u23 23) u26 26) u87 87)⟩,⟨(R u14 Z472 14),Z1968,(R u128 (R (R Z3313 u96 96) u124 124) 128),(R (R (R Z5335 u23 23) u84 84) u87 87)⟩,⟨(R (R Z827 u78 78) u96 96),(R u107 Z2228 107),Z3762,(R (R Z5526 u23 23) u87 87)⟩,⟨Z1254,(R u109 (R u107 Z2409 107) 109),(R Z4366 u22 22),Z6012⟩⟩,⟨⟨⟨Z276,Z6796,Z276,Z276⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2908 49),(R (R (R Z4966 u23 23) u26 26) u87 87)⟩,⟨(R u107 Z551 107),Z2049,Z3454,(R (R Z5367 u29 29) u84 84)⟩,⟨Z926,(R u43 Z2249 43),Z3830,(R (R Z5558 u23 23) u87 87)⟩,⟨Z1342,(R u113 Z2517 113),(R (R Z4396 u23 23) u87 87),(R Z6108 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6272 u16 16),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1409,(R u113 Z2602 113),(R Z4517 u29 29)⟩,⟨⟨(R Z352 u87 87),(R Z7343 u16 16),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u107 Z1819 107),Z3067,(R Z5196 u84 84)⟩,⟨Z618,Z2093,Z3555,(R (R (R Z5422 u22 22) u23 23) u87 87)⟩,⟨Z998,(R u109 Z2315 109),(R (R Z3995 u23 23) u87 87),(R (R Z5644 u26 26) u124 124)⟩⟩,⟨⟨⟨Z87,Z6392,Z87,Z87⟩,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z2678 u84 84) u124 124),(R Z4787 u84 84)⟩,⟨⟨Z396,Z7502,Z396,Z396⟩,Z1889,(R (R Z3209 u94 94) u118 118),(R (R Z5234 u23 23) u87 87)⟩,⟨(R Z749 u16 16),Z2203,Z3672,(R (R (R Z5512 u23 23) u26 26) u87 87)⟩,⟨(R Z1094 u87 87),(R u45 (R u14 Z2338 14) 45),(R (R Z4261 u26 26) u84 84),(R Z5861 u124 124)⟩⟩,⟨⟨⟨Z182,Z6604,Z182,Z182⟩,Z1614,(R u120 Z2819 120),(R (R Z4821 u23 23) u87 87)⟩,⟨Z499,(R Z1993 u118 118),Z3328,(R (R Z5340 u26 26) u84 84)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2234 107),Z3767,(R (R Z5531 u23 23) u87 87)⟩,⟨(R (R Z1279 u26 26) u29 29),Z2435,(R (R (R Z4371 u23 23) u26 26) u87 87),(R Z6040 u16 16)⟩⟩,⟨⟨⟨Z289,Z6829,Z289,Z289⟩,(R u113 (R u65 Z1723 65) 113),Z2949,(R (R Z4972 u23 23) u87 87)⟩,⟨(R u107 Z558 107),Z2054,Z3464,(R (R Z5372 u29 29) u84 84)⟩,⟨(R Z958 u23 23),(R u107 Z2269 107),Z3859,(R (R (R Z5570 u23 23) u62 62) u87 87)⟩,⟨Z1353,(R u49 Z2523 49),(R (R Z4403 u23 23) u87 87),Z6132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6304,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1413,(R u113 Z2616 113),Z4596⟩,⟨⟨Z365,(R Z7355 u16 16),Z365,Z365⟩,Z1840,(R Z3077 u64 64),(R Z5203 u84 84)⟩,⟨(R u109 Z659 109),(R u45 (R u43 Z2103 43) 45),Z3572,(R (R (R (R Z5429 u22 22) u23 23) u62 62) u87 87)⟩,⟨Z1002,(R u109 Z2320 109),(R (R Z4068 u23 23) u87 87),(R Z5662 u29 29)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6464,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1514 u94 94),(R u49 Z2693 49),(R Z4794 u84 84)⟩,⟨⟨Z405,(R Z7593 u118 118),Z405,Z405⟩,Z1943,(R Z3235 u64 64),(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87)⟩,⟨Z775,(R u43 Z2213 43),Z3708,(R (R (R Z5516 u23 23) u26 26) u87 87)⟩,⟨Z1133,(R u109 Z2360 109),(R Z4281 u84 84),Z5960⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6624,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1622 u87 87) u96 96),(R u128 (R u120 Z2874 120) 128),Z4844⟩,⟨(R u43 Z522 43),Z2018,Z3399,(R Z5355 u84 84)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u107 Z2239 107),Z3774,(R (R (R Z5536 u23 23) u29 29) u87 87)⟩,⟨Z1286,(R (R Z2460 u16 16) u64 64),(R (R Z4375 u23 23) u87 87),Z6064⟩⟩,⟨⟨⟨Z309,(R Z6844 u118 118),Z309,Z309⟩,Z1770,Z2982,(R (R (R Z4977 u23 23) u62 62) u87 87)⟩,⟨(R Z588 u16 16),Z2067,Z3489,(R Z5398 u84 84)⟩,⟨(R (R Z983 u84 84) u87 87),(R u107 Z2275 107),Z3863,(R (R (R Z5575 u23 23) u62 62) u87 87)⟩,⟨(R Z1359 u94 94),(R u49 Z2530 49),(R (R (R Z4413 u23 23) u62 62) u87 87),(R Z6156 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6328,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1421,Z2636,Z4674⟩,⟨⟨(R Z378 u16 16),(R Z7371 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1858,(R u45 Z3119 45),(R Z5217 u22 22)⟩,⟨(R u30 (R u14 Z679 14) 30),(R u109 (R u107 Z2141 107) 109),Z3614,(R Z5445 u22 22)⟩,⟨Z1007,(R u109 Z2327 109),Z4120,(R (R Z5730 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6484,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1518,(R Z2731 u118 118),(R (R (R Z4799 u22 22) u23 23) u87 87)⟩,⟨(R u1 Z423 1),Z1962,(R u128 (R u120 Z3292 120) 128),(R (R (R Z5331 u23 23) u84 84) u87 87)⟩,⟨Z812,(R u43 Z2223 43),Z3756,(R (R (R Z5521 u23 23) u29 29) u87 87)⟩,⟨Z1201,(R u45 (R u43 Z2383 43) 45),(R Z4292 u84 84),Z5984⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6696 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 (R u30 Z1627 30) 32),(R u128 (R u120 Z2886 120) 128),(R (R Z4950 u62 62) u84 84)⟩,⟨(R u107 Z542 107),Z2044,Z3436,(R (R Z5361 u62 62) u84 84)⟩,⟨(R (R Z904 u22 22) u26 26),(R u43 Z2245 43),Z3811,(R (R (R Z5541 u23 23) u29 29) u87 87)⟩,⟨Z1305,(R u113 Z2509 113),(R (R (R Z4379 u23 23) u29 29) u87 87),Z6080⟩⟩,⟨⟨⟨Z335,(R Z7173 u16 16),Z335,Z335⟩,Z1775,Z2999,(R (R Z5009 u29 29) u124 124)⟩,⟨Z604,Z2084,Z3500,(R Z5403 u84 84)⟩,⟨Z990,(R u45 Z2301 45),Z3875,(R (R Z5580 u23 23) u87 87)⟩,⟨Z1383,(R u113 Z2551 113),(R (R Z4418 u23 23) u87 87),Z6204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6254 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1404,(R u49 Z2579 49),Z4495⟩,⟨⟨(R Z349 u87 87),(R Z7333 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u43 Z1789 43),(R u107 Z3044 107),(R Z5045 u62 62)⟩,⟨Z615,Z2090,Z3546,(R (R (R (R Z5418 u22 22) u23 23) u26 26) u87 87)⟩,⟨Z995,(R u45 Z2312 45),Z3885,(R Z5620 u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6364,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1433,(R Z2651 u56 56),(R Z4768 u84 84)⟩,⟨⟨Z391,(R (R Z7393 u16 16) u118 118),Z391,Z391⟩,Z1885,(R u109 Z3150 109),(R (R Z5230 u23 23) u87 87)⟩,⟨(R Z746 u16 16),Z2178,Z3620,(R Z5487 u22 22)⟩,⟨Z1076,(R u45 (R u14 Z2333 14) 45),(R (R (R Z4258 u23 23) u84 84) u87 87),Z5802⟩⟩,⟨⟨⟨Z172,Z6552,Z172,Z172⟩,Z1591,(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R Z4814 u23 23) u87 87)⟩,⟨(R u14 Z477 14),(R Z1990 u118 118),Z3322,(R (R (R (R Z5337 u23 23) u84 84) u87 87) u124 124)⟩,⟨(R Z828 u96 96),(R u107 Z2229 107),Z3763,(R (R Z5527 u23 23) u87 87)⟩,⟨(R (R Z1275 u26 26) u29 29),(R u109 (R u107 Z2419 107) 109),(R Z4368 u22 22),(R Z6016 u118 118)⟩⟩,⟨⟨⟨Z277,Z6801,Z277,Z277⟩,(R u49 (R u1 Z1694 1) 49),(R u49 Z2911 49),(R (R Z4967 u23 23) u87 87)⟩,⟨(R u107 Z554 107),Z2050,Z3460,(R (R Z5368 u29 29) u84 84)⟩,⟨Z927,(R u43 Z2250 43),Z3842,(R (R Z5561 u23 23) u87 87)⟩,⟨Z1347,(R u113 Z2518 113),(R (R Z4400 u23 23) u87 87),Z6112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6280 u16 16) u118 118),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1410,(R u113 Z2603 113),(R Z4536 u29 29)⟩,⟨⟨Z353,(R Z7347 u16 16),Z353,Z353⟩,(R u107 Z1827 107),(R Z3073 u64 64),(R (R Z5197 u29 29) u84 84)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u120 Z2094 120),Z3557,(R (R (R Z5423 u22 22) u23 23) u87 87)⟩,⟨Z999,(R u109 Z2316 109),(R (R Z3996 u23 23) u87 87),(R Z5658 u29 29)⟩⟩,⟨⟨⟨Z88,Z6420,Z88,Z88⟩,(R (R (R Z1465 u84 84) u96 96) u124 124),(R u49 Z2682 49),(R (R Z4788 u29 29) u84 84)⟩,⟨⟨Z400,Z7507,Z400,Z400⟩,(R u45 Z1892 45),Z3211,(R (R Z5244 u26 26) u124 124)⟩,⟨Z772,Z2204,Z3674,(R (R (R Z5513 u23 23) u26 26) u87 87)⟩,⟨Z1122,(R u109 Z2356 109),(R (R Z4262 u26 26) u84 84),(R (R Z5866 u62 62) u124 124)⟩⟩,⟨⟨⟨Z185,Z6612,Z185,Z185⟩,Z1617,(R u120 Z2821 120),(R (R (R Z4823 u23 23) u87 87) u124 124)⟩,⟨Z501,(R Z1995 u118 118),Z3339,(R (R Z5344 u26 26) u84 84)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u107 Z2235 107),Z3769,(R (R (R Z5533 u23 23) u29 29) u87 87)⟩,⟨Z1281,(R Z2457 u16 16),(R (R (R Z4372 u23 23) u26 26) u87 87),Z6044⟩⟩,⟨⟨⟨(R Z295 u78 78),Z6840,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1731,Z2960,(R (R Z4973 u23 23) u87 87)⟩,⟨Z565,Z2058,Z3465,(R Z5392 u84 84)⟩,⟨(R Z959 u23 23),(R u107 Z2270 107),Z3860,(R (R Z5571 u23 23) u87 87)⟩,⟨(R Z1354 u94 94),(R u49 Z2524 49),(R (R Z4404 u23 23) u87 87),Z6140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6308,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1418 32),(R u113 Z2617 113),Z4620⟩,⟨⟨Z372,(R Z7356 u16 16),Z372,Z372⟩,Z1847,(R Z3078 u64 64),(R (R Z5206 u62 62) u84 84)⟩,⟨(R u109 Z660 109),(R u109 (R u107 Z2129 107) 109),Z3575,(R (R (R Z5430 u22 22) u23 23) u87 87)⟩,⟨Z1003,(R u109 Z2321 109),(R Z4113 u62 62),Z5693⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6472,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1515 u94 94),(R u49 Z2694 49),(R (R Z4796 u84 84) u124 124)⟩,⟨⟨Z406,Z7647,Z406,Z406⟩,Z1955,(R Z3236 u64 64),(R (R (R (R Z5327 u23 23) u26 26) u84 84) u87 87)⟩,⟨Z776,(R u43 Z2214 43),Z3716,(R (R (R (R Z5518 u23 23) u26 26) u87 87) u124 124)⟩,⟨(R (R Z1143 u94 94) u118 118),(R u109 Z2361 109),(R Z4283 u84 84),(R Z5968 u16 16)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6640 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1623 u87 87) u96 96),(R u128 (R u120 Z2875 120) 128),(R (R Z4857 u29 29) u62 62)⟩,⟨(R u43 Z525 43),Z2020,Z3432,(R Z5356 u84 84)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2240 107),Z3794,(R (R (R Z5537 u23 23) u29 29) u87 87)⟩,⟨Z1287,Z2483,(R (R Z4376 u23 23) u87 87),Z6070⟩⟩,⟨⟨⟨Z328,(R Z6917 u16 16),Z328,Z328⟩,Z1771,Z2990,(R (R Z4978 u23 23) u87 87)⟩,⟨(R Z590 u16 16),(R u120 Z2078 120),Z3491,(R (R Z5400 u84 84) u124 124)⟩,⟨(R (R Z984 u84 84) u87 87),(R u107 Z2277 107),Z3864,(R (R Z5576 u23 23) u87 87)⟩,⟨Z1360,(R u49 Z2531 49),(R (R (R Z4414 u23 23) u62 62) u87 87),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6332,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1422,Z2637,Z4692⟩,⟨⟨Z381,(R Z7372 u16 16),Z381,Z381⟩,Z1859,(R u109 Z3137 109),(R (R (R Z5222 u23 23) u26 26) u87 87)⟩,⟨(R u30 (R u14 Z688 14) 30),Z2155,Z3615,(R Z5449 u22 22)⟩,⟨Z1008,(R u109 Z2328 109),(R Z4193 u22 22),(R Z5738 u29 29)⟩⟩,⟨⟨⟨Z141,Z6516,Z141,Z141⟩,Z1572,(R (R Z2755 u56 56) u62 62),(R (R Z4800 u22 22) u26 26)⟩,⟨Z455,Z1964,(R u128 Z3293 128),(R (R (R Z5332 u23 23) u84 84) u87 87)⟩,⟨Z821,(R u43 Z2224 43),Z3758,(R (R Z5523 u23 23) u87 87)⟩,⟨(R u32 Z1218 32),(R u45 (R u43 Z2393 43) 45),(R Z4294 u84 84),Z5988⟩⟩,⟨⟨⟨Z247,(R Z6765 u16 16),Z247,Z247⟩,(R u32 (R u30 Z1636 30) 32),(R u120 (R Z2889 u118 118) 120),(R (R (R Z4952 u22 22) u23 23) u87 87)⟩,⟨(R u107 Z545 107),Z2046,Z3437,(R Z5362 u84 84)⟩,⟨(R (R Z905 u22 22) u26 26),(R u43 Z2246 43),Z3813,(R (R Z5553 u23 23) u87 87)⟩,⟨Z1335,(R u113 Z2511 113),(R (R (R Z4380 u23 23) u29 29) u87 87),Z6084⟩⟩,⟨⟨⟨Z341,(R Z7174 u16 16),Z341,Z341⟩,Z1779,(R u43 Z3005 43),(R (R Z5010 u29 29) u62 62)⟩,⟨Z608,(R u120 Z2085 120),Z3506,(R (R Z5406 u62 62) u84 84)⟩,⟨Z991,(R u45 Z2307 45),Z3880,(R (R (R (R Z5584 u23 23) u62 62) u87 87) u124 124)⟩,⟨Z1384,(R u113 Z2556 113),(R (R Z4420 u23 23) u87 87),(R Z6220 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z6256 u16 16),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1407,(R u49 Z2588 49),(R Z4508 u62 62)⟩,⟨⟨(R Z350 u87 87),(R Z7337 u16 16),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u43 Z1801 43),(R u107 Z3045 107),(R Z5049 u62 62)⟩,⟨Z616,(R u120 Z2091 120),Z3547,(R (R (R Z5419 u22 22) u23 23) u87 87)⟩,⟨Z996,(R u109 Z2313 109),Z3970,(R Z5624 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6372,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1442,(R u120 Z2660 120),(R Z4771 u26 26)⟩,⟨⟨Z393,Z7445,Z393,Z393⟩,Z1886,(R u109 Z3151 109),(R (R (R Z5232 u23 23) u87 87) u124 124)⟩,⟨(R Z747 u16 16),Z2201,Z3654,(R (R (R Z5509 u23 23) u26 26) u87 87)⟩,⟨Z1077,(R u45 Z2334 45),(R (R (R Z4259 u23 23) u84 84) u87 87),Z5806⟩⟩,⟨⟨⟨Z176,(R Z6556 u118 118),Z176,Z176⟩,Z1610,Z2787,(R (R (R Z4815 u23 23) u29 29) u87 87)⟩,⟨Z488,Z1991,Z3324,(R (R (R (R Z5338 u23 23) u62 62) u84 84) u87 87)⟩,⟨(R (R Z829 u78 78) u96 96),(R u107 Z2230 107),Z3764,(R (R (R Z5529 u23 23) u87 87) u124 124)⟩,⟨(R (R Z1276 u26 26) u29 29),(R u109 (R u107 Z2420 107) 109),(R (R (R Z4369 u23 23) u26 26) u87 87),Z6032⟩⟩,⟨⟨⟨Z285,Z6819,Z285,Z285⟩,(R u113 (R u65 Z1714 65) 113),Z2942,(R (R (R Z4968 u23 23) u29 29) u87 87)⟩,⟨(R u107 Z556 107),Z2051,Z3462,(R (R (R Z5370 u29 29) u84 84) u124 124)⟩,⟨Z928,(R u43 Z2251 43),Z3854,(R (R (R Z5564 u23 23) u62 62) u87 87)⟩,⟨Z1348,(R u113 Z2520 113),(R (R Z4401 u23 23) u87 87),Z6116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6284 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1411,(R u113 Z2605 113),(R (R Z4548 u29 29) u62 62)⟩,⟨⟨Z359,(R (R Z7349 u16 16) u118 118),Z359,Z359⟩,(R u107 Z1828 107),(R Z3074 u64 64),(R Z5200 u84 84)⟩,⟨(R u45 Z631 45),(R u120 Z2095 120),Z3559,(R (R (R Z5426 u22 22) u23 23) u87 87)⟩,⟨Z1000,(R u109 Z2317 109),(R (R Z4065 u23 23) u87 87),(R (R Z5660 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6452,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1503,(R u49 Z2688 49),(R Z4791 u84 84)⟩,⟨⟨Z403,Z7523,Z403,Z403⟩,(R u109 Z1918 109),(R Z3232 u64 64),(R Z5246 u26 26)⟩,⟨Z773,Z2205,Z3680,(R (R (R Z5514 u23 23) u26 26) u87 87)⟩,⟨Z1124,(R u109 Z2357 109),(R (R Z4263 u26 26) u84 84),(R (R Z5872 u62 62) u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6616 u118 118),(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R Z1620 u87 87) u96 96),(R Z2839 u87 87),(R (R (R Z4824 u23 23) u62 62) u87 87)⟩,⟨Z512,Z2006,Z3395,(R (R Z5346 u26 26) u84 84)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u107 Z2236 107),Z3771,(R (R (R Z5534 u23 23) u29 29) u87 87)⟩,⟨Z1283,(R (R Z2458 u16 16) u64 64),(R (R Z4373 u23 23) u87 87),Z6048⟩⟩,⟨⟨⟨Z300,Z6841,Z300,Z300⟩,Z1742,(R (R Z2968 u26 26) u62 62),(R (R Z4974 u23 23) u87 87)⟩,⟨Z579,Z2060,Z3467,(R (R Z5394 u84 84) u124 124)⟩,⟨Z960,(R u107 Z2272 107),Z3861,(R (R Z5572 u23 23) u87 87)⟩,⟨(R Z1355 u94 94),(R u49 Z2526 49),(R (R (R Z4410 u23 23) u87 87) u124 124),Z6144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6312,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1419 32),Z2626,Z4624⟩,⟨⟨(R Z374 u16 16),(R Z7357 u16 16),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1849,Z3105,(R (R (R Z5208 u22 22) u23 23) u87 87)⟩,⟨(R u109 Z663 109),(R u109 (R u107 Z2139 107) 109),Z3578,(R (R Z5434 u22 22) u26 26)⟩,⟨Z1004,(R u109 Z2325 109),(R Z4115 u62 62),Z5701⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6476,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1516 u94 94),(R u113 Z2720 113),(R (R Z4797 u62 62) u84 84)⟩,⟨⟨(R u1 Z414 1),(R Z7744 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1957,Z3237,(R (R (R Z5328 u23 23) u84 84) u87 87)⟩,⟨Z808,(R u43 Z2221 43),Z3719,(R (R (R (R Z5519 u23 23) u26 26) u62 62) u87 87)⟩,⟨(R (R Z1145 u94 94) u118 118),(R u109 Z2363 109),(R Z4289 u84 84),Z5972⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6676 u118 118),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1624 u87 87),(R u128 (R u120 Z2883 120) 128),(R (R Z4923 u23 23) u87 87)⟩,⟨(R u43 Z530 43),Z2021,Z3433,(R Z5357 u84 84)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2241 107),Z3800,(R (R (R (R Z5539 u23 23) u29 29) u87 87) u124 124)⟩,⟨Z1292,(R u49 Z2505 49),(R (R (R Z4377 u23 23) u29 29) u87 87),Z6072⟩⟩,⟨⟨⟨Z331,(R Z6918 u16 16),Z331,Z331⟩,Z1772,Z2991,(R Z4982 u26 26)⟩,⟨(R Z591 u16 16),Z2080,Z3496,(R (R Z5401 u62 62) u84 84)⟩,⟨(R (R Z985 u84 84) u87 87),(R u45 Z2299 45),Z3866,(R (R (R Z5578 u23 23) u87 87) u124 124)⟩,⟨Z1381,(R u49 Z2532 49),(R (R (R Z4415 u23 23) u62 62) u87 87),Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6336 u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1423,Z2642,Z4706⟩,⟨⟨Z382,(R (R Z7373 u16 16) u118 118),Z382,Z382⟩,Z1861,(R u109 Z3139 109),(R (R Z5223 u23 23) u87 87)⟩,⟨(R (R u14 Z693 14) u16 16),Z2175,Z3616,(R Z5453 u22 22)⟩,⟨Z1009,Z2329,(R Z4195 u22 22),(R (R Z5741 u29 29) u62 62)⟩⟩,⟨⟨⟨Z158,Z6540,Z158,Z158⟩,(R u32 Z1578 32),(R (R (R Z2756 u22 22) u56 56) u62 62),(R Z4801 u22 22)⟩,⟨Z459,Z1965,(R u128 (R u120 Z3298 120) 128),(R (R (R Z5333 u23 23) u84 84) u87 87)⟩,⟨(R (R Z824 u78 78) u96 96),(R u43 Z2225 43),Z3759,(R (R Z5524 u23 23) u87 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R u45 (R u43 Z2394 43) 45),(R Z4296 u84 84),Z5992⟩⟩,⟨⟨⟨(R u14 Z258 14),(R Z6769 u16 16),(R u14 Z258 14),(R u14 Z258 14)⟩,(R (R u32 (R Z1650 u16 16) 32) u64 64),Z2893,(R Z4954 u22 22)⟩,⟨(R u107 Z547 107),Z2047,Z3439,(R (R Z5365 u29 29) u84 84)⟩,⟨(R Z906 u22 22),(R u43 Z2247 43),Z3817,(R (R Z5554 u23 23) u87 87)⟩,⟨Z1337,(R u113 Z2513 113),(R (R Z4388 u23 23) u87 87),(R Z6088 u118 118)⟩⟩,⟨⟨⟨Z344,(R Z7176 u16 16),Z344,Z344⟩,Z1780,(R u43 Z3009 43),Z5023⟩,⟨Z612,(R u120 Z2087 120),Z3517,(R Z5407 u84 84)⟩,⟨Z992,(R u45 Z2309 45),Z3881,(R (R (R Z5585 u23 23) u87 87) u124 124)⟩,⟨Z1385,(R u113 Z2558 113),(R Z4468 u26 26),(R Z6236 u16 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14339 ok14339)
