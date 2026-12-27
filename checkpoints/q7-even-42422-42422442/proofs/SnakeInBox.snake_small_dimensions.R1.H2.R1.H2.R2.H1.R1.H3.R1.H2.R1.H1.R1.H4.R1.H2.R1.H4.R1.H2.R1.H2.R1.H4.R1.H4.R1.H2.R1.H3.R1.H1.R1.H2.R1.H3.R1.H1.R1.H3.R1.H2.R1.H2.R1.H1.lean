import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100065222352950) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 7600896311467144855576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 109964384813188) (lf 1098994316951322636) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040943823) (lf 17181327410) (lf 16040943823) (lf 16040943823))) (node (node (lf 110510650499207) (lf 113262785298510) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739076749) (lf 900806791993557022) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 130851011411976) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303956299961) (lf 8707745998485074772004) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 927828394321764490) (lf 131956429316208) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16443023509) (lf 15033794606) (lf 16443023509) (lf 16443023509)) (node (lf 778315) (lf 7231862344203410636812) (lf 778315) (lf 778315)) (node (lf 3195157) (lf 8707691961886615994416) (lf 3195157) (lf 3195157))) (node (node (lf 972878684850667668) (lf 900822189719748666) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911276715) (lf 8855337975369133785142) (lf 105015911276715) (lf 105015911276715)) (node (lf 7047274535) (lf 7231916388498450808846) (lf 7047274535) (lf 7047274535)) (node (lf 3375433) (lf 140750239547452) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1597579) (lf 15033565251) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 1116976278525280280) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 950373881725190182) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577312605488242360368) (lf 114361960628286) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7379454317793767399558) (lf 900819991971561526) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 837764099965665320) (lf 61026049810471) (lf 61026049810471)) (node (lf 132506252353737) (lf 747672308961034248) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056379) (lf 7231916401692590342182) (lf 2056379) (lf 2056379))) (node (node (lf 936845489248239752) (lf 1080947483117223960) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091751) (lf 105564659613760) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 1153018271025725452) (lf 1843421) (lf 1843421)) (node (lf 3227941) (lf 8707746005082144538672) (lf 3227941) (lf 3227941))) (node (node (lf 10335977612) (lf 1117002668415320136) (lf 10335977612) (lf 10335977612)) (node (lf 35738356211743) (lf 9150485882748046737466) (lf 35738356211743) (lf 35738356211743)) (node (lf 108807751488355205487820840) (lf 96766955749396) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473749) (lf 1099008059235991612) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 123155503407128) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 864785697058848798) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 116010825252920) (lf 128107132035209) (lf 128107132035209)) (node (lf 8892402629997261095088) (lf 17181769832) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 147335430619140) (lf 1080971125435793466) (lf 147335430619140) (lf 147335430619140)) (node (lf 132503030833321) (lf 819747496258879528) (lf 132503030833321) (lf 132503030833321)) (node (lf 186924762071060) (lf 882780298319200264) (lf 186924762071060) (lf 186924762071060)) (node (lf 140754267521214) (lf 140748628918310) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 10268876933) (lf 837761899331797032) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 1117024660526923888) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 8707745985290935238668) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8560226096787239862322) (lf 3359023) (lf 3359023))) (node (node (lf 104464276177038) (lf 1008893188150378520) (lf 104464276177038) (lf 104464276177038)) (node (lf 864796144299327646) (lf 1116998268757835840) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8855486620552901755048) (lf 134151425392676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162479) (lf 8707908152260916215888) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11208302727) (lf 1116999920575774750) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 819741998700740638) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 1099005866588143720) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130803) (lf 792723698397610020) (lf 16712130803) (lf 16712130803))) (node (node (lf 25840603750407) (lf 123158724673603) (lf 25840603750407) (lf 25840603750407)) (node (lf 12550856883) (lf 1008916278968647720) (lf 12550856883) (lf 12550856883)) (node (lf 2023575) (lf 1153055654153191432) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 936842186350624810) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 100065222246446) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 136347495530542) (lf 12953526425) (lf 12953526425)) (node (lf 7315693605) (lf 114358739402766) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 7674728341350577111096) (lf 3522875) (lf 3522875))) (node (node (lf 95119098552453) (lf 123156846280728) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624272048) (lf 136354475212876) (lf 106115624272048) (lf 106115624272048)) (node (lf 9224444023324234301610) (lf 134151828045866) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102264245608506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 7379562404179991855128) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 14161362986) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 127555697705016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 136352529481848) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062944631225090188) (lf 9150485867354883948574) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071971074416623758) (lf 6493992579054663139336) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303956185273) (lf 8781587017975575740452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 97316511015053) (lf 1117024659922944112) (lf 97316511015053) (lf 97316511015053)) (node (lf 134152365310100) (lf 864791195556511798) (lf 134152365310100) (lf 134152365310100)) (node (lf 1558312547588325402) (lf 1153011673955860492) (lf 1558312547588325402) (lf 1558312547588325402)) (node (lf 3408153) (lf 855780690384879664) (lf 3408153) (lf 3408153))) (node (node (lf 2080595987) (lf 1080966174814896186) (lf 2080595987) (lf 2080595987)) (node (lf 855786745484361882) (lf 8855364996966898057270) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257831) (lf 1153022669206519822) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 1098986069003108412) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409359877) (lf 136349106503747) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 9150666008041444212760) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 950360688256548912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507192107185) (lf 114362363281476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2885787659) (lf 123158390030390) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 927836092513239080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898670280) (lf 1153012773199069192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 208915397509180) (lf 8560090982201348735014) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 12013707411) (lf 86871082647582) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1116998272247857216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214430691536) (lf 8707691942095406694412) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162407) (lf 8781587024572645507120) (lf 3162407) (lf 3162407))) (node (node (lf 120956615032972) (lf 136349106503756) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576082975) (lf 9150512904345811009594) (lf 34638576082975) (lf 34638576082975)) (node (lf 132506789404873) (lf 17181081620) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408215) (lf 8560172060188781084734) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 878294296917508126) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 1080958479173025822) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 1071972722139840568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443662515) (lf 17181818990) (lf 16443662515) (lf 16443662515))) (node (node (lf 147339658502148) (lf 107215269232704) (lf 147339658502148) (lf 147339658502148)) (node (lf 106114751733905) (lf 7379535391378320605224) (lf 106114751733905) (lf 106114751733905)) (node (lf 581655) (lf 1153025967338799112) (lf 581655) (lf 581655)) (node (lf 17249018081) (lf 8707745999584586399782) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691192343) (lf 123156577779752) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 1080963973643681838) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 1153035863212032012) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 1153051258925187122) (lf 3162419) (lf 3162419))) (node (node (lf 352291) (lf 6715371531134182948888) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 1080987068757049408) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925227) (lf 101166210285606) (lf 1925227) (lf 1925227)) (node (lf 3457393) (lf 8781713156148537688168) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 819747502097350696) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204834) (lf 7084387480700872769566) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12248998395249496195084) (lf 7231754255613330292744) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023667) (lf 1153018272636338212) (lf 2023667) (lf 2023667))) (node (node (lf 9961593105863866925062) (lf 1117002671837872200) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308986035) (lf 123156577222696) (lf 16308986035) (lf 16308986035)) (node (lf 991321) (lf 639588116927201292) (lf 991321) (lf 991321)) (node (lf 3350935) (lf 8560172049193664806954) (lf 3350935) (lf 3350935))) (node (node (lf 10330573011789929414664) (lf 15033565230) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622809) (lf 1117024657037197358) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 6125057700878335901710) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8707800052675719594040) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 123155503235096) (lf 15369347237) (lf 15369347237)) (node (lf 140750441873584) (lf 9150666037728258162766) (lf 140750441873584) (lf 140750441873584)) (node (lf 132507057873069) (lf 11811651632) (lf 132507057873069) (lf 132507057873069)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 107215269789760) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 9150449835259330035736) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 13959422032) (lf 15503794375) (lf 15503794375)) (node (lf 62129856913457) (lf 12751192124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 92919001391241) (lf 13086851118) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060971) (lf 1116979577060163614) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434573) (lf 8560027915313891016712) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445854497302812229816) (lf 1153049058962374692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114910844559503) (lf 94568201715736) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638441930791) (lf 1116992774689718326) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 8707610877302113878028) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 1071953475719888944) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 927847086018904128) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 7379562422871689527354) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076870068535266164902) (lf 140747018305550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359055) (lf 1071971067906097212) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 819744752580083736) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7084306415907579953182) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 1062965522348212272) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303419347177) (lf 17181474884) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476770955) (lf 900822190994817082) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 819747494782418984) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906933904) (lf 7674638242969750470664) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249034431) (lf 7674674288259443916838) (lf 17249034431) (lf 17249034431))) (node (node (lf 1677893651) (lf 900806796556959774) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651826838) (lf 1080973873275338824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589619408) (lf 936825693676208140) (lf 140752589619408) (lf 140752589619408)) (node (lf 3457321) (lf 8781713125362212110384) (lf 3457321) (lf 3457321))) (node (node (lf 10551960982613777399830) (lf 131956428898416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 900825483691229248) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899593) (lf 96768029491236) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 1153052359242137662) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006706695) (lf 878304192522305566) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 864777994169073694) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 127557509644348) (lf 5302231115) (lf 5302231115)) (node (lf 991349) (lf 747687702123823140) (lf 991349) (lf 991349))) (node (node (lf 9731940485) (lf 123158187761728) (lf 9731940485) (lf 9731940485)) (node (lf 1080969475564863656) (lf 7379562412976084877352) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777863) (lf 8560226073697495678984) (lf 1777863) (lf 1777863)) (node (lf 17248821441) (lf 8781695105466144456742) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893319) (lf 100067102031926) (lf 10268893319) (lf 10268893319)) (node (lf 12416639129) (lf 1116994970222805038) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 8781713105571002810380) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 1044936275599523896) (lf 3309875) (lf 3309875))) (node (node (lf 1400995) (lf 1008898685708599320) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 1080973869248512072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16846266603) (lf 127554489745446) (lf 16846266603) (lf 16846266603)) (node (lf 3252619) (lf 1153055660864077932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 123156577148968) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 1008908581716049950) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 6493893499862860808200) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 8560118002699601379364) (lf 2039929) (lf 2039929))) (node (node (lf 113809185431691) (lf 136352529055820) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416606357) (lf 9150512894450206359592) (lf 12416606357) (lf 12416606357)) (node (lf 8120901657) (lf 9395732492) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 1153051258388316202) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560971784) (lf 864791193677463606) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9150449853405433495704) (lf 1008908583326662710) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 16443613413) (lf 8560027918612425900046) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 1153049060304551992) (lf 3473729) (lf 3473729))) (node (node (lf 88859811084653856798556166) (lf 819738700165857304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 950360685572194312) (lf 1614019) (lf 1614019)) (node (lf 130307833233580) (lf 127555160834096) (lf 130307833233580) (lf 130307833233580)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 13087408204) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 8855337958876459368472) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 950357389050527782) (lf 15503777927) (lf 15503777927)) (node (lf 62129722499121) (lf 15838576700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6198790635083801870468) (lf 131954482479150) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637904994319) (lf 1117015863494377502) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858284177) (lf 6272640657369000624136) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056315) (lf 8560054953404329705510) (lf 2056315) (lf 2056315))) (node (node (lf 114910844559497) (lf 900803498022076440) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 123157785968698) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 792710504258076684) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 8707718983484380266544) (lf 3490079) (lf 3490079))) (node (node (lf 10671579275) (lf 109960827076680) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 9150449853951027707962) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642313) (lf 8781695092272004923406) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490127) (lf 1071984262045827132) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 8855193846986918133790) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 1044951123972915250) (lf 128107132035269) (lf 128107132035269)) (node (lf 141303419314353) (lf 134154378182736) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11476885643) (lf 123157785034787) (lf 11476885643) (lf 11476885643)) (node (lf 1369155862660497448) (lf 123156576976936) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1728659) (lf 7674674271766769500168) (lf 1728659) (lf 1728659)) (node (lf 16846282943) (lf 1153022670817132582) (lf 16846282943) (lf 16846282943))) (node (node (lf 10268876947) (lf 1080950781652107294) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 136350985551948) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 7231979437793722482700) (lf 942187) (lf 942187)) (node (lf 3244331) (lf 8707691962986127622194) (lf 3244331) (lf 3244331))) (node (node (lf 105014031999119) (lf 6715326495137909162008) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911309471) (lf 9150485886046581620800) (lf 105015911309471) (lf 105015911309471)) (node (lf 132506789159081) (lf 114360215797796) (lf 132506789159081) (lf 132506789159081)) (node (lf 3514795) (lf 8781695121958818873412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 107212987531294) (lf 4764852231) (lf 4764852231)) (node (lf 10994736881380318601250) (lf 1116979577059917854) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928820162635) (lf 17181597756) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147507) (lf 8781397866791225835556) (lf 8121147507) (lf 8121147507))) (node (node (lf 774698310208405636) (lf 1116999922857476160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 8781695088973470040072) (lf 2023635) (lf 2023635)) (node (lf 1157561459784024256) (lf 7231916403891613597738) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10671546503) (lf 113261241565262) (lf 10671546503) (lf 10671546503)) (node (lf 101717107875993) (lf 1080973869248479278) (lf 101717107875993) (lf 101717107875993)) (node (lf 8929278100447367282850) (lf 666610814203101198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 140749836877880) (lf 3506487) (lf 3506487))) (node (node (lf 1315106069458231330) (lf 864785696656195608) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115691389105) (lf 1117015866312949832) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943819) (lf 96768432144426) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 9740061028098481635332) (lf 1116999921246863400) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125901) (lf 7600923336363444011038) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 9127297032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872496543863466033208) (lf 140748494700580) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 113810124955787) (lf 1117005970372755534) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443138197) (lf 105564659515438) (lf 16443138197) (lf 16443138197)) (node (lf 16711885001) (lf 17181016076) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 8560090987698906873904) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 123157517303862) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 8855301946572114755638) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547813) (lf 6789149494732342476814) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 9003083065844430651448) (lf 3178821) (lf 3178821))) (node (node (lf 127005875298439) (lf 9150404799263056248856) (lf 127005875298439) (lf 127005875298439)) (node (lf 5167980613) (lf 950350790235832332) (lf 5167980613) (lf 5167980613)) (node (lf 13503521126143666995246) (lf 17181311024) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 107212585435160))))) (node (node (node (node (node (lf 155653) (lf 107214598701110) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 1008908581313396760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026930679425286276) (lf 950357387439915022) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 12348522552) (lf 16040911055) (lf 16040911055))) (node (node (lf 92919001325703) (lf 15033794723) (lf 92919001325703) (lf 92919001325703)) (node (lf 792728653582860428) (lf 7600959365160463040542) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074416656582) (lf 134149546344456) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303956283625) (lf 8781532974780047196196) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 927828394321764486) (lf 136354475212835) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101167016476820) (lf 131952938975278) (lf 101167016476820) (lf 101167016476820)) (node (lf 1007691) (lf 8560027917512914272268) (lf 1007691) (lf 1007691)) (node (lf 3277077) (lf 8781478938181588418608) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667656) (lf 102264245682234) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015911211163) (lf 123157516746806) (lf 105015911211163) (lf 105015911211163)) (node (lf 7449927719) (lf 801718803024461838) (lf 7449927719) (lf 7449927719)) (node (lf 3408201) (lf 936856480001851452) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 15033983120) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 1008919576429838360) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1062965521677123622) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577312604388730732592) (lf 129755123646526) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7379454317793767399556) (lf 900827140072210486) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743823) (lf 864785697729937448) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085524113) (lf 8560036922513145774088) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315707) (lf 8560081975002093977638) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1116976280136253464) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 927847087897952320) (lf 105015777091735) (lf 105015777091735)) (node (lf 778319) (lf 7010591487311040937996) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 1153029268558086192) (lf 3260709) (lf 3260709))) (node (node (lf 120956615032972) (lf 113259361976396) (lf 120956615032972) (lf 120956615032972)) (node (lf 35738356146207) (lf 123157785182266) (lf 35738356146207) (lf 35738356146207)) (node (lf 108807456308923179341512744) (lf 114359142055956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490133) (lf 140753326932028) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 123158389784600) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222793) (lf 900814494077878302) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769540) (lf 950367285863284792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852679219) (lf 130857722298476) (lf 7852679219) (lf 7852679219))) (node (node (lf 1207006482449645572) (lf 1116999922454822970) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 106114751766673) (lf 1008906383363850280) (lf 106114751766673) (lf 106114751766673)) (node (lf 974937) (lf 936823494652952584) (lf 974937) (lf 974937)) (node (lf 140753999085758) (lf 8707718977986822127654) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1220741) (lf 900812294115098664) (lf 1220741) (lf 1220741)) (node (lf 35737953443865) (lf 837769590141796398) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 8707800049377184710706) (lf 3457327) (lf 3457327))) (node (node (lf 855771350710796430) (lf 8855148807692109463576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1008919579114192960) (lf 1581121) (lf 1581121)) (node (lf 9150634525732254580904) (lf 17181212708) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3285391) (lf 8781695128555888640080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 94569275613224) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 1008906382692761630) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 1071986467847127148) (lf 59928820162573) (lf 59928820162573)) (node (lf 2040055) (lf 7231916400593078714404) (lf 2040055) (lf 2040055))) (node (node (lf 43432789794823) (lf 123158725681224) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282388627) (lf 8855337967672552390696) (lf 12282388627) (lf 12282388627)) (node (lf 1108004269683425430) (lf 78074720927756) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3260675) (lf 1062942977796046890) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 102264245534766) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 123159127375918) (lf 16711688377) (lf 16711688377)) (node (lf 7852564549) (lf 129751902421006) (lf 7852564549) (lf 7852564549)) (node (lf 3178813) (lf 8707746009480191049784) (lf 3178813) (lf 3178813))) (node (node (lf 11342749829) (lf 1080958478770372632) (lf 11342749829) (lf 11342749829)) (node (lf 1153027620231119024) (lf 1117024657037197388) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941613) (lf 17181261866) (lf 1941613) (lf 1941613)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 107214867136570) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 864774696439644184) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 14161477688) (lf 5302198343) (lf 5302198343)) (node (lf 62129856946257) (lf 129754720993336) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 110510650499205) (lf 107214597963822) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693858444) (lf 927828389892030494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1071970524325265550) (lf 6789140484234552836104) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303956054201) (lf 8707908128071660404772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 114908697059469) (lf 1117024662070427760) (lf 114908697059469) (lf 114908697059469)) (node (lf 134152767963284) (lf 100067101474870) (lf 134152767963284) (lf 134152767963284)) (node (lf 1810643) (lf 6494001588452941152268) (lf 1810643) (lf 1810643)) (node (lf 3424537) (lf 936845484885508144) (lf 3424537) (lf 3424537))) (node (node (lf 2080595979) (lf 1116994971833925690) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998078634) (lf 1080987068085960758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911015) (lf 882783596854083598) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 140750642249788) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 136352529252472) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 774711505487986718) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 116010288382000) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 141303419363561) (lf 127556503011396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2885804043) (lf 1080963977066709046) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 123156846411816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1008921229322158224) (lf 8560054936911655288840) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208915397443644) (lf 828753594928267302) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 12013723795) (lf 819742003264143390) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 109962706124872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709823844560) (lf 1153022669072302092) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211559) (lf 9002947953457562779696) (lf 3211559) (lf 3211559))) (node (node (lf 14765162636) (lf 123159127916622) (lf 14765162636) (lf 14765162636)) (node (lf 34638307647519) (lf 1080987068354396218) (lf 34638307647519) (lf 34638307647519)) (node (lf 136904835915977) (lf 7674638249566820237332) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424599) (lf 1153029269497610302) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 107212987285534) (lf 13221666949) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 1116987276192055326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 1098994319904112696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846315699) (lf 17181868148) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940491) (lf 927848738507571264) (lf 9731940491) (lf 9731940491)) (node (lf 132504104607913) (lf 1008908582387138600) (lf 132504104607913) (lf 132504104607913)) (node (lf 974871) (lf 8560172030501967134728) (lf 974871) (lf 974871)) (node (lf 17249018049) (lf 8560226090190170095654) (lf 17249018049) (lf 17249018049))) (node (node (lf 3691241495) (lf 1080956279210246184) (lf 3691241495) (lf 3691241495)) (node (lf 11511308769138242404392) (lf 864793387331960878) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1892547) (lf 8707908114877520871436) (lf 1892547) (lf 1892547)) (node (lf 3195187) (lf 855785088431390776) (lf 3195187) (lf 3195187))) (node (node (lf 417827) (lf 7084306412609045069848) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 1117015865776078912) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742763) (lf 11140562982) (lf 7315742763) (lf 7315742763)) (node (lf 3482023) (lf 9003074085033454960744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 878307491728326696) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 7379535385880762466334) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124497688531386380) (lf 8707493781512778776584) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880247) (lf 8560090981101837107236) (lf 16577880247) (lf 16577880247))) (node (node (lf 9961593105864873598986) (lf 15033720908) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 102816619585683) (lf 1080956277062467624) (lf 102816619585683) (lf 102816619585683)) (node (lf 729113) (lf 1152999579327774732) (lf 729113) (lf 729113)) (node (lf 3514795) (lf 8560226092389193351210) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028832560988180) (lf 131951059927086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136902151184553) (lf 7084387493895012302902) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443580645) (lf 6493992582353198022670) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 8707908139066776682552) (lf 3375425) (lf 3375425))) (node (node (lf 8412490009117514285188) (lf 6863008534118911098904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 1117024664016584816) (lf 1597507) (lf 1597507)) (node (lf 132507057823917) (lf 104465416306736) (lf 132507057823917) (lf 132507057823917)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 109962102702152) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 900803493458673688) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 15839420524) (lf 13490512007) (lf 13490512007)) (node (lf 62129856716849) (lf 13153894460) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 110511187435657) (lf 15032762403) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994343) (lf 1008919576832491550) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 8707601867903835865096) (lf 62127843434569) (lf 62127843434569)) (node (lf 9187586568371679461560) (lf 8781713118765142343716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 97316510998665) (lf 819738704729260056) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680295) (lf 864793394579767354) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 1153012773467504652) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 140749300006960) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 123158188392512) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 864793388137316410) (lf 4362575931) (lf 4362575931)) (node (lf 1908841) (lf 1153025967741452302) (lf 1908841) (lf 1908841)) (node (lf 3408207) (lf 1098992666072973372) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630618117) (lf 878304192119652376) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 1098994319367241776) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057856721) (lf 127557308317776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624254603) (lf 900827140340645946) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 837761893560336424) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898621072) (lf 8560081958509419560968) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17249001711) (lf 8560118003799113007142) (lf 17249001711) (lf 17249001711))) (node (node (lf 1677893637) (lf 86871082893342) (lf 1677893637) (lf 1677893637)) (node (lf 9076653868811560468630) (lf 1117002670294368328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1044912086343712780) (lf 843877) (lf 843877)) (node (lf 3522857) (lf 9003074054247129382960) (lf 3522857) (lf 3522857))) (node (node (lf 10551960982613777399822) (lf 136354475409528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 7600959383852160712768) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904835899561) (lf 101166076067876) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391835) (lf 8707800059272789360708) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 864780749256523806) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034107016) (lf 900806791724908574) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893197963) (lf 129756532932668) (lf 13893197963) (lf 13893197963)) (node (lf 16712114419) (lf 7674593222366639472676) (lf 16712114419) (lf 16712114419))) (node (node (lf 95117487743109) (lf 123158390112320) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080969475564863632) (lf 864783492532666408) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023641) (lf 8707800026287440527368) (lf 2023641) (lf 2023641)) (node (lf 141303956250849) (lf 1153049059096592422) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 12282175639) (lf 105564660170816) (lf 12282175639) (lf 12282175639)) (node (lf 16711622839) (lf 105558217064494) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 1153051256375050252) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1062950674377441336) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 9150341748868272947224) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 1008919579651063880) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906726091) (lf 129753513033766) (lf 15906726091) (lf 15906726091)) (node (lf 3375481) (lf 1153055660998295662) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666164743) (lf 123158389915688) (lf 22541666164743) (lf 22541666164743)) (node (lf 130304007577771) (lf 9150422816960100646942) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806735) (lf 1152999579059339272) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528306077753) (lf 1153022670682914852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87420906365063) (lf 123159127375907) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187379) (lf 1080987067146436648) (lf 16443187379) (lf 16443187379)) (node (lf 15101272265) (lf 104463000387596) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 7010564485504485965872) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 900819990696493110) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 8707601871202370748430) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 8781713129760258621496) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 7600878297068635340824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 116007604027400) (lf 1630403) (lf 1630403)) (node (lf 131957302001836) (lf 129754184122416) (lf 131957302001836) (lf 131957302001836)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 113262785069134) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 9150485864056349065240) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 950360687585460262) (lf 1646665) (lf 1646665)) (node (lf 62129454063665) (lf 15972810812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7379382255801213173892) (lf 136352529055790) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060943) (lf 9150666011339979096094) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353743) (lf 6494001586253917896712) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007675) (lf 6789194543922755797030) (lf 1007675) (lf 1007675))) (node (node (lf 792713258540826760) (lf 83572548010008) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104703966975552176150) (lf 1080966176693944378) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 8560081960708442816524) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 1153025970023153712) (lf 3522847) (lf 3522847))) (node (node (lf 12550660251) (lf 927851484065415240) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244527) (lf 900822185156345914) (lf 35738356244527) (lf 35738356244527)) (node (lf 66528037642281) (lf 1153049057485979662) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375445) (lf 1099005860212703292) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 107212584878104) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 9150341752166807830558) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 1062965522482430002) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789224625) (lf 17181573200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624500363) (lf 123157785894970) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667154984) (lf 6863008542915004121128) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 7852302357) (lf 8560117987306438590472) (lf 7852302357) (lf 7852302357)) (node (lf 16577847487) (lf 855775192826740774) (lf 16577847487) (lf 16577847487))) (node (node (lf 1220755) (lf 1116979578671136798) (lf 1220755) (lf 1220755)) (node (lf 66524816023607) (lf 123159128145998) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 7674701295563557027852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260715) (lf 1153022671622438962) (lf 3260715) (lf 3260715))) (node (node (lf 87421510402190) (lf 6862900447727854010392) (lf 87421510402190) (lf 87421510402190)) (node (lf 12819325111) (lf 927847081589702720) (lf 12819325111) (lf 12819325111)) (node (lf 136904835670185) (lf 127554355527716) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309923) (lf 9003056050843736145988) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 927848736225869854) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 6863008537417445982238) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551710789) (lf 140751649882174) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147495) (lf 1153012775078117412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 109964249628744) (lf 1171471) (lf 1171471)) (node (lf 11289668611578869858322) (lf 9150449844055423057960) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728663) (lf 1153049057083326472) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 8707664936990316838954) (lf 3162371) (lf 3162371))) (node (node (lf 12282224791) (lf 15033794704) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297257) (lf 1117002666804314158) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 8560145035292481929272) (lf 3211577) (lf 3211577))) (node (node (lf 10773348921001831055364) (lf 900814493675225112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744825) (lf 9150666034429723279432) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943787) (lf 114360618450986) (lf 16040943787) (lf 16040943787)) (lf 3473785))) (node (node (node (lf 9740205152082650513412) (lf 105564660326464) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 1008911880250982430) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 114358336749576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872496543862660726840) (lf 1153025969217847332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 113810124955783) (lf 131956428636195) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416491669) (lf 109962706092078) (lf 12416491669) (lf 12416491669)) (node (lf 14564270233) (lf 6125057699778824273932) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 828759092486406192) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007061) (lf 1080963975791640630) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 9150449851752004452406) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369543845) (lf 8707610878401625505806) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 1153055657374416952) (lf 3227973) (lf 3227973))) (node (node (lf 819747502366670982) (lf 7084387477402337886232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5167947781) (lf 950356287794053132) (lf 5167947781) (lf 5167947781)) (node (lf 16175194347) (lf 104465550524466) (lf 16175194347) (lf 16175194347)) (lf 107212988088350))))) (node (node (node (node (node (lf 90119) (lf 102264245534755) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8855274908481676066840) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 1062965520066510862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317913796814) (lf 104465953177656) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 110511187370119) (lf 15033983148) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907620) (lf 1008916278297559070) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936862535504150670) (lf 17180983304) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303956283609) (lf 8560226089090658467876) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 927828394254614662) (lf 136354475212867) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152768077988) (lf 136350985551918) (lf 134152768077988) (lf 134152768077988)) (node (lf 614427) (lf 8707601870102859120652) (lf 614427) (lf 614427)) (node (lf 3326229) (lf 9002839867066505691184) (lf 3326229) (lf 3326229))) (node (node (lf 972878684850651272) (lf 927843787484020794) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 138001528610987) (lf 1080963973643862070) (lf 138001528610987) (lf 138001528610987)) (node (lf 6912794663) (lf 8560090969007209201678) (lf 6912794663) (lf 6912794663)) (node (lf 3424585) (lf 1044942872669356092) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7158066364012550996100) (lf 131954482741360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1080987066072694808) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1098994318696153126) (lf 57729796874249) (lf 57729796874249)) (node (lf 141303419363565) (lf 134153170223166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1138699) (lf 927848737836482614) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 900814494748966952) (lf 61026049810447) (lf 61026049810447)) (node (lf 132505178546321) (lf 8707610875103090622472) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852630077) (lf 8707655927592038826022) (lf 7852630077) (lf 7852630077))) (node (node (lf 3422724115) (lf 756691608480841758) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 123158188621888) (lf 135802505339063) (lf 135802505339063)) (node (lf 778271) (lf 7231952416195958210572) (lf 778271) (lf 778271)) (node (lf 3309861) (lf 8560226095687728234544) (lf 3309861) (lf 3309861))) (node (node (lf 14765211796) (lf 15033565260) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148527) (lf 1116994970222952506) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807751456828358694338600) (lf 129752305074196) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539285) (lf 140753461166140) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 1080971123154092056) (lf 11074117765) (lf 11074117765)) (node (lf 128105521225897) (lf 94568603811870) (lf 128105521225897) (lf 128105521225897)) (node (lf 7969930299079227113608) (lf 1044951124375568440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691))) (node (node (lf 147339658502154) (lf 900825489529700416) (lf 147339658502154) (lf 147339658502154)) (node (lf 132504104607917) (lf 9150404808059149271080) (lf 132504104607917) (lf 132504104607917)) (node (lf 729111) (lf 1044909887320457224) (lf 729111) (lf 729111)) (node (lf 137455464202430) (lf 9002866883166711824422) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1237015) (lf 92368641032232) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 864791188308672558) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 1153029266142167052) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 8707908135768241799218) (lf 3178801) (lf 3178801))) (node (node (lf 303139) (lf 9150296712871999160344) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 8855365002464456196160) (lf 35738356260921) (lf 35738356260921)) (node (lf 9150666052579047833768) (lf 93469628776486) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408241) (lf 8781713142954398154832) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10134610055) (lf 107213927809064) (lf 10134610055) (lf 10134610055)) (node (lf 129204227498123) (lf 8855256897381701435422) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551661581) (lf 1099008065611399276) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130791) (lf 8560081973902582349860) (lf 16712130791) (lf 16712130791))) (node (node (lf 43433863667727) (lf 1080973874818842696) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308953267) (lf 9150485872852442087464) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 6051171644292049518604) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 140748897353770) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 109960827043886) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 131956428636206) (lf 12416524441) (lf 12416524441)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517)) (node (lf 3244349) (lf 1153029269094957112) (lf 3244349) (lf 3244349))) (node (node (lf 15369314469) (lf 1116987275789402136) (lf 15369314469) (lf 15369314469)) (node (lf 140750441922744) (lf 1080987069696573518) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315742797) (lf 97868346441776) (lf 7315742797) (lf 7315742797)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 105564056191040) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 1008911879848329240) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 1728572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856946225) (lf 134152767569976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 92919001325701) (lf 107215269134382) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189349415) (lf 123155906134046) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 738665109706276872) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360920) (lf 8781695104366632828964) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 97316511015049) (lf 711652313672171544) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 123157517533238) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 6789149493632830849036) (lf 1810635) (lf 1810635)) (node (lf 3490073) (lf 1044931877553012784) (lf 3490073) (lf 3490073))) (node (node (lf 3959676955) (lf 900825488254632000) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078618) (lf 1117015865104990262) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781927) (lf 1044913185855340558) (lf 16577781927) (lf 16577781927)) (node (lf 3440973) (lf 1044949469739221052) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 878288798956634136) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 756691601904173086) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 950367285326413872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192074449) (lf 129755526299716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9597722763) (lf 1080971125167358006) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 1080958479844114472) (lf 1450033) (lf 1450033)) (node (lf 1080978823360086160) (lf 6789194527430081380360) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1711434936395595836) (lf 7010591501604692099110) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 7748434236364146507923) (lf 837756401773658142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 927851485944463432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589652184) (lf 855760899175579660) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227943) (lf 8707908134668730171440) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 1080977169931173966) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 1117015865373425722) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904835915945) (lf 8707800032884510294036) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473751) (lf 8560226103384309628990) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221798021) (lf 819744752982736926) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 819741997224280094) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 116011630624828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224480056519836713138) (lf 6494001601647080685604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743115) (lf 123158187737123) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030800529) (lf 8855274917277769089064) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104422856315682838) (lf 8707745983091911983112) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 17248952545) (lf 8707800042780114944038) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893331) (lf 1116985076229275688) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 102259682132014) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 8781695091172493295628) (lf 1892515) (lf 1892515)) (node (lf 3227955) (lf 882806686598266936) (lf 3227955) (lf 3227955))) (node (node (lf 1351843) (lf 7379454317788934766616) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 9150666030031676768320) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449960491) (lf 104464745218086) (lf 7449960491) (lf 7449960491)) (node (lf 3506545) (lf 1153051262549065832) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 837756397210255390) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124496039062568972) (lf 1152998479547695112) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023655) (lf 828752495416639524) (lf 2023655) (lf 2023655))) (node (node (lf 9961593105864873598982) (lf 15033983052) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929061901273685835922) (lf 1116985074618302504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901705) (lf 90169349013516) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 8707800044979138199594) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252196339615170568) (lf 136349106503726) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184537) (lf 7379535399074901999670) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638241477) (lf 7010501416418004992014) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 8781695115361749106744) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 950350789967396872) (lf 565315) (lf 565315)) (node (lf 131957302051044) (lf 107763951239216) (lf 131957302051044) (lf 131957302051044)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 109964250185800) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 7600959361861928157208) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 2097363) (lf 15503843527) (lf 15503843527)) (node (lf 62129722695761) (lf 13959299132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110512261177481) (lf 15032934446) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189316623) (lf 9150512888952648220702) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 8781388844198808289288) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445854497302006923448) (lf 1153051257985663012) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 114908697043081) (lf 837753103238774808) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 900822191598796858) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 8560054939110678544396) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 7231979457584931782704) (lf 3440927) (lf 3440927))) (node (node (lf 1532059) (lf 1080969473349779520) (lf 1532059) (lf 1532059)) (node (lf 173727132655674) (lf 1008911882130030650) (lf 173727132655674) (lf 173727132655674)) (node (lf 66528037642341) (lf 8707745986390446866446) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 140751447654460) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483200005) (lf 878307490654584856) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 7600815249972386922526) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 140751649767472) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057856689) (lf 129756331606096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476787339) (lf 107214866579514) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 864783491727212584) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 8560090965708674318344) (lf 1728707) (lf 1728707)) (node (lf 17249001663) (lf 8707691956389057855526) (lf 17249001663) (lf 17249001663))) (node (node (lf 1243006692703223812) (lf 927828394321231902) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515577) (lf 15033794636) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1071933684510588940) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 1153051258790969392) (lf 3162411) (lf 3162411))) (node (node (lf 10551960982613777367054) (lf 1117024658647875696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 1008916280579260480) (lf 12953575607) (lf 12953575607)) (node (lf 136905372803273) (lf 11006345252) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490139) (lf 9002947964452679057476) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 878307491057238046) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 86866519244830) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 130856044576828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114405) (lf 8560036937906308562980) (lf 16712114405) (lf 16712114405))) (node (node (lf 11611021453) (lf 1080971125838446656) (lf 11611021453) (lf 11611021453)) (node (lf 1080969475564830864) (lf 7600923341861002149928) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777815) (lf 1153035862943596552) (lf 1777815) (lf 1777815)) (node (lf 141303956119745) (lf 8781713119864653971494) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10671546515) (lf 109962706681928) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719513) (lf 123158187737134) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990851) (lf 1153052355886694412) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1071957873766400056) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 819749700382408728) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 9150512912042392404040) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906726059) (lf 130853024677926) (lf 15906726059) (lf 15906726059)) (lf 3408249))) (node (node (node (lf 22541666164741) (lf 1080956280485314600) (lf 22541666164741) (lf 22541666164741)) (node (lf 95119232770189) (lf 7379562407478526738462) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 96766150443016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13872496543863466164312) (lf 936838887815741476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 113809185431687) (lf 123159127375939) (lf 113809185431687) (lf 113809185431687)) (node (lf 12013838485) (lf 1117015864165466152) (lf 12013838485) (lf 12013838485)) (node (lf 16711950553) (lf 114358605185036) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 7231925414389403238448) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 100065222426678) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638710399027) (lf 864791189114060854) (lf 34638710399027) (lf 34638710399027)) (node (lf 15906676901) (lf 8781388847497343172622) (lf 15906676901) (lf 15906676901)) (node (lf 3522881) (lf 9003074058645175894072) (lf 3522881) (lf 3522881))) (node (node (lf 100616656707719) (lf 1008906382290108440) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 1062965519663857672) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999)) (lf 89620399390744)))) (node (node (node (node (lf 1204363) (lf 15033565219) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 123155503480856) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 116009617293350) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577312605488510992464) (lf 16375513148) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7379454313395251101828) (lf 878304194132918326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743847) (lf 94569274654760) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573265) (lf 6567788562548890320904) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056435) (lf 792724797909237798) (lf 2056435) (lf 2056435))) (node (node (lf 936828446616682632) (lf 927825095786348568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 1116994973712973882) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056347) (lf 8707655913298387664908) (lf 2056347) (lf 2056347)) (node (lf 3178789) (lf 7674728336952530599984) (lf 3178789) (lf 3178789))) (node (node (lf 12550627475) (lf 123158725263432) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 1008916280176607290) (lf 35738356244511) (lf 35738356244511)) (node (lf 62129453998121) (lf 8781713106670514438158) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391829) (lf 140753058463804) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 927848735823216664) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 819749700785061918) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 1071972721737187378) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419117745) (lf 129757942218856) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7453250302387237781643) (lf 123157785108538) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751766697) (lf 7084369471799921393704) (lf 106114751766697) (lf 106114751766697)) (node (lf 186924762071108) (lf 8707691939896383438856) (lf 186924762071108) (lf 186924762071108)) (node (lf 140754267586798) (lf 936839987327369254) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 10268876933) (lf 94569275457576) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 131956429127792) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1153025967607234572) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 1062947375842558002) (lf 3309867) (lf 3309867))) (node (node (lf 104464276209814) (lf 7379409281792660979736) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819325087) (lf 123158187835456) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052579048063176) (lf 129753378816036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342691) (lf 1153051260133146692) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597689991) (lf 123158389833758) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 7084369466302363254814) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 1098994320709419076) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 8560054952304818077732) (lf 8121147447) (lf 8121147447))) (node (node (lf 25840603750411) (lf 123158724673571) (lf 25840603750411) (lf 25840603750411)) (node (lf 11289920815357227327522) (lf 900812289551695912) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023623) (lf 8781713103371979554824) (lf 2023623) (lf 2023623)) (node (lf 3195139) (lf 8707691958588081111082) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 131952939237488) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 113254932774958) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 96766553096206) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 8707718987882426777656) (lf 3277113) (lf 3277113))) (node (node (lf 1315106069256880132) (lf 94568201158680) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197744817) (lf 123159127375948) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155)) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 107215270019136) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577765) (lf 8855301933377975222302) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 127552476479496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13872496542763149099064) (lf 7674728330355460833316) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 711647915559436422) (lf 131956429054064) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443187365) (lf 11543347246) (lf 16443187365) (lf 16443187365)) (node (lf 16711884953) (lf 6493992581253686394892) (lf 16711884953) (lf 16711884953)) (node (lf 3162383) (lf 7010591507102250238000) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 1116992772810670134) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550665754) (lf 7600959378354602573878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074085041038983332) (lf 8560054940210190172174) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 936853181466918972) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981128999074) (lf 7379535382582227583000) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681079912863791333380) (lf 950360685840629772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194343) (lf 114361155321906) (lf 16175194343) (lf 16175194343)) (lf 13087408174))))) (node (node (node (node (node (lf 155659) (lf 102265521307706) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 9150422813661565763608) (lf 26940786663461) (lf 26940786663461)) (node (lf 125357547602052) (lf 140751649488910) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 114361557975096) (lf 1974385) (lf 1974385))) (node (node (lf 84122371432581) (lf 131954482970736) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062946280693907596) (lf 8855337962174994251806) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071971074416656526) (lf 6125057697579801018376) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303956185305) (lf 8707800041680603316260) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 79724190736521) (lf 136354475827320) (lf 79724190736521) (lf 79724190736521)) (node (lf 134152768077972) (lf 837769597792239670) (lf 134152768077972) (lf 134152768077972)) (node (lf 1007643) (lf 8781388846397831544844) (lf 1007643) (lf 1007643)) (node (lf 3375385) (lf 1153022671488221232) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 123157785739322) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1008919578443104310) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 828740400788733966) (lf 16040927463) (lf 16040927463)) (node (lf 3457353) (lf 1062957271447273532) (lf 3457353) (lf 3457353)))) (node (node (node (lf 872488965) (lf 136350381768824) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 1117015863091724312) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 950357389721616432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192107217) (lf 17181425726) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1006739467) (lf 123157517459510) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 94569274900520) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353681) (lf 8781397851398063046664) (lf 132506252353681) (lf 132506252353681)) (node (lf 208915397509228) (lf 1153018272770555942) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10134659219) (lf 94568604368926) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1080969475228827712) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345441489) (lf 7674674273965792755724) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326245) (lf 8707800048277673082928) (lf 3326245) (lf 3326245))) (node (node (lf 14765211788) (lf 131951059927116) (lf 14765211788) (lf 14765211788)) (node (lf 34638576148511) (lf 1008919578711539770) (lf 34638576148511) (lf 34638576148511)) (node (lf 136905372803303) (lf 134150351650836) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359063) (lf 140753863868476) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 756694358199435294) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289417) (lf 123156846329886) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 1062965522885083192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846332147) (lf 17181802604) (lf 16846332147) (lf 16846332147))) (node (node (lf 1207006482449645572) (lf 900827140743299136) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 132503030833297) (lf 7084387486198430908456) (lf 132503030833297) (lf 132503030833297)) (node (lf 974919) (lf 140746615652360) (lf 974919) (lf 974919)) (node (lf 17249018097) (lf 1153025969352065062) (lf 17249018097) (lf 17249018097))) (node (node (lf 2080579607) (lf 927833891879370792) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023577) (lf 123157516566574) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 9002947933666353479692) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 8781695112063214223410) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 774711505085333528) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 9150512907644345892928) (lf 35738356260913) (lf 35738356260913)) (node (lf 9150666052578913616040) (lf 96768163708966) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3441009) (lf 9003074071839315427408) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208351879) (lf 92369915854888) (lf 11208351879) (lf 11208351879)) (node (lf 837764100167843978) (lf 9150404802561591132190) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124497688531386436) (lf 6051162634893771505672) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712130743) (lf 8781442902787499622436) (lf 16712130743) (lf 16712130743))) (node (node (lf 9961448981879698046982) (lf 1117002669690388552) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12550824083) (lf 927833887450169384) (lf 12550824083) (lf 12550824083)) (node (lf 729161) (lf 6493893502061884063756) (lf 729161) (lf 729161)) (node (lf 3293443) (lf 8707718980185845383210) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 9664299054) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 136354475212846) (lf 16711622825) (lf 16711622825)) (node (lf 6778560549) (lf 17181032462) (lf 6778560549) (lf 6778560549)) (node (lf 3277117) (lf 8560226100085774745656) (lf 3277117) (lf 3277117))) (node (node (lf 11611185285) (lf 83567984361496) (lf 11611185285) (lf 11611185285)) (node (lf 140750441922736) (lf 1117015866715603022) (lf 140750441922736) (lf 140750441922736)) (node (lf 7584194637) (lf 101166881374256) (lf 7584194637) (lf 7584194637)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 105562780491840) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 8855301930079440338968) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 14161674320) (lf 13893181639) (lf 13893181639)) (node (lf 62129856913489) (lf 17181376568) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 110511187370117) (lf 109964249595950) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349391) (lf 1080950779504328734) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 7231862342004387381256) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445854497302812360888) (lf 9003056033251550101540) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114908697059465) (lf 756688309945958424) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 1080963977670688822) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 747674507984289804) (lf 2056413) (lf 2056413)) (node (lf 3522841) (lf 1062946276330930224) (lf 3522841) (lf 3522841))) (node (node (lf 1302683) (lf 105562780565568) (lf 1302683) (lf 1302683)) (node (lf 1126004372998013082) (lf 9150666024534118629430) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15503777959) (lf 1098956382189092878) (lf 15503777959) (lf 15503777959)) (node (lf 3457357) (lf 1062963868517138492) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 878294296514854936) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582280) (lf 6715371534432717832222) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 950373882396278832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507191877809) (lf 134153572876356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403029131) (lf 878307492936286266) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622121) (lf 1116987276863143976) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670224) (lf 7231916385199915925512) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17249034479) (lf 7231952430489609371686) (lf 17249034479) (lf 17249034479))) (node (node (lf 1220629) (lf 864777999537930270) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 123158725492808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589652176) (lf 882782497342455820) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309863) (lf 8781695110963702595632) (lf 3309863) (lf 3309863))) (node (node (lf 10551960965571011592206) (lf 1117005966950203470) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 9150666026733141884986) (lf 106115691405471) (lf 106115691405471)) (node (lf 136905372803301) (lf 91270471270436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490135) (lf 1153049060707205182) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 878301993499017246) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 837756396002197534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 116012436029500) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 6789149506826970382372) (lf 2007157) (lf 2007157))) (node (node (lf 11610988683) (lf 123158188548160) (lf 11610988683) (lf 11610988683)) (node (lf 132504104607889) (lf 9150422822457658785832) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777875) (lf 1153029265873731592) (lf 1777875) (lf 1777875)) (node (lf 17248952513) (lf 8707908129171172032550) (lf 17248952513) (lf 17248952513))) (node (node (lf 10671562903) (lf 11543904302) (lf 10671562903) (lf 10671562903)) (node (lf 12416639145) (lf 123157785034798) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 1153049057351761932) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 936849882932019256) (lf 3277107) (lf 3277107))) (node (node (lf 1368227) (lf 756688305382555672) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 123158724706376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040960235) (lf 114360350015526) (lf 16040960235) (lf 16040960235)) (node (lf 3539313) (lf 1153055660595642472) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7305658333200028598407) (lf 123156576927779) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 7600896314765679738910) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531337228) (lf 6051171642093026263048) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023607) (lf 7010591500505180471332) (lf 2023607) (lf 2023607))) (node (node (lf 87420906365067) (lf 131954482479180) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416606373) (lf 1008919577503580200) (lf 12416606373) (lf 12416606373)) (node (lf 5973286937) (lf 96766418878476) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 8781695107665167712298) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988168) (lf 837769595913191478) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136901614182553) (lf 837769591349788726) (lf 136901614182553) (lf 136901614182553)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445)) (node (lf 3440961) (lf 9003056044246666379320) (lf 3440961) (lf 3440961))) (node (node (lf 30239724216359) (lf 7379517368183718068248) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 950357387037261832) (lf 581699) (lf 581699)) (node (lf 131957302050988) (lf 114361021104176) (lf 131957302050988) (lf 131957302050988)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 10939924556) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1008916277894905880) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 950356289538883622) (lf 13893165191) (lf 13893165191)) (node (lf 62129722695729) (lf 15570108476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 110512261243017) (lf 15033983022) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060967) (lf 1080987066475347998) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085573321) (lf 1153011673687425032) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854496202495295672) (lf 1153052357497307172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 114910844559501) (lf 864774701003046936) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 102266124730426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 6789194529629104635916) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 8560145030894435418160) (lf 3473695) (lf 3473695))) (node (node (lf 10671579283) (lf 1116998270368809024) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 8855301948771138011194) (lf 1564735) (lf 1564735)) (node (lf 66527500738633) (lf 8707908115977032499214) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457359) (lf 1062977062656868412) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 900809545872900120) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289447) (lf 1008898686111252510) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013061) (lf 950360688390766642) (lf 119311039013061) (lf 119311039013061)) (node (lf 141303419347153) (lf 130855843250256) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624270987) (lf 927848738104918074) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381430824) (lf 92364077383720) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1990867) (lf 828737102253850632) (lf 1990867) (lf 1990867)) (node (lf 17248936127) (lf 8781478932684030279718) (lf 17248936127) (lf 17248936127))) (node (node (lf 10268876947) (lf 123155906691102) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 131952938975308) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 140746884087820) (lf 876647) (lf 876647)) (node (lf 3195179) (lf 1153055656837546032) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572064459407374) (lf 774706007527112728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8855337980866691924032) (lf 12953575583) (lf 12953575583)) (node (lf 136905372803241) (lf 107763145932836) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 10994520702000933650442) (lf 123155905888286) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 134154579509308) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355885498596) (lf 8707610890496253411364) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11610988677) (lf 1116998271643877440) (lf 11610988677) (lf 11610988677)) (node (lf 8855301943827363070096) (lf 1008911880922071080) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1728711) (lf 8707908112678497615880) (lf 1728711) (lf 1728711)) (node (lf 141303419248833) (lf 1153051258119880742) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12282159251) (lf 11543904332) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 123158724673582) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 1153055654421626892) (lf 1990819) (lf 1990819)) (node (lf 3473719) (lf 1098979471933276216) (lf 3473719) (lf 3473719))) (node (node (lf 1315073083908046852) (lf 837764098891923480) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1441187618913452080) (lf 1080987069293920328) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16846282987) (lf 17181229094) (lf 16846282987) (lf 16846282987)) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 1080971124227833896) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 864777994974527518) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 101164197019656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13872496543863466164280) (lf 1044925280483246116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 113810124972175) (lf 123159128334414) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443138213) (lf 9150666016837537234984) (lf 16443138213) (lf 16443138213)) (node (lf 15101272217) (lf 130851279847436) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 7674647272159237783600) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 927841588460765238) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638710399019) (lf 1008911881861595190) (lf 34638710399019) (lf 34638710399019)) (node (lf 16443547845) (lf 1153011674090078222) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 1153051259327840312) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 8855256894083166552088) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1098994316682887176) (lf 1613893) (lf 1613893)) (node (lf 62129856700463) (lf 134152230699056) (lf 62129856700463) (lf 62129856700463)) (lf 83572547936280)))) (node (node (node (node (lf 1335435) (lf 15033720976) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 1080947480969445400) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 950367284655325222) (lf 57729796874309) (lf 57729796874309)) (node (lf 13577312605488510795824) (lf 2097212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7379454317793297612932) (lf 878307492667850806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 819749701456150568) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595473) (lf 6789149491433807593480) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056427) (lf 7010555472807673069606) (lf 2056427) (lf 2056427))) (node (node (lf 936845489248256140) (lf 123155504037912) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957927) (lf 900825490133680192) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867216195738) (lf 8781442889593360089100) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3195173) (lf 8560172052492199690288) (lf 3195173) (lf 3195173))) (node (node (lf 12550627467) (lf 1080973871396290632) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211759) (lf 8855337977568157040698) (lf 35738356211759) (lf 35738356211759)) (node (lf 66527500509225) (lf 1153052356020912142) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 1071986461069115452) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 123155503144984) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 837764099294576670) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 1098994319501459506) (lf 119311039013001) (lf 119311039013001)) (node (lf 9445818464107210014928) (lf 130857453863016) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1155085) (lf 123158390063162) (lf 1155085) (lf 1155085)) (node (lf 97318390276241) (lf 7379517376979811090472) (lf 97318390276241) (lf 97318390276241)) (node (lf 186922882859028) (lf 1153022668803866632) (lf 186922882859028) (lf 186922882859028)) (node (lf 140754267586750) (lf 1044926379994873894) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1253525) (lf 819747500822282280) (lf 1253525) (lf 1253525)) (node (lf 66524279136297) (lf 136354475638904) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 7674728317161321299980) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 8707718984583891894322) (lf 3326251) (lf 3326251))) (node (node (lf 104464276209806) (lf 711652309108768792) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819292319) (lf 1080969471202000960) (lf 12819292319) (lf 12819292319)) (node (lf 9150666052579048063144) (lf 130852890460196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342697) (lf 1153055658179723332) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134560903) (lf 1080971123556745246) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 7379517371482252951582) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162629) (lf 1062977069569114216) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896951) (lf 6789194542823244169252) (lf 7986896951) (lf 7986896951))) (node (node (lf 43432789794827) (lf 123158725419080) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289920815357025861650) (lf 7600959370658021179432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1630359) (lf 1153051256106614792) (lf 1630359) (lf 1630359)) (node (lf 3227907) (lf 1153022671085568042) (lf 3227907) (lf 3227907))) (node (node (lf 6715326495144419672198) (lf 136350985748600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526441) (lf 15033008174) (lf 12953526441) (lf 12953526441)) (node (lf 7047258149) (lf 104463134605326) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 1153025970560024632) (lf 3391803) (lf 3391803))) (node (node (lf 11611218085) (lf 927836091439497240) (lf 11611218085) (lf 11611218085)) (node (lf 141300197695665) (lf 131956428636236) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772246187) (lf 130853293113386) (lf 15772246187) (lf 15772246187)) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 13087637580) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577741) (lf 9150449838557864919070) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967755) (lf 129751499767816) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303956300009) (lf 8560172045895129923620) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 927820697673220230) (lf 131956428636227) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16443187349) (lf 113261241024558) (lf 16443187349) (lf 16443187349)) (node (lf 1117015867454455960) (lf 7010501415318493364236) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293455) (lf 8560118009296671146032) (lf 3293455) (lf 3293455))) (node (node (lf 972861642219094152) (lf 864793392700719162) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 1008916279908171830) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449944167) (lf 1153014972625010702) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 1062953972912341052) (lf 3211591) (lf 3211591))) (node (node (lf 1035920284480454790) (lf 837753098675372056) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125357748953282) (lf 116007872462860) (lf 125357748953282) (lf 125357748953282)) (node (lf 16175194319) (lf 129754318340146) (lf 16175194319) (lf 16175194319)) (lf 100066498052150))))))
set_option maxRecDepth 524288 in
private def p25131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4429650db8e222aac86cc521215a1b4426a852ca1af13ec0c0475f8fd21d7a86ac3f9097940ce81983188ea71fcc3a950d38faa19e2133c863032a064c0c88aa104ce378c1bc8e010c920bb2868c2ff034940ce81987528f4f1fcc3d384cca13f19a43368558a0e30e8409e909e953b1284294c4f30a511c4654f9095155e2a8c19d8a9d06e2383c55585210d9a42545578aad127a401455285c50b32382209ec711072604f254ed095155613dc2908a9f15462a74515852b21a22ab45548aaf06761974838867909da2a94251893ca0e30e8484a8aaf06761f5c3ec876f20e14346253893ca19f065483b4a9d953e42545578aa306762a7455547758eee1dd2866c6510cf12aa684a8651155d1e5e3e58796953b24f42909095155e2a7c32e9005154a13b454e852b09aa13dc7fd89c701ee05245548523081613343d387f30fa619447ec4a9da12a2abc276848d094e12745568aa9154e1664291840b08a219ec3e987f30f2211d42fb8a9ca1970d840be50c9894e14ba863c3bd1fb50ece0c783b2a18b16242e050c3815e0092860c0cb034d42fe09f8180a17b0fe471450bb89c242e61d78fda8e371ddc38d47558fb21d5285bc7d90e15416682c81b0a16b1fa43f386aaa1671fcc3a98318a16313d483750af8bfe120a856c3b71fa942ae2408604a1531a7c34e8558a14f12dc34e864c8ee715a42e047198e321dcc1e950a58d420ef436250a381ee1212850cdf51bb20a846e3509f829641a284ece05079637aa2d7c4eb02d50e2e1c5816a8147051c83440a18142002c05145a78b5e169a84dc33907a9426632986550ab141c683883d4a12f0acc1ea50959556424e27a86c920dd42461708388a11f1a6c1c986a8a11b0b841c6508b8bf617f42ac508989fa06021d9c3b302b606f2843c4fd20b94216012900382b2400a0ccc19901de06ea841c5210349419627590648ee71ee43b9508189f216d434a507f829a054401246d589ea1b5283ec66702b60b841a9832ca0f704bc0d2507981de03440125077827e069283ac3b902b63f6a09ec7f30ed60f4209bc13d026e0092839c15b1fa941c61598a9ca0df1484296506d881e112a835c7e90fcd41a6292839d031a06c236ac5210daa14b2833c7a30f721fbc354442f885e1e0e3ce87e90f051e7e3ec879ea0cb13040b590638f3a1fa438450618d42198c36583b10d7d417e0a781808b4f198c2d385590d3e17ec35e505d82a6060282dc7b90e3141661e890578e221fcc3b5505582a619bc19641db8072076a829c34709e205ba828c0b10be51ca603d87290fc21bba2c7c58f0b1a138a827c6a1209b19bc35f4ff7839e163c7fb50498fba1c363dc870ca0831d2438e50358ad216fa0eec56b0b7d000e0e282db00060772813d0270e3d40be2c49034817302e428f4721a05e1c8239bc4f909c51cae33186928a6f173415280ab04b514d62c48237205114ce02b829f038a14d40f885330a6e076482090488a6b0714394872b0fc21f8c38e873703b214d4824504b80ca138a3b3c7c30ecd4126055829f04b5411e18881f2a08b074c19381fca087199c27c85bb0d25410639a871c8b4b07140ee42578b0216920f9c29d06ee096412b8537000a07ca063c0a9018d40fe0e2856503b140f605380c0a0770f1c1ca50398e421f443b28394a06f181c2f64ff780da080234bc04b1fed1a3e34784d30d2d067e0cf819d004940d603382028def1f8c37b50338fe61f4a3b1c76307291b6e36d8008a0630a6415b47458e521f843a282b68dbb1b74004502f8fa21d92816c1b901f940ae2ee851e8e931f843a4470f878e0ddc1ca46ed8dda1c3a017c02f0181101e1f88406a053019c0ff50278fc61d1a812c3cb07291cb63f087288dc31b8439647bda04a172c39f86e98a761ba43de50258b960962811c15d06614086395901f8fc61cda3a7c5d504d51b96372874e880b0fc4026857b08091cd63f087348e971cac3f1874aa03b3fd40d446fb8f6e1bea3bdc6f90fa21dea80dc7d10e4117ce2ed826a8bdf17bc29f85f282071fcc3884101820200540815015a036405424a848f1359406e80a899f0922266a4e4c34506760d1c4e45019867e0d244f64fd39fa63f3a80bc4950b323f0280ac9a3134e124c4cc501380a616040f84fd39fa218247e941e783ce050c18550118176147a807c6490ad6195a05bc0b70a3d403605a85d504d9402e1ea90098fae1f643b75007858e035408f45c78b8e28cc544859b150d1e1e3e58786a00b13cc251852aa00703cc7fd45c78b8e28ec2cc8a388b8f16742cf8a9a8b8b171c29e85c4a00318f416a4fff8426081c6484ffd89ea1b4c2964ffb831e06ea7fcc5db0c0911360cc8024888f113426884469fef0fc42bb84068baf17642eb851e9feb06440c980249fe713ec0c14ff18fd21e727f7c19901793fb62f38b8a9fd711442344fe988a6122a3ccc1cd039e0942375c6eb0f313f9e20784889fcb103c24b84849fc71a843604fe1993632b410b8cb29fbf176c1364fdd8a4a13c40a38347036a05bc1c5c7110fe61c1a0c2c26704d606542ee85df0a3d05f60c284d502f90e261c5851d07113f6e0cd81bc9fb313c41a086789faf0e840594f978c1e182c7cb4fd5831e06f2059c14b036102be05780b30a3d34060e281da98d33404018802b18d134066808027191d) (q (ReplayFast.packedGroup 6 0x8fe0b187c713b2059463d8089012a42f458f41638f8e2c948118163047d434e55484bc847f2ca4703823f1b462ca432882ff1c71058e0b18b2513b2408c8238b28a17b2c8420090bca08f13ac32884c120ca3fc426590d2a04713d4608c5210a55058e59287c713b2058c6088e070a420d9c1a7900516522c2458f841d8cba13ac3288fd90fa61f543d38ff1083a12f280cc5991ecd08fe1028e0718f6092411f8243012a38cc6dc8def163e165c01a85990577340481382baa027157c6804fff82aa04b2373c58b040514ee373853a82d3418c0b447f383ea408a3f4c675098e109a3f1c45108e91f8617a8233065d1f6617083288faf15b41ff41e383ca078c20346dd805204c403d86dd0de11f460ae87cb80c6138a3e1c5ef0f83179c71a47bf82ae00923dec4910bce119c23a87910f111eee36391188f73148c89d41c983921ef20f9c1c703e51ede0e49046830b07440c245a78d8e169a0edc56703b51ed61a290188f6708447ff47778432404a0d9c52503650b760e582dc85bf072c16f42db83960b6a0f8c1c703e1096e0e4825a84bb072412e42598392096212fc1c904bd0ff61f683fc83b307140ec44778a4611da0dbc525036d06be29281ae836b14940da447d8a4611f223dc52308f511d6291847488f3148c23c41d7838a075a3b0c7770ec11cce3bb87328a131ee4284477f8f721dfa36fc7d10dbd1b763f186dc8e031f8c380471f8fc61c7a3c7c7cb0f1d1cc63e587308f531f643d447b18fb21f5a3d5c7e90f551e2e3f4878a8f5b1fcc3d647418fe61d023b4c7690f7d1df63b4877c8dff1edc37f46f38f6e1bca3aec7c30eb91c0e3e187028db71f8436d47af8fc21f0237ec7e10df914ee3dd853a8a131ed428447ad8f6214223d5c7b30a1113363d684cc8f531eac266477f8f5e1332371c7a9099910363bf840c80131b8c00446df8dbe00228a8c14b036314940d85087831e053c0de4fd98cba3f627ebc5251fad0d761ae9086a05f073c8174537839214da821c35b208540a60e79028a0a30744828500d83a240328a7c58b1ff13f7e0e88fde87ff0fc41ff464d896e1932096c4b9025907ae0e681ea8403073c1004203839e080a0ffc1cf03fd07f60e781fc83f7073c0fd445587ea1152200c3f10801100e1f8840284db0744136426983a209a2135c1d104d50bb60e982eca14f19a48534535839e14d28a6c0d10196452e0128137029a05fa3e3c7c71649432629090c88f8f1f1c4a991498a42129c366852e8f8f254c29090050f8d451e364852ca28b13e42da86929e070ac42fb8f02a2871a7c34e85fd0b4e426434751418bde179c7bb513f804a44f60aa8ffaa27706bc2828476a273103c24c844aa26f17bc89ac5e71c8d44ce2da868ca2630664012512f877e41ca896c03b013144ae2b586570a9216fa894c1490639449e2e28f70a24b032c0125123881e138a890c07122270fdc2224435886a138a3e3c13d163e2c9c2ce887d1642179c1fc85ef1c7a444c71647858c421f1c3c2511f8f461fba88ec56f0b81446e0f78ec0a2331a4434a86530b4d445e3c18426a22b03bc0798024a1f313c41a480770b3e43e2889c56d07fd44460a790c6a21f0cfc32e8678a21b14940a381b0a21740241e75109825e0602883c7d90f094416277816e8e171c2c3ec876f07a143e687c816e8e9b1f443a6510389f6138a57cc5f715f1440633783c0a147103c24c90a2a1ff0cfc33dc65d0cf541361df904ca1fb13dc2965085a10a0f5a86fc52521bd43ee28984e2a1f3132c33d4743881610b2155c7cb0e860aaa87bc6230fae1f1e3ec87c6a1eb0cdc15a83d4a1e7073418250f18cc61a42877c3f9084d1d463a886e780121edc37347e787761f9a2f9c1d10be543b60a3816aa1d708b464b40b38a4a0eac05950e989be05fa3d1c7b90f45439e66c8c95041a329a3c8c7f30f21332603b8cc88e9f0ad44ae417183a21d3a0b3c171098a059a86ec68d214e169a84ac4f9165d42363a9876aa10b05ac83bd0b70edd416626284c306391f263e587c8a0ab135427086908fcf0b843f3504f8cc61afa7f0c1ef1d3d2abe751822d1fc12ab60f7831c95571f2c3a14aa78a4a41623f3c35120a90cae19587e6954b0e740a383d120ae41a2551d06b0ed9271e554867884cf1a840ca908c827b2aac09e8267138e2a86368834d07c90cae3f487d486530ca4270832a94571b3c1f249c7827a0ed413348638a1e14441c6479d8ca2130209ed095155e2a8c4318a2b20ee271c1a381470f3a2a841ce813d20d124f61c983d08f3b2aac49e84f3154a06544318a2b20ee271c0a38aa3212a2abc1a390dd034a04bc84a8aaf09e205ac38487e90f3a12fc1fc8aa6927b4374555852b155a24f2432c3bb209d218e86e826710c621940c7815b1ff606940d3893d0276050c0569084a1cb13dc87050e3832a069283bc26710c621941a8813f20ee05f40c98191153e24f2870c15306a242fa83bd0dd20ed437e0d8905707a92ab684a8aaf200a129c55285c5155a2a9c2f785990bce38f286ec5211555436e36b90c895533fc43ea4a9f810e01f40124711831e06ec80180ef021e04dc0bf4267953e436c515814b0e222aac29090dd138e437c0d286d11552387c1338e4aa1bf2a7c84a8aaf068213c432e812f155205ac8248fd8a1bb2aac290871109ee) (ReplayFast.packedGroup 6 0x395410a8c90996b32d41048221194532d665d820b1d65326e16783e69913322410f82130456321a644cc89044a083464d4c89a47e322263ecc7d1ba2082c6dd4c9d996a08941068c9c996b3aa41058cb4a49b00f404f524b861604a417652498cda07f2730c20d04263982923c379163521e6483859911c521b62c9801b00260fc443b8879013211242cc886ca48b0d7c15e83e28ecb1d9480d85a4a4872404471849311ed49062ed8268a47f086472651878b16461a91ec6c10d8619b4854523b876e113207cc0fb01f2009291cc1cf039a093a91bc54b0aa2181291ac53f0c0948ce101866d0b161b1218dc0e50369072e0e381cb063548c6278816aa45f06540d3522d8a1e14441c7522b88a600923a8c75105bd48a63679227876e0f9a88ac18f034d113690a9115038348540e081bf02b21132912d09f0d8506ae044807f004906860d085110355488e34d86a8a44302b407f5079831e400c90a81bf20f206822d1c5a3243f1da4393521d9bca37a41bc8dd8a437066c0df521989aa137c2245217882e03d424251f1812a47c2892c0d122492c2658483fc9fff12940904197832e3ffa90ac1551fa9484e0c781a4a4231a8485d86bea41f1204257447988a211e28f0c14923c11f0e0ac87c2a41b1274297520b857a17ba8b4c5110a1e0edc8b483b70d7d1ab632886aca41313cc2518530a40f166472052058bce1a6c355520389e61284298520187f219447df49c787f238c2356c9c709790df61be86aca3ff1b4472551bda37a06da58fc3f9163d47f606a828a8a1314243f751fb970a11445c451f98cba475a8fbc69f0d8947d680d86f8a3e70a0c806828aa3e316e42528446a3df049c0af438b828e0e2c88651ed8096101a8f5c14b029227128f4c495085d479e27584e7142d1c8639081d8a3cb05240b551e387f212fa8f0c14714cd477e1fc8b12a3bb126c297417184f205c28edc2bd051547661318558a3af13a48eac65122e1474e3748726a3a313cc296501fa03e1d1a1acc09706b2054c7f951cf832a2ca28ddd1bb0885473627c85b50885450e33186bf22861b0a8e5c589040547268358712a38f003404d4da389ce368a8e2d06b0d51470e05a8024a3830d0482351bf80ee04f28ded15b08f509ae058826aa25b018489651bb8082101a8dcc3f50a3d46de2bc8656a36b16cc34750498ca241228d9d0a90d7946c608180b2a35f079412651ad8b9e15628d5c6cb21e145ce1708b298d420e32593c77b07f92c961a4859b0cf92c8e2dd869496131df43934a418b6e1a3a43ec6030c021562388c5730805058e0b18b2509ee1c44837487b87f23ef2388c163161229040a78b2509ee21ec43e8521031e3fec2958711027e05fc0d1803b22d92c268b98b0896431f943534b1f897a2be42374b139fd62be425e4b0996422c9458484e90d922ca2584c163164a13dc290852b16262c8c24b849b163e2c9c1fc8b09098e46ac59486510b32469e25e8aa90ce92c260b18b2509ee14842958b131646126c59385e721ca2c240a58525235646b459485030ca21974353906b0dc52c4e228852502c62c9427b8521234e14ac24691ad08162c7c2508b270bce06940d58195017e2c4c235869b0f5a1e228d6cb2502c64394584814b09ee1484295848d0a4a46ac59486cd0cba2c9c3d385e70f1211ac05f81aaa3571b2459251a98efe1f728d3c18703491d862bb83fe86fb0df43b087f0a34b1b24878471b8e361f7a8d1c36502f946860a8809ca33f1a84362519d881e120a8cdc08302a205fa8ccc50308d5465e3d891070fd145962f3916508cd4656049817ca32711443d651918cc219328c7c4d309c205fa8c6c0470801462e27081808fc7102c3f1518981ea00928c3c067040543fe2cf90fea30b3fd40d2518389fa0da43dd51818d8e198c34a47bb8cc61eea8bfc09102f945f633186bca2f716cc2ac457b8af6101a8bcce331b9e08346dc51778606403c1855151874e06348a8514b82a2452a8bac40f095d1c460a78710a2e704fc0b1442f87f210bc25f5171938e13028b7d11f0d4d45b605680d8a2d714840d3516989c206f28b3c4a10a4213cc295416982d213028b2c5030d4d458e33783bf0d8945861de915f8d421afa8aec6bf0d7a0e5c2fa81b508f2456e3cb8716a2b3132c33c466b8cd60b943265157807a026a8aac5070d4d44ee2a48656a2331e0c25e415782ae4462889c0b50be51ee638a87950f71412689d90491fb1254e27581470a4a19747ec87d30faa1e9c7f88409222612f20b1c16312a519ee1a0867aa2a7103c242513f8406093289dc149068205ba89cc40b08ed44d6020840082c7058c8a48b24a22f13d4369853082c72c940b18b21164e125458f90c18a4240123dfc15d0f7d407604a84f90b7644e26d1c3f9097e119c57cc78f0f411876801810b0196034489f447587f2445c25f416382c62c946d184a7164e128c58f8b290b321274591840b164211442f38af908ea1874375c6eb0f99368e0b18b25094e2c842f786c9226a2c9a4ecc1150f8f148480e47c382aa00923adc4d51ff508fe37b875a82c72c9411f81630f8e27646d187c316520d0458487c316520cd443d887d0a4214ac26984d52182194471c50c1828604ec17c832f03ea3fd486080248f8713d42988b210da61f0c593511985c604b285ec3bf0379))) (q (ReplayFast.packedGroup 6 0xd3427888fd12020ed4337826717561a6c9a3812f028604ec9a483490ca245bc57985e30fe62cf401281df019e476a9a7d25923ee17b29a5d34b14494d3609791d6a6972e2c1a09347269304bc82353479362497459e53458d4240441c7534388b61a9a9a0c06104054cfe1d881950d420e3c09f83610342462c1f080b1233e09c42f9533d812613ec0d089d92299461679f9184a51b0654946533b8656130a99cc7c90ee14c7e328931ea31b463479e8400a66f16642cd8942a66b0e4c55246eb8bee11e4375861e88f317dc23c524995460f4a836c4f3092e41b2846d08d0631468e0ef81490cba1ec43aa92491fb20c64097864f05b20c227e3c65d028e0d1c3e987d50fba040c3a9906b0e1a443418c92c90a0e0b6409786a70c9e0c226d6cfc71b5a12ec7d94f3986561a9a76ecf531dba0de479c4f7f827e468a79fc0d71e7b050c0d04ee78326033c0d34ee3869e077c1254edb9db63b9c79f83791efd3b6e79e8ee306ea3b6a79ec37b06ee3cf2069c3f3096a138a066c0cd01a600920f1c1e304a5434e27490d2a29713548a542e785ce04b2999c4cf09b605fa096c14d02594cc626784db0301462e269918aa65f074c0e7832ea65b14740d350e989a243a2977c09325de4b7a995c44b088a4ca62b68406a64f017401d809ca637064c0c8813f06ca05f401d931aa64b06440e982ed0aaa3fd2991c4911355446627683f90ca219de88c8426898719dc261867ca63f13a498f53218cba0cec988531f8b320fe4869d0d30cf94b9e27492e6a63b0d948bf531b81b2077c324c30b06061924176484f856a04f2426c84d109e009298cc52512de25dc4bd8509a5ee1a6c0c684510a114c5e1ce83a112dd27660a8808502fd021e27b85210a56021c03e89d8a347025c8d15315827e0d940c051538932454a989c491261711442f3859926154c4683d91d6a61f13cc24b852aa61b0fe4356530b89da19441fc91970f1a119a88fc65107f2423c88f84bca613127429584d109aa121428d81baa60f05640938024a493052432e84f10f6242dc3aa840d02da0c742c9807103da077c12749cd8b3616644e645a3843e168a8f4c4e723d12c962788b24885f139c217447589ce11d2908c66f249109de2ea8276a2e70ef4908467b877645ca206c4f10cf50fbe1f7840ca41b1484906512d846a44b20b9c05f02e5099e1dd8266a34b13d48d250bd82b642f20edc1c503b54c1617490a6a4571224243841724554c0e3e48622a6030b2c1f1c6cf07c519a633686692152422c36052ff8a4a1a6c0c687ac8f7b11443de52fd86160c0c3248656a5f712d41f984fd0cc6138a97cc2c325e94bde1c992049117222c44683a5113d222e1cd83991115427684e83c5078e379a97ac0d5050d4bce08f811b012a12a2978c0130aaa152c2a1813f034205f48ca917f24ba044c0f583e9061615ac18b8656a3fb0b0c8fe52ef8a96150c2e192d30b7d4bb6353850308d6221e05f81a090ff21fc2f38886a5d706541d88b2886bb04fc1ae52e9a0d61a9a970c3f107e6152c2a184f30946110c22280950b7d3f3e3288fcea403150c2aa865707e2242c477920111c9439e97090e70432089472c431786da198c3658316a5cf19448b752e5827e0682971cfc11e4a18347e152e199b23b441058e8c90f321e448052d3894a4b6a3d9cc8925a61ecc72a821d19454b7e1f883f309f6112296ec2c307d10e0e1c1851ea5b70fc41f9809309f6111296cc49f25af0fd41f990aea5ab129404c52d3991232cc732820b1d4547361f883f323994b4627e84b507e6199c0a984e2a59f05c41c852cda0c20ed417652cb87f22322964c34724614b1e0ef830488a703c42298484a58b1b1c8be52c3a4b217b42e886bca2df45bc260517b8b5a45ea960c52121f925664ac80e5129d15ae2b586830b854afe02392bd8ae6101a95dc65115b542fe1b090bea573002c0068104871b0bd41c652b78276009295ac1d303a20e420b8c0b102e14ace3268558a56317842ac4777838e1dda896c11322594abe0308098a55b1bcc68052ab8ade4aa602281eaa54f1d2416f52a58b1207f2951c64305bd4a860189292a53f162419081fca53b0634886529b8ade090401f81eaa53301ec379c6f30e494a5e3189034a52b00c40539293a4f61692948c0332079410616d90410b494a3e2c581fca51b03540d3528b80ce07ea944c30304ea06a2943c06103fd4a1603081faa5070184940c58903fd49fe028807aa4fb106c254527b8e4a1bec060527180a649c293cc23500c249de2c581fe85470a8c055825aa4eb173412d45a38abe18442bf85a303b149ce0308024a4e3160c0f8526f8c0e4962936c0b51fbd407e055828f203e0ada935c13f24b949a62c59028a4cf00c40eb5265816a019c082431789fa1a5218ac31709960c523bdc4f909fa027a0b9c17323dd030e01983fd0ef6030a931c02b1a0109de2ba82770be1497e054925ea157173c2c58627215549860188d00a4bf173414882b9203f407c12d525d81aa068292dc49109262f3a92cc5cf0bd92c7e2738b1ea4af15a42b8868ca4ab019c919525389da16648cb525184d209b4058828aa49f16cc349443d808215b421e84029c87166c2cc8ae09beb390c6fa86171c7d48fe4808907115221cc44b859b067e07bc7594ea985da0c2265accb51ce2) (q (ReplayFast.packedGroup 6 0x2847008de31c62387c7208c8506f2108c5cf47d184d21f44587834113c51f467ac8f3b248e3b7a2bbc6d107ca0ed429083e921b6477416282cb0aee24441a08349127d1c3e26984d5065907d626a84d3065e4cbc0fa4577835a04044ac8d8887c701dc0b64251893a1152058c3e30162148487182510aee179c0d081a503221c3c1a68c130fa236969b182811d51304e2f787d090eb017404c47d18da2391a3b2c5e71c8915de12880b10a42438c1f186710eca0d7c0d081a50a3a0d34368852f0a5a474490084d109a613542e286bf0d7a0f64947857724ba3cfc25680a1090201bc8c29325039a0c222bbc193032215dc0e6804501b23fd408a810b00dd1d9612880b10e1f14840d2819303420c2c022845704f6036408b86d10a5d165614085ee84a302c429083e30ce24dc40d081a50a3a06440c9825106be0d3417e912b0b2a179c72383df07b61b441f345f38a7e153c32b459586be148433886d10a5e14b48e8920109a2134c26a86bd0aee0f6435f4577a51e15dc05087b3129515de068811502161ecc0378875004909460588521034a064c0c881a121c6115c12885770b0b15e413d92a88aef148433881a50322438c97e83030a820bb423ec3b508f9094633882c9057a0364022803b25fa45dc18182510a820bb4193847d8da20f9222bc6d107d107ce0f9828484f309349a0825283e714fc92840b1878606b423e85e707c602c40f986511c9619440f98e4503420f6c1ef865103e617bc95f8279050238747128dc11b4e38bc6fb8de1006a159c3b2870e83e713a4338864f26e20d3417981f31c8e0bcc1ed91cf1bfd07ce92e8e47066a0f6c8e78b0d0cba1a6434d8b1881630f0c0d6847d0bce0f8c9b483e3078606b423e85e7016207cc3288e4483e717bc0d08281061502c633883e326b20f0c0d6847d0bce06849b8857703e6438c1d891cf245a0f848078271016216142f9803b233e134c8ba937283e719c49b8864f26da0f7448f85770ce24dc432785e726e6382c1a083491b4a38b40b2803718fe44b401d84571c6a110421f8e3d0b2a07cc9ad936a83e7374c7118c131c3219bc19487d105ee026497e8dbd057a14fc68082690e3a3774396873503e5115e2f384571642261a9b9c4b31c6a12544ce536d8bce0f849b68e0a8aef15dc0238406a6e34d8c9af536f8cde1b0a9b6c397076a4dac34d86a70fca040c94e915113e94dae501834116e12c8634d92ff16414da61f481a11c8e4d9e13f85ee9bff0bcc70c8e231bfe0dd44c35361a6c227d419f89d0a6cb1a6c4c353638a82153c2f6536186820d24561535987c60f0c0d6847d24ba27842f3925d0bde382c1a0834926b20f84164813ca6b30ed45864f39876a0f821f1c3c3035a181c1d691670dae148486d852f0a5a134c0d2851d07c60d7c05086d70a4206940c9851d0a5a134c29790e31e720b1435e8fdf0c4e0a1417e93578ca2392a79cc6d706be0d3429081a5032614740d0852d09a614bc86d80d9008a1afc35e83d90c5a4a3c64dc7b302790f8e1f4862f0d790eb63f983ad08fa270464d8a63069a291c16283e288fb11f41d687f319364d8c79c518989d21e7279cc5251406063434d935699371974097834123ad1a6679c86788b0b02c406c40f181e24622264cff10f3911f629287f30b0a27d43679359076a19bc50186c30d7e06344f485f50bfe1a641d48a2308a203943d587130f2606dc264847c8b0b1fcc2c286cf26b20ec464d89788b0b16145b8935b8d3606342928b47075245bc389929c875b0eb449b925d148d0eb61d687f326c24d6a9b1c6cf0762326c48f4487893e121a9b0c6cf07620fbc64d85ff020225a41d58d9301ca26aa9afc5710cad4d761a0865d0f621d547ec83190c9e0b64183535ba6b62c6492e8986a6b71a6c0c6852526af45448b78712875b0eb44fa87f3069a0f8c167891ea6032e742cf8aca8e03167c1fc90d28b0b0d349808349069a16121d6c7f3075a0b3c92e9357161907d60fa8024875b1fcc38083ad12f20d34980c3b50d9e19bc1f18f5f0d863d6416292411dbe0ddc58c470186920cd43f989790b0b0ed41f19301058a04f21d6c3ad12f10fee2a082ec87df0ec47f1405b898212f43d3812507f6016c2c281350e020fba208c4110b214d663678864a6af0d341f1c3b507c54d562f4855882af06440ab52898d9e0fa2828c50f0d9e0ec436083e7245a0b148284a2b876a28aa1d6c34d075a4a241a683ad26a94a260ca82e110c64a241c45355832a0b844318389060606a4058804501b141e606d91528fe71fcc83c8bc926a3053c85650798fe62f241d99079144a2e2c5eb84f106820ecc5c5920f8cba4c3283cca2507662e2c32e8341269a0ecc5c5865d068213c447e8901031e06940d0850f0d5a0fdc1db9079031e0edc8569215037e135426f84e102b202b43628025241e4d429a9c18f1faa06fc0569306a6a300ec2225175889245d422347f38fe62f229a1c4d322bd1fce3f99343152d432e09f90ca86ab19bc1da815306aa06840be8181268f13ec9a3534b8ae647b2229c40f08a54d0e09f8361034205f48c5934302a6438427d83b5268f00ec1f08331022608d4030809ca68704fc1b0817d0a4a4cfc5c58bab031a1a6c274865122de1f548878af3012226c28b7d06b1fe213a432884bd26861eaa3f9ca252696) (ReplayFast.packedGroup 6 0xabc86f83d50a0e1db47f8906b097a1a9c2328fed058e345a7e3d12d03be035415f828b0bc601543369017068e13c485a8b470cba3f1c86650b5a25a077c06a82bf0516178c04180550cda405c1a390b50bc613c43388651221a12f48a086d917164dc41598f36a21b1e6c3cf81030fd64554886514187ee0fe48f88b7ea27f0c2c2b892fca25b19b402a8347161a2c0432e84f10ca24c343569151165e0fdc8f885e7167942ce3e982d9216543e632886a88eff0d1c0419349202e0d1c3388b010efe1b648a08b3c8eff0d1c0a384f10a4a2c3432e935d0e2a1dbc0da83d501b6039414a8b3b063a127c2ff84890eb210243bf4f6f80aa19b41a38083119a3dbc0d683c1202e0d1c33890f906e24cd45658f5f169e0abc36c82c71df943e606a834703be0afc14585e301622d3c5b890b58ca24542336c2670cda01547b7c34711a34cd44c348cda66a2c62336c2670cd91b761e88aa70eda141c85a466d80aa0d1c0a380831ede4d243369335169e2b2c15783d50ed61dbc08187b1216e06d487c80db01ca2e745d3840f093212242ff8651164a2eaa336c34f0ce202c458c81df057e0354181830b05160b949af4055810601541a0912d16ed02ce33686c480ab020c8968b77227e197446888cd028e13c42928b5520921944832930d1fb21f4c08187530f4e02cc18e8055031607bc36e51518cba13c47ec86990fa6141c8d8513f810644b45bb83ab16a944b61338083172a3dbc94e8f3b0e25435e1d08707216e040c3a9876f205f06d418e829507a9405e1d183a1168d403e16392f49fcf12647f344798922039423c4fc1892203940db915b08f13ef67ef8e230326147a7d1c0d5057e0a0a7bdc7970f41121e2ff84869ef328341ce8a029eeb0484240811a9edf3dbc7b9c3a3073a2d3a7b7cb951e0b0ea45aa457980ee05ba058c3472669020e33880b10106148427b90e5027e0d8486590cf0302420c0d0803b02a24c941838303039a15e47fa85550cad390e2f392ec9bff080c20a858b091536b62c782008b2b150c2a585be8aef14f42bb43558a86152c2de42f7849640bc12942cb827e4c7498d423d889218cc222412d8a8a15342df41138a8a15340e781cd0b7a0932041c0b106c204fc04183e90342432c7b983c30ce2044c3f993670bce04b47e88585267e0d547b7412d9eee193c339830b1f9a09ec11e92aa822702c409f81a101060d841f490cb0076044c33882cb058a036400a809d09f6438499f8f74810702c41b080b1078606b4338813f2196068401d86cf0fe6179c99f83551eea0f8435b812d060e0c2c2ca82f724ba033c04181e91e0a36b400b814d21ae02726d6c1d30ce20bb42a485550b7e390a17bc1d30bce00ec6ff80d9003a008405682ed0a82101c0f58097096648ac9918dac825b19c409f90cb03423dd42f3803b0be64dc47bc925d019e020c1368f0522560a140e682f70af2195c2aa8e43032204b2721c025010a12cc721922b26463f027bcc67126e2179c01d813f1bfe036400e8f6f253615e40f580970966405c5974dff8bce19c48bf9195022a171458690171bfe0cfc5704f7580763dcc7b7823d04f616140f583fb060d3dce089803b002e00740a680d903020af427d809c8b0b08f42c24f6fa5fa0fec18140838106077c97e91770a7a44fa79dc525031a1a6c8b74f0580ba03f22bdc35f057a0fa2026c04d0af538ae1fc8e2a9de310041ff8405008215b412949c7a31a271a76ec6270d793aa622085c49c8b492c1824e2583f607f4035858e9c4702ec1364c85839a0744141471b8e364542554c1df05051fb626984d5065d132636883b1268614b222bd3030fd90eb606a8aa88163194405842f987620f82058c0b1099247fc17c8521075a179c303867126e244ac17f86d123a20f947bb8fcd139a0ed42cc859b06822afa17cc3ad0bce0be472283ad0c0e0d7c2f782bd08ad0be61d686070ce21a5c9b885f305f20c04975835f040a179c1e186d107d23ef47d18f491d2a0af401c85671a0209a43918ef10ece0de41ca4aa983be476a264c0b1025e0eb426485e725ce1a6c5548c851bc30ec417891ce955313a45018acb0f3a2aa45924c85990a132427480b1075a179c0978de11eea4d84133879d25ce3fc434d87d514062c945654de1990a132405883ad0c0e19c46f083b526c23dec35b83dd1ef23c143088f6f0ad215dc94b4de181620eb430385ef025e0f8413982c31bc238760ca86a1071d37862f3936525cd321626480b1075a179c303867126e244ac2f982f906020bfc6f083b507624d846428f771dba0f749284de181620eb42f384c90ce2181c9b8912b05fe0be409791cf1bba32165018acb0b360d247b544c981620eb42f38607025e38747118c8506be13a415e83e1076a0ec435b8de11e0a3de430884c309921f52711c35f07d2482c7e84e1d86be02c41d685e70c0e04bc33893710be60be470e83b5076237847bb83dd26d938761f091cf057a09a476d8b189bff3c047b986131ed137869b58ddd8d364b9a56fd0c1093a2b7a6e0c5730ba617b26d3cee704d932162f78e44982717542f649118ad216f42bbc5470bd90eb62bb83c3035a0eb436893568fa31b5c16283e88aef0f0c0d683ad0a4219c434b85f305f20c0417f86d123a20fa41f283b5076215dc9b887d11dce47f415e826d2256)))) (q (q (ReplayFast.packedGroup 6 0x1e32402caa3079d1e3627480550f1a497498e8267165e4c341fc865d21a6167c561478d80aa497498e8b2f07f2447c98090d2898f0fe47c4442b80aa020c46788d3027e4c7456b933d027e2ed4274859f0ca20fe425e878d21a61e8426383350f0e10ac038817c8fd3103c24c932a835306540d4478d89d2469a02ac08300b20152370c6e10df11c5625e87a11fe21e1c3ea87e88b2f166c2614487a01619e218dc393073a423c0d9caa307a106163509345071e01e62ef845480b301e4860831b00b214842748651030a24748b389210922132c48a819504ce121c489418580b201e4860865109d20c6c29090111242179c0c2891504ce244c32e833b0d3219e428387d302063f5a0c2c651031a0e7479d8b210e26113c0c281b28997179c68b44878cba0cec58d44598cba0cec98640e385c24b1a03cc31b00b201e42f3845901c6121c50a865108a22c844fe902f13b5121e274911f090e40bc98989de890f4c4c500445989d224641fc86510b3212548cb878c81c701e418d80590a421274071845913fa0654990826713dd116624a859907f21162071c4e90bce1a6c88f92e7025e49744ed40df8fd61ec43f281030cea132c834407980f20c6c02c8921143213b488f8a05205e278a03cc059081a13a48a48919123a0fe432884510816123c58984bd22321e6c3d0859f0f221e1c23b842901be038c01380c10a7601e2206c52120210c6e02c8917035f258c02c9149141e179c4fd869b02c6497409792e680b3016486081af0b2e06541b9831b04ce10341a3814709e2258432e83a1090e179c38a81b10a0e194434c440da1820d1c0a3852107460acc86f83d50a0a1dac3b6876f0f221e2c3d890b708f2414c9648071025e06a405f85e708da11ac1fb848d1fca111c4bb859308190c6e290837d09e643041a3814709e2099c4bd865d074225ac86b9053259201c435684bb12a63f6424b87d3135a040c18d40598b2e06bc02c8195068e20145ac902f17212d6630385ef0bce2d625c8d31f12c92d668c68e2d07f22bea402c347028e14841d182b3100a0f5202cc1af04ce165c1a3814709e214842928b59074601648179067028e13c40d686710d9a40440808d7f01ca06d46c487130e2a0dc47f882c123462e444b94d7f92ee483c4cd4b5984ce13c46bf8b58a0cf267c603897a96b32d649078b489aff13c48a4896512c2301e20e904880b30d1c0ca81470a4201641a38147034a04bc9648b0f0cba435a02cc3a30d42065429081ad0d9a40448a4810112b206d46038715020601643aa876b072235fc1ea82d9051a0c544a8502f8a424a327f2c4f3081e125c222498583be0dc2402c76f216e41ec9644597835e2014290837d09e643040ca81470a4a099c4ca84f112e219741a086510b2e123458d459789e2165c33c8409235120160d7826712c6261440281af12c64c7c4c64b1b8bce19448ea86790d3204bc3ea81a90f1602fc8cc49638a424a340b14805835e099c4028963130b0d044b84963835e099c402898d09e2483c4b8480589e245245db8b790cba0d0498647dd85a637ca32dc6cd10c9179624b840f09e646ec836459789e219e43ea87dd1fe21c3425e912102dd14ee37b86f0835f06bc29d865b0a760d1c99a81470ca243041a385970bca179c24a859909861f543ee878b20d61c34976812f24611ee63b783d48cb70d1c99a8147131219442f3896307460acc1ea90df0eda141c974465993024c7c4c445e5a08e04bc92e8b148b2f411c097925d163514ee290914906fa40441a39335028e13c4404880513022614328904707f2123c986840b08a204c409984bd21a6196c32c87a10f3e165c3c787b908ce037c07185e50a75116671487d71c6506be22c902f12fe14841be8147031a26543288f3b0bce1c4c59081af089e114406d8fe5132140be4bf84f10a422e5e34d8b970ca21e6c3cf92ff0fd6114435389910bce2654808c6cd23b92e5e4c68b918ca2435222cd0c1229211645c88b971f8f19447bcc3f9092a494c3c6c78d0fd6459222cd1492182058c92e80d5231a04bc22c4f6f90fa1af269fc5e70d4d117692e816288b719bc35e4459a3121e6c34d92ff25ce114422d845d08b2179c5e2849d1a7d345e2288b209083179c973483f893a485a1bec6cd1539061606d8fe480b340440c2405586fa0154420883f0106283429284e90ca2099c4fa865d06760e840a5867922e21ab43e9803702061e9c0d881b5001301640c4818b00121c0c09a477f8cba0cec33c47778ad216f21bec77700aa280c0c680831ef228341c9869b123e03543bf8d17066a0d144e881df057e0c0c185828b05b2193c2f1837c9a2f01545018083141a0e4c34d818d1ef214941e8916f0ed91dfe09791890ca2419a3bbc05513c1121e1a387b1216e1d542068fd92592414c18c831d0c86049424347298eee014c394474b967a0acc580466d8cda2d9415a8ab88cdb0abc1598af2890f0b7c3a5877680ab01543369017090e25a41a3814712f219743288fd90fa61f7c08187530eea40ba243cf6f032a01543369017068e051c27880830ce23f1c1b8877f01aa345c32e8487157241243288fd90fa61f7c3a98775063a08441ea44878cba0d1c0a390d7259204bc0d4935d0a1a1c543b781b507aa036c07282af05662bbc2438af29a2f405c5a38ac30ca2) (q (ReplayFast.packedGroup 6 0x13dc0a98c1109ee123424e842d1775132e27b84ca8123077c04844298816123c21449638d7a4c14845494382960eac55643ad8926102c0728942835f016c0b08009035e258c1d6479d81aa11760ef82bf051501660b08058835f002402d84f1035e2d4c1d4929d0e263fc422e879c8fdf472435541af82c206ba1d6c1af1725016e02d83ad027e1fba4cac51b034d250e1d485f723790eb60048943066a27ec1d6805b1416099c4f8833f13fa273a0f1c0950b7247c416681e2875b00244a189fb00b6282c4ef8995025e0eb44ff4a0180d2412a1d6c69b13e20cfc97389cf0bc60eb44ee49df8012250c4fd805b14160cd44ef49fb92860d0402d8a0117060d2457482c913f528060048bbc93c718e436c49439286016c4f189f10cba4d344ca49e38012250c4f149fb869a3ce24a1c009028e250c02d8bbd0ca2099c5c1865d1fb21f4c3a983b1239e0b6418c83ab16bd250e02d89fb028e00245de834d0fde04bc32891891fe21f542618ba3128628ac5e7859917bd27f616482f893f71fbc09791f91705278e02d8a0b069a277e4ee83b513b70b0c1f04995a4ba277222ec12f08b9250e0c68b5f075246243cd810325fe06dc22780db01ca454c5ee47e789d2433233cc4e90ca21dfc173c32b211d092e27690fe833b067417341418796387a048c091057e060c129824b02a2472a046c08d028205f218dc3a10296437a06fc651211d002618d867902c2037c004805517050c6e33c813f0cf2037c18d83450fce4c74467c05513491f9e38a84fb061a233c574431b8cf21f9c06f865106361e8a33cc67901be250c00489f492870d1c9a48055134a1fbe92e8b348fc70e8c5a146798cf2099c1a3933501be1e8e02a8ba28cf3037c02a8a1c83970e4c70f40df8396037c27b8161001243943f18651211e0c6c3f287ef066a040c3d190690cf246223f1c05516dd072e4ef80de8013194427485250cba0cec1d0814b0efe1ab48eb87d307da00dc08187530f4e3f5c0da81cb00111d3e3a7884f12951c561a8905c8d53015448d44c58ace1692215c52121c5037e02a80df0d9a480c60a85212292404429684d308561aa438a84e90a4a13140a3933516de301c5cd46a98d42065435e81a70a3e17ec05784548857099c2158347123510ae21593351305037e02a80df0d521c5619d834713e11aa629284c5028e13c499a86a916de412420e87148d5314840ca93490349131629089f1085619740ca931081bf015413384c5068e287c4ff83930d361aa450984ed0b32194406f44c584ce01542159335208e04bc26247158e2a2e6a262c98324ba2c5a215c9ff031a0e741c9842b154e1dbc3d8865109891c6603380fc83631c640d84783891e1f8a1ebc21f07ad10b6328840b09da250c26183350302060c097807123121e0c216494389da1f543ed8ff10f0e46243a1812f00e205fa409d10b098511ee3ca847a8e2b43044c146998d322f442cf8aea8d53430448d46998b36166456e467d87261a6c92486a881bf037c3544679828a442232cc3a30566437a262c4c522b1140e355850308cd132e25386cd0a6110ae1ce893c881318948cf40878bfe025a041c3f90855015602a8083010e04fc22e840900aa016c29090cf21ca021c96086cd09d2020c4ca897112fe19442f3833f13c62e5a204c05500b6148486790e5027e021c96086cd01061174274899512e225fc32885e70cba1a6c34c40878ca219f402d805525821b3427b85210a56123432c8715027e433c2048335067605f426588a11146021c4b944cba00a4c3c98c440980aa016c29090cf027e13dc295848d0cb21c5433e84e90cf2179c20484cb06ca466c98e817d12e62054409808d1fea4c8233cc05500b61484867813f09ee14ac24686590cfa4b0436684e9200a4c3c98c865d0cf21f543c5906b1c85196633e805b00aa4b04366813f0cb20cd419d817d12f622b445580868cb3015402d8521219e04fc33e92c10d9a13a44ed8659263a250c380911f1599250e5c08ae3173e0e844a1465989d2267c88f865893b7148486790051efe25ec98b89891296250e0a589da8997015402d84f70a4214ac4a18ac909962b7a204c2b50b3610224f1c521219e3dfc9878ac71a2e2b5238ac3f90b321c524efc521219d19f602d90e500a91166564859b173d10ae27484bc881343dc33e4185830a147a1acc59b0fe5025e33783bb233d016e041842b132613a4328805b12920d1404b89790cba0e840a5910f0fa61d4c18e81ef12d1025e041842b1326016c4a483450ca201543f3831b130d016e215865109d2015422c84fb0836020c4c981610a4a025c1ac89790cba0cec1d0814b0cf21ab43e987d507ee1d4c3d38ff1063a0c642048445089216e4257847100b5276e32e83450726423c3f287eb0fe21d4c3d88775063a130c10983ce87ff15cc1ff471589da1c524d6c6510e011166215899d09da020c4c9911f130e099c22c897892a71144205848f01ca11da3c6c3c10d7d10ae02a842b0f1a0cd409f91948f1b015409f867100aa497498e92ef0f1a13ec4ec8093032a1a840d092b522991e3632884e900aa13ec049817f02a643a4586865d0d5a19e41fb87d5088a1e2c8358f3b091a12947218baa885710ac02a878d066a0cec1a288cf027e45fa467c4e915c22b0c88f87e715951e3602a813f0ca2) (ReplayFast.packedGroup 6 0x1484960802921ca1b4486784f70bae05fa047cb13011e296c1cd8a4c811f0e641cf8a4e810b1abc05784550a3d00a601b84f7027e43a48c78a2b21ca148486792c10d9a451c8a181a50a3a1b1401480d7008e01140688085089212b430181fd19350216895858706120fec2df4029806e04fc8c78521034a1474362819309ee05fc0a78151266628ac87290cf25821b44366914722863b7409680290c9e0c240e6914b0a86152c1f892df03d6080492e8a5104ea12b42408d5d06f637c42b185c71bb2021496588c6810b0fac6f28643010a222c3f140859e123a7c78c83790b020a7c0e44029a1ca13dc09f817f02a214840d28edd02fa05846f28da11be237dc63a812505fa00a409a8db10e0608943919012806f2bf40978521034a064c0c88afd025e06848a187c7011e439429090cf08760214860841b228e4b043668ea90da213dc0b081a51dba036457d8a511be205dc42680371bd237941ba897e806f3c547798f190aba00dc7f987050efa0ff402a85e71369213698b8dea82ef3b740c78517109a214c1e28de51bd605dc1898dad1b8d214e0c7885510a63fd2580c59d134125660a887ca8f8f2bf409781a115fa04bc8a1914725821b3475484f70a4200ec08a8e23013a436c6ae8019003605440318ffb219e1f1c5808df70be6434417e82f30a2e146c27186b50d66427c245857124a20a144ac85c71e1a3be478b8375147d2c0625d8dec95ff0f1435a84e295fb04fc6d04afb827e148490990e5219e4b0436883c094a34dc46d2437b9db23bd478a837b1d411f1e21d840088ff1584949412d8b2a04b4290815108fe1f1a4a7cb4b14a20e9c5a2437b86f60a741898b428baf053c1e0447f829a2ab222ac5d708fe1152298c53116010ee61dc907c8a63253c366894f0a622c142908ffc8a632bf44a7920315f61944041879b0f222c0c2878f9f0a62134c35e85f50bfe1e0c57f4b03929e3e7c297494f96062c147bc894e96073ce45814f9f894e253a39bc5c10b7e199c39b4f979f3e3e5c7c686091f1d3e7e7c88f990c2a3e7a820c1090375054e0a9836121c2432c97284d3268d1d3611082151ca118b631691508007000c39c825d0002001c8204003a0361d34001424382f200f4121810d10e945a62b09260837b066c0de85dd02864d4c98381a7016a48b28b2c6d7240544561db818f22d2069488a915b82864d4a62dcc5b1c4a3b1a1e8c39307360f428acc36703be45ec126515580da07fa8a8c5a70d3a4b128a6c2b307360f4a83fd2e5226e3cfc067907ea28f1b24960514389ee30428a0c14f226f04fc896c369211142760a4834102d519d632a85690d1d0f1633a909d078a380a890c5892051172e25a84b70a26145495842a38b960a8a88fc4f70a613fde2a385c084033fdc100806b09c540d631a9034a22f0054006809ca21f005400680988de700b4379807aa21b02ac29b873d81d21bfc39e41f183e2001412d510b86724792884c6d723b93dee7658f7b08ed42fe26f84d1217d43fe2f382b30dd543de02e9220a0a7127482940f382a203cc0dd50db830246840be4945929a01544a24ff3824a04d2048c361012103362bb90348123024c7f9814d21b6054404892ef019902460498ff302a613ec04840cd819a4b9286dc2c3039a074406a82828de71bcc0ed50d7831a3f02869c13d055e2c02866c2b11d3d06de0c6814b074e06da862c0b504d906163508184838748cc92a81590385430e2909212a16b063c5ac50af843e498284bc057052a07c2836c0610462027a72fce5f1ce2084c72745dd831e06fa134c5dd04d1419e2919192a0bb0f0c02d431f873e425a175c66f0d890786175831f004a0784127505381ee4c242868511090a137c0dd504b8ad2170a824c6a10d7940461c08fde927b0e6449e500b8a42436a7bccb0315fa19447bc90c115f53cf625391169e7713d48a34b2196420c1a11ac061046a07fa79cc6070d9244dc57e415d82ba0cb22d8c5b10b5642a276ec19526493b2e27391e29c47041c99349d989f627622efc5df1c45390e2ca923e90db0fcc436441d82921072708c6c7228505a627581688e3302d438c42ab82960abc0f780e5036a0aac38b4d8981ca25b26bfcaa707a2141c8e2876c9a2f16dc34a4b97866e0f52348c3530d211f860728b968d23199c182868f0d2215bc26a84f9065e1f848624cd18b6a111a603c01b00420fcc07e848497a3051c0da4b9b9eca108c7b844538932114a5cbc3a303692e461a7825296df0ea45b54b59896a46e2590d1b706052c6e31b8edc96270e743f14ae38b72110a56fc4dd00dd055e09d815695bb127c85745a98b52111a56ac34906822b02566ccd11d0a082c765408d86ca0232556c4db02a2430a551d0a7211528ae0a6813902fd27f605f89fc8cd319a435f4a1f832a4ad20a0c1411c1d286619d834713e905060a08df894270154574419d82720672048c365012128160a583a103690cce0e981cf066527f608d812101b6123423b47e387421f8a4fdc0551425204e108927087930ad42cd8812878b0f141e48de893bf38ec35b8e20939f034479e4675a13a3842265c1d303a20e22216c3a3212d06be09f931c80b706bc004852500b6015450584f70ca213a48608bb109962efc2cc842d16ea052c32e86750fa61e9c2058bbb093a3042216cbbf0b32))) (q (q (ReplayFast.packedGroup 6 0xde470045859daa3b342398d7a86db053c3dc415f82be16c4369813f06da0dcc0118555061a0bb40d0817d06060c1c2c2868307d11b4e18b815f82be034c40845b182be4b44401415fa126034c3de88d281a720b427a87ab1036034c0f5883d02be198c524415f907611440af884525ee4bfc3f2415f8ff20e740c68b05028a0e4c009801b0da6057c2d884a7107220bc04f848f10922a9c1138cd4907b0074416c0d310861eac40d92d11152052c0c6839d07262a9c19b8873035e208a3d5c0d30f56424c421481b90ba034c00e882c8f57053c97d467782b61ee20afc4a12399034e0f585230d36034c051818d0e26424c3d5845111d9034e331881b01a607ac42e86c909ea198c1a991a50d2a193c2c9908f0fe21dd40af885f2102215c33b885882bf0b2c42540d382c2008c00d815f01a621741c98aa5067222a240dc81b212620f242dc82525ee206241ed12f1151206e19c9093072613ac49e876d0ede41ac85b908f221612ec1f88f8b11da1b1c902890083d723dc0f5909311f107ae440883d03d6232c1a3881b10b62c4c45b912f11562292589c8f7161f1a84290819516b12c1633380d2903707ac02d881a88cf1a942334acd8cc6458485286c7246d2a86432916114910b9e3f3865105cd2206440926b103507ae47b8927159a23e455088a50cba008c2aa82ed160a20f41a0934d159a15542a186571542008c176801316420c241af81eb24ba206a582c55506c204fc5904aa191ee0ed455040d389ea034a581c0ff1ff52bf63658afb876e0f92566c6d511ed29f61da83e48f7b0db497847818bd64d52374c40b07f21ef2371c4e70e7a3b2a266c5210a5d10a6247840b07f21b8c3d384cd0f161e043cb8428838f071c2c186e894870ce419d89e492bb4ce430f4481890205ba423c2091dfd16c6333835b108d0d5e1da866f06ae1b2c2d886be92af41840b14455877a11524aac9cf2475249e29084c8908f13d43698d168fbb249c53e89568baf1f742eb8b31229225522ebc7dd16561f7442381630bce2b3457d8a4320a62cb424885310bee0acc4ae861f0f8a41ac97b85d716292bee56687dd0bce181c2f7884700b62ccc3648e46959b1f744aa495d8922036c37585308fbb257442390c10c0e17bc4ab81630fba2ab615985308fbb179c30387dc92bb459c860895c908f211c54fc4f30da241ba53ec05512bd211e36a8b3321b2290c02a8b2a885310a4038884694cb073c0e6824c8cef139c1fc848f081619da528c3f91c25293e6e882231b5d29366568c9f040e322a443c12f110d292600d802302be034a2d8c66309f216c434a4a419d66087c74d4a2b8e9a32824fec077220927de9478e250a2a45f24ecc04b080105ee82d81b682eb05ec0ba84e292ff07f494581fb0a96002c0e0497b87f2332a39ed06302d9097e0ca92cf035102ae05582a508e61cf412f49459c9639043398e0e915b400c89248ab89d2194449e90090efd222e6e38db1041631d20d1d157013600ec0d147038e063b2a429d0bd0a3a458a426c7c309c50cc63378330909306341c981b0908f102c22889fd1fd51f8e33190dc8f8f0cec49e47b99ff6006c01080fe8efb30a4613830f182d1d3e61586a518651c162288f7a8e071e6c3c887828d67198c8af4167a0ee059a357c4ed0ca2477a1e9c39707a50f464bd83d116e62e2c8178b0e8c7f01f40d045d7877a1772240d0b70f710f461e88b8f090229944bd8b8b031e22ac45685d689030f445c7897b09022de434d8525031a18fc4fb80a30e262e2c3d5852109ea14ac24e91fa8c7f49ac58745d78a4213d4295861d034d0f461e889f7003a2e2a1e8c48116f20d1c328908f0fe21dd42408b7907a22d22240cb8b12f614848028b810daa2e3c2408a6509921b445b9920d0ca22e145c4808308a24bfc3cd44f786c613e433191ab0d2a195432985b11edd12064bd83b7115622b422ac9cf089904de27c912280fb13f406580d108aa01f454f8137029a422222ad14b03050fee0e981cf06510fae0cd86a1077a0e3a0f8c5830b9a0a840f841d583aa394c10c8acc83ab07541128acc805b00b463440b383fa4a3c059437b8ad217b21b2d1510c7d0b2e1c9914c8273053409c912c84030d9c52041c987262c7209ac5f714a5007600e9143026a045c9724177829e3fea09ac01d22864b043688521219e439409f908303420b2c800412d829e06ea092c2b312d9044e42f8009121503665a080091491007609f801d0341023657b8009147102165df8a7d005301545e6401d827e4b0436684f7228600744ec919b02a205fc08a8e2300c6420c25685170a36122c3598958803f2514492401da582450c3668029027e451c00e90c1263a045406a817d066a007c4278b41027a2cdc4d68b30803f4b0400e80d50da2058a00ec4f72582450c29086cd0da200a400e813f21ca433c8a3801f06ca3dfc98a808d0226053406c8024803f04fc290801f0e9e3cfc8419213032202144a2884710920092042c2b5136a002449c401f827e058c79f908310a6263c02a8996803b032c067801d1efe1d3c0b1401d815a032c0c98021003e0074006813f095a04b47f486af010a2ab40929332825b04fc26f90e9024b4c5488b40298a4200a497290cf21ca04fc16581a481b315541768b20806f24bc02a898e805304fc0d08037027e) (ReplayFast.packedGroup 6 0x1e9e96b80228f2b4b6401147878d42258a1e4c5db1f790d161a283c88dd7124437546ad89d21ab23b2cc0700451d0e2b38b0903b51b5e73882191c9d086e44586d7043636ba36bc211041e293210dc21b1b911b4e36986d7155e08a41138ca28daf1b4c64f8e9b04563aca369c6d30dae08441098cba8daf1b4c65682191dfd1b4e1078217042a32ca34cc6d30d32397c10782171cc91b4e3698a410436088c75146d39c9e39341148e548d33081c1068846838307440068021016a070233bc56124c518366fa86770c1a184471e46779be618246f8463d9a16347c1538ce68be3393473382a71ad5039e02b80c101ce1bf437a45098a1237541488dc48a130a5c1468dde88f3372c6f482971c3510a67248d6708e638ea0f5c6511531057e86384e12149034e1d780f72435008e01181eb0852034a011cb0f02be11e401186d1117d11e623c815f83d6034c02d815e88f3008c45f84792016057a23cc0d3004611e401188bf096313cc8374479918219c44598355240d07ae0698479004612c441984f1117e07ac0c785210a1222bc1a390bd113a197483d91d48a1307ac01184b121b222fa258c47903d6034c587884309620ecc454865d06824d340f584b10342438c1d790bb0aa2152c8cf90510c0912c658781eb01a611e442188d3068e12c4454865d02921f9c3e98753077a473c16c8319073e225a258d07503d511e60f591110046007445f44278cba05243d341eb90ba008c587885081a707ac84980d283d7109c069802303d622fc25883bb112e2174454814b01ca418446986a10cc623b422887e10e2e1e5c23c89010d8e4574246848f239a238a258c023117e034c33185510a961acc8cf86c70c09109e0698023084e424c45f4427959a034a1bac6630d8e41221b6c4f908910d661cf909a82bf008c40541138b3a1d0a07fc6630d8e4582069c023118620ac483902f1111008e01180d3120e03fc0698023022614842a8854311e217b4368890b0bce0fc48e8887b11d103fe089802301a61b5c864882a804703fc0af81130d9e0dcc011855505da1544010826d0b61057e07f81130d9e0dcc2a88021076a09b47138de306ee387a07fc15f085203fa0afc11301fe034c02a86d10aaa150c32b852123a20d544a28e4106be1a6207fc15f01fe1fec8a4885c82bf03fc0898021003648a4167815e84970edc2ee40ff822603fc86c80d3049503fe42e81130042006c1b683b70bba0d641af83e1059203fa1acc0d30a86152c2df8113076e42b42138373004615541d982ed07860fc4009801b0a12026490c84b1202a0d647d68f4106ea3e321acc69906b221b2284c1130d620edc1b980230aaa0ecc1768551004209b408992f910fe3b6a213c11309aa42b21b6c11306da0d84978424b90b2217c2a885550a86195c2f686510ec9044e12584270a12044c06985f10c7a44bc42e463da5c219dc3fd45f180aa23b497088188497109c08980d3049622a497088028497109c28481130496034c2f887c70eda41ac42d92e125ee23b22f8c82525c22402213c5f10a12044c31e842711da44bc02a885c8c7b18f408945f18a12044c12585f10c7b459c96988228be3109c4548a191155109e86083f100260fcc00d84f30be21284213450981a6241c0698113218220aa276c85d0853015447641138226034c48385550a86044c06984290db2195c1aa88791f9d044e12580d30226007441c88e909e202c4328908f10ae1fac89787b10efe228a089c0d30852092c0f5840b09da18f408984930a12016c2cc911910b1142629188610a1223c2358c5510a8617b231ec521031e42d431e87870d621b4c29747878a42063c7ea84d518221b4e08581a689db1484010801b09da42d407f863d9ff6177426a86b120dd13b600e80d30c7910a612580d308524524276801d0c7b1fe441580b10ff513b63668021003641bc26a8b02885310a4471447b8ca220aa23bc65111e110a647680d303d6208c2a5854308f6170c43989070b3e123c276840b08521e5488390ee8853241c2cf848f08a2102c23b80db00aa21747fd8e411c6618f4214447b859a0dcc2a8802104da221406a8aa88853241c2768523028a056c454865d0851109e04c84448497204423d80d311a61b4c43588d903d61ea436688d525c21eac2cd88c7113e13b4205849304961f6c3c392cb084d1ea643588d907e2004c2a5854300361ea49048835118e170c04f92cb0b3e01dc66547ab8aa2152c30288528da71b4c46c447b902211ec0d788348f53232488f9209091a129c463930b11a911ee40880d303d60fc423d88d523e2231c46988c9094e23641f885550a86123c96586570ca23ed223dc3730aa20084136881101a6236427887b90f7a227c3d48149111a236444f865d0c0e07ac2a8854b0036080c302847a8f53181c06987aa88f717dc303852306aa231c7778ed10816124c14f87a908f50eb60c683ac8f7b034c46c8811225e1b4a3dcc6071022034c46c8599118e1eae97088d28da7016c42a45f187e20fcc27984a115c50dae27c836b1645034e06983e5a126208a0afc3b701fe1772069c0d30d96057c1b192dc82bf15441b9802104da0d8c2a885430be2198c365815f2126155401183e915fa0f9416783b5259a21fc52484f9248612a47768f8f06f23d0a069d09301a6234a2d8ce1f1bc6)) (q (ReplayFast.packedGroup 6 0x46ca423c0b5108d251e4a3891d00ee266a4acd2c10962028204ec09d014213f44ac41f18e6a07c2201c41b08052c8601c8b2085df091417782d4818f031c8fa92609643406c26240c78062031a135c27104d501ee956807a962b18ec22084b28a7740f429d927e81d300cc2308b270191015e05387fd00ae03a2589c587048244724cac50d132905e60bc81a08967046425949fb93f626f2584cb7716aa07bc56b484986ea17f42fd86a121324c143c088488cdb19b456b8bc905622d52415c82b0dcd2c160fd911a9607273c95b4afda4b62f4c24a8bdc93f727ec50d4a1394262bd2571cb8300aa2e32566c0a1198e247c4ce80771291253e4b380e5134520ee0c6894e805300a45df46a98d52248a147c28d051e0a4441d40b98baa177c05c826c957b194499d4ab1a5ee47240514aaf8bbe40aa421c84317792aae50e89c100aa289a554cb3d0bce2cd2553cb9900b629a252ec6511731293e5e685e7178129362f38a90948319740a48a40948724a4159893894830e7c18c4a198ede11d241dcfa5107636422e1c5c30c8127e67788f6493c725a4157894893972aac3ab42e382b6066417147978cba0cec24345f3874e17cc30247178f2e1c5a42bc49121fd0d963638364824b04944cb484b8786215a25bc3df096d1eae015884a8d471a8c3d549c98abe42ba4bfc5fd0bf617fc011855883c348e40f041bd899606f227bc6cb09ed0d9642d83648fc71b1c3f1442789e2109a4b1c1cf12fd075603881d48d5f123c3574961801224323cbc7971289254e5b48be317d2254c5ed495d8bee439a4a2c4511289253e1ce81b090930a2c14381e904c2098c424494b81e23f9a17bc1df05ed2516247913892834264100490f8bfe4b1247cc66706a61a4a47bc3d116ca07bc57948cb96be2e0c0f78ae88e171214011466589de1c2a071c34f01c5198633286610f011c16205848f0e0922fe0f78c291c4a3a6a45bca6b07f229b21e9c76d07a5163e271858f22a922be0fb824c915313ac38547998b3a47a223ac39f055e2e5a092c12513690cce205848f08e90cb61598b5085c70ccc1a7832d05c6094a360c6c10d3e4312010c3f50041026e00c81cf002207343cc824d059a026a44dc549113522960f78ea6914742a48be489f8566258244ed04d0a3a42f244dc54f0c0922661cf8b64912f0e6c5b241138926044a1e6c76d079922468859077063d1c2e19c870b221520f615985e71079223e24885f712ba0f3a446c33b063d222e4ef8e369113185c71948818cc6495c96142e385c606aa34ec60f1e1919a634e866884d309a48be487b814232fa43cc6630d8921ce86384e122c121b61068c9e80f301e41c1486b80aa28e2089c4ef00ee044a433c2830279218621086f288c7118c3de485f8a220e422dfc3f50b7d217628685110179216e1f983f50906008a055c5cd015516fe1f985bf00451e9e00a800d094a027a2dfc49f090911be24a83f908dd0fbe26d84d906590f762288da2874f14f489d4313861e37ea177c035027906062b785be82bb05745278dc882bb057470482091b75057610682171b6505360c0814d0c9100d601a82c3057a0bbc9608948806b00d4177412b82560ca20a9c7d9012e0b84095c58b02b900d61ee803505860af479f815325ca432c09f90bf267e09ec998918b0606192400b812b22060272177c2c3057a243c15e82c312920b144a580350daa2534368847d096224fc2e29337068238220aec1fd03fe19bc0ae41d785e2068201ac3df07b2389c70f82bd05860d341e1885b15621e9c51683a715660fbc9478dd70626380417882ef1b52370c01a903903ad1e9e43387a72229216e49f83a5075624948b9894090b30d841af80a08f570ba432647a9825e1ea2047c08f0f5621641d283ab14d121665b78a5c90af21444e48856905f20bc5218b1090af0d0c19b89f890ab13e433186c72265066e1de819a90a321444e589c913a521464288abd06822b6a428c33913922b12425c55f044a3402394c0a90416096a013c0270e5121260e8901125650c8e19184e2908f0194816484589d213ac513469d8d3a1a7c8459224907320e465048438bce2f22079c0f3226100861f980230f2a00842ff848a801f003c04e483da4921aaa41cc8391d7d20ee8c38ec09073089472844578bce115c97b483586e64032419c43b226920be1a38a4313a920b63528c608ffb084c3fe46e184261b843fe482b802a3f7a412c5650b49206e118928690271a945f947db852249d23a2c7db052e08443a248118a2e142c0d3480b841e0c3c55e48038c6e17b23fec581212d1fee02092bc8ff3145c28581a48fb70a5c40944b58b0e12d225bc68913c512d625b84b50ad246b2314c6290e5f173c30246ff899e147a074c72f0dfe03a207ec1e90511008600d802101f9139e27390d48d77137435d84828f7b349c3de8d288f8f116c1e047bd88be3492388c41b0e210e1601581d684b7173415092712042096a1c1c38507051ee64b482b31361066e0cd8b288f4f008c3dc87a7093e1ff23d3c7a70f71020e32880828f73224444b889900461ee444d8521261e3f1c44747b9a126225a3d8c811104a0acc3fe42a5854a44323d5c08f129d11fe018847e8e8700e43a147a989e24272016c07100591d9601f906c847708ec94f40bb87ea1d9203cc0bb00f1) (ReplayFast.packedGroup 6 0x7a0bdc17b24ba03540668205058a0d840eb82fb05fe47f414180d38bd217ac16280d5190a034c3ca86cf15461aec803811b0f4e09b20bdc363019a0b141a68361031a0cd4367817b127608144b689b30a4244248b28959135e040441c80e518e505ee36783e7072e05ec102892b121a24a432e81ef07e61d4c3e9892482f72f8c02a865d12ce26944a1852122121d644a7817a836f0bec145418d81a6262c1ec892c819b0d8c06690d9031a0d7c57a80cd1e7e06340db8909121648ec4da41b7819a06340db89b30586489a0dbc0cd06be06341d980d307b60f7c2ee81b701aa497417d91f2836f262c4be896d12c60e920c6c0cd21b203340c6803501a606dc1af8949031b033486c80cd01a6063416181b781aa497417d91f3049506361e1818d0fe6269a0c6c0cd01a63cfc4c3869b066a19442cb87d51fe241ac8c486a7025e179c0d08819102e033c3e190ac819b0d341b080d3066a0d7c22c84c10586035492e82fb23fa0a0c066818d1719033609780d5050647ac0c680cd153106362ea84c2819b087406a884515ea2eb40668bd90dc62f82066c69b15ea2f84066818d0e0e05b40388b89023506360c685250206419c3d681b717ce113c83c421d93a628a451390c10b8a286c510918d0b3a12541fc842f1e3e087473f44c188b226d41af8459129a0d8422c89b306be2a7c42c88390b8a46344d489a115fa25ea22cc45924ba0bec8fe82c301aa0a0c2ea85e3025e034c26084c38a42369a260cddd071d11661af80d3066a11641e884c1145e296c34d859b0ca2130c3ea906b1a7e2982260cbdd08b31164260835f066a1c5454b8a39151e19443808a9f150d1c5634d865d066a19443f387d520d61a9c2f389328983116432e83350e361f9a22cc0d3125a034c1ecc05513050e3e53887a317590ac610284588117022c08d812109324ae2135c2b112d1034e493826b071e008c0698822876313ac260426b97d20ec41b1834d04d50ac615889b084d70d7c1d783d90a1e0d7c059871504d60f9a38ac6cf17ca24dc02a8ae316be1c545ef43d99bc2438a1d7ca13146d0e3e79f90b909be136c26a90bb075e132c0de884d019e0682135c3d9032a1a84975838f03ae098c1354be981aa075c9754be595ea2fac54c8b8d16ce1c561d581ef0e2a0eac0f790cc97c724ac5eec05512e929f663c8c830d4a31fa2cfc34d14f911662cf8458801f005c0074925927624ac492833f0fcd2f5e94d814c970b195418540f3829e03ca5bcc4a902412cce0e990f2886b19fc21a4b019c1e38041878dd68a1314248504afda66e2c024c2c6091e511ed60e98545039a155c32b8304861315241d38e44860f0c244c283068e2b0f7c76346739a9e34ac3398d56874b0ac41d28fe082bf057c5c283ea8b0308342c043f386822de2118c3430f69041e57e8b32820b0194082403f846200fa068c115020e0fcc06880cb05d9053638a814c804f086401346a38d4645ec349497f83fe0ca235cd05d12b51a7e1b38655236908be2ce8077045d0f8e27783e28043460c363866306ce00845c785b70f1a19548c086690d721a7a010c5b70041054e1dd815284d31b1c920826881370b447804021869e19bc36382012102026c8c086530caa00844bf869f22f92e5e4bf8374971f1b1c1004b8b801224da591cd2116463cd25bdc1ef1d491f5e3b087d70d1d15e619e8578964711947914adb841a32a234fc69f16450cae32887e70656488a518d32f24e603120d1cefd1eba185c7ad401980c2027a005c18f0016006c0d1400b831e068c241800b0032017417647b582c21ed419e8b7a8f0b2b6c02d8a30822716743c28112957b2af487c4b89a5161eca371c0770dc500de01b8996970b444c90d4b8182961b725bcc65d225120f621690570fc106c60a382b3074620f428381b096e7281c00489ba96df28fc0048b1c8a071e2c835850292c325844914b6993ca00244db4b59938600245144323864a0c8a41dc14710752d2e312885a96931ed44284b458a423f5426a852a8eb714843ad852a96870e8c7ee4839934201dc49146a98d5224323d5c02b044a109494c87aa8e1720e4385436d86da12a25a0c4d109ba495a59bc10721ed2cce5eb8bdf091e2f921c1c6b907051c2e7c68cc308463e0a1f9c3f307ea1c2a35dc5d503a2427c824900c890700548e3441589061aec20a91b2846708cc2b787378e6e4a92152c47305491cde2c4928100da1cda56fc4e115bd19de33b805325311f2e02f87ca96632d4c0f78b748e6f01ac39b4a2ba45e28aa596c3010d1d2cae2c5928f03fe00544328fde964f218c9174a2b9dce3f7a150cebd1dc20a847c8474d85a2035416a45a18b4228ac75545a18b42082c3a68e6c8b4332341048cb687930f242d08f51041239da41cc839164d2ca6329897e964f3e142128cc09073107c2108cc48b430f2410b820d1cd916062c0855f0b42487c93046c38d8620e2360cfe30d8109a61ba82688d871b0c106821919191b0e73b8cc504163afa325cb2726de1b0c2698e2487933afc72882231d550e1e2ed8ff908a609b2006c015001a027a1c1c38307910bb63e18ffa820b02d40dc8104849b09342c5827881930e1c32582ec807f00fc95740c58f7e0cba000c0c500020322593c4d90a2a1af234fc6a10d3e42a491281f707812c8e26884d30b22))))) (q (q (q (ReplayFast.packedGroup 6 0x33458c8393155217bc3a58f0e829b05340aac0f3167e0554523809b033a058a0aac155025e256c80180f313c2220c4428b030332056c8e08b0c82ab256c4418885032e055445681a0832f256c80180f313c2220c4428fd503320e5c32889cf004a055c0cb8b0d05b205241a0865d20663f62079c95b1106221409f81a101e62cd40be807d01a22cfc02a8a46833b0674523805516690676441888512aa256a066c19d148e2cd402a80cd167d0676441888508aa256a066c16112ae026e4f0809b04ce2c640d683c31106221499a80b1058a0d0c59f813d00421d2a04dc9e1161a0ce446689e104ce2c340d683c3033a0b4409e8b0d01361b1c16683750bfa14c486981fd1149026e09e83a10672051c59e809b21ea1dbc85b80cd165e13e455485ef03c506765238163033a0b460048b3e833b291c0b189e1067241c458c888306ce0804168819d1bcd0b4644182010e96058a100c6c704020dd434f8b28859f0d9c2d991ae858b0e4c41d42bd92b6058c4418885139e0af4226815502b61f0c0dc88ad161a06844ca8fef067204bc8fc8b3f02c60b141de826905a10af60c790030332410458181a0829b1b2c1b182bd13c2256c2cf83e905922c34298813d067a07bc0a68eb900ee42544fb42bda0c20d8c15e42cd859a0b3c4ad42cd910622148c189e1028e0ab40b1895b059a04f4298834307460f5499a876b1632040c35087e1121e2cea162c367055a220c442914113c20b147088b8f01fe0e5c327867d16310b161e18883110a0b4c89789cf161a113455485ef06720ef47a983931631067615683c3058a27842758147266a2c641338b0d07420f543b790b702d604bc169819d16690b161e181af05a5026e1e18b3d11062214427809b13c204fc27e82c50c7e0b5a162c13d1df60e4c58c8267161a22fc298409b81362cd20f1cb3d06c60d9c1a98163027a213c58682d1186214c47128b7a81370f0c441888503c613e43dd8b3d155217bc427809a83c704f459783f900ee078c3638b3d155217bc427859d092a32f41628f01162a3daa0f1c7d71ec906761338b0d07420ce40a3836703c62cbc0ce83f90f4a1dd41ea82ad13f21b1c3a541e386ce40740f18b3b167a20f4298419d86ce2cbc27383f90c9e2e3c1858aa90bde10147b140f385ee0d841b48163167e03cc35c8a4681e70d445868369167e19741b08163066a220c442817701e606741738b1885ef273c4ad42c588360fe47d98761009a44d44ec830b19a60d9c8df42c386ce1a8a079c18f027e03cc8b681a082bf0ef40af42bd89fa0c5c09f8bd72195034e15680d302b109ae5ca8f0514f508760e891d883e7336c1058ed283ab07547928f2d0c163cba0eac1d50c2a183c79841d5930a3c9a0acd2e30c2618647e440d38c22186c7e2408b83aa31ea00fcc6d1a1208946a7400f803e003c16192890115033627785788123162c93492870235022e007801f01160edc4ed408b801e0b0c00f808b0d960fa2045c00f0586007c1f486d1011500d601a8ace8117034c045800f0586007c1f083e90d6a1adc1da8159019a0e5c92e80d5190a13fc4e7813b043a07cc048421d84d62a5454d8a5915122a442fb86e88123292415e408b801e0b0c00f83e107d21adc1da8159019a497406a80910116025417b811a81170354642808b072e04ec10e826b153627145338a5914762a5419e8f0284d72d9c5138beb175a2f845f3814721ad056600782c3003e0fa436880cd001e0b0c00f83e124ba04bc1da80d304d605640f9c1df03e505660978158857b03c408d924d02e6018c87d848a84d703540ac81df012a47cc08d415982b227048e08a62843b041c4a5415980aa05ec5558ad523f1041e011849910b5034e935800e819b003c161821c806b2ebc5d087991749003e0078035003e11f201ac035001e0ecc49b4035819a0584411881f006a26cc00783b520c21b2c1ab898712d249144ce83a91292028466440cd806a034c4d94035801e0ecc066400f801e041c36a897d02b2007c00787d1020e0f4400f87d10daa1b4425880350af60d242cd912682b3003c083801d1225041e00790d9020d04ce23788871d95041e00786d502661aa400f87d10daa1b442588035067a15ec2e2801f020e3dc44d09337133d04ce00e800e826304cc09886de829b3ae49428cbe81a7247c411881f20fd003e4bc800f003e1b2c57d8937029a418400f86cb15f6034c0ac8107133905664b4881f10461b2c33184f906d613dc4fb8949020226ac19e81ef01ca35e20a6d0610d96034c48f4107803e00d42bd833d00ee21ea069c01f09fa4b9409f83e904f6053201ac01f006a0fa2007c9b3003e1ed400780cd076e034c8568f3f0bba0f8490a84d509b6137c0ac82bd006a389404c8e4301f212bc99585c5020e0b147588f67043232e2007c01f25ca04fc865933f001e0fa43679351069a26cc13581df1efe07ce18481f284d705ec94283af04d60cfc74d8f0111ee179c465400f803e0af413d814d0c9213ec007434d850244fa17ccaaf04d907ce13c85bd0eee07ca162c349067e27d2125ce911ee2088466d421d803e0be20c6c1ef07563ab20c1c4d109be060a0bdcae314c503364678936803f007c06680d3858a48a200fc01f019a05ec1af82c524ba03541b081d705f60bfc8fe80d310cd007e1b1817b06be) (q (ReplayFast.packedGroup 6 0x1a840ca83d907a20f6c1eb88fd077a0fac0cd81c304aa098c16c82e907c2198c1ef86c511ee19b42fa831513960aa21f0cbab0db221ca1efc09b03be19c417e836706563d6c7378ead04e2160469143db91322f221ecc3d71792099c5d58393266a2a5c1df88971e963e041a986d887af26c45e4833907a2099c5d583930d360d0c579809b11fa003c3ce8a970bc61fbc05143c3a4d626c21dbc05517bd01f6972836900f9053688590b7029906062c4818083e31cb40f843b5805601ea066c5db0561003e00780cc8767003c456421d801e087207cc00f01f1008600780208587003c16143a9801e28c21d2c00f08290e0e007923c818b003c06242ed801e0bb21b5c00f11450d8e007884886c3003c4a042e3801e0b8a1afc00f0cc10d5e007866886ab003c3c041ab801e06aa078c00f01e10d3600787c280fb003c03e4349801e1f8a19fc00f0c590cae0079158837b003c0de41e1801e078218cc00f22490c5e007878683eb003c0fa430b801e456a184c00f0f7d0bf6007917a833f003c0cf42f7801e113216bc00f0c390b4e007887c85a3003c84c42cd801e169a164c00f213d0af60078ff48563003c2ac4025801e0092099c78b1fe204ca147c86b15d50a264e68a1b0b3a274a055ce5d1ae23a340558e84850f0ac45d0859d175d0a165b283d111ee2a5c1d58ec28497092c1428223044a32fa142d0eb1ce509a620d85c0816f003c26d8065033e02dc01241f7865207dc09542519fc6198c36c4247801e1f0c7ea41e58b1618a20f1c02b041619da0e5c423004d072611b8736822f1a8450f4109820e042408b875a836f321404d419d850a026a0cbc00f0406005403382ec81ef3b9c04d40d581aa026a05dc53d2469008e00781d12385006e6538eb704423962009d25d0135003e00980230036003c906819c8027003c2a180130aaa195c725400f8036008c00780bb09362d2a05dc6b1001f006c0098023036e003c1aa92e1092e02ec42d86b71689003e0078013036e006c2aa85430cae008c2f280f7032e239447485e70ca22c3c7d083931165065e00d81b701ee2c3c00783f103920e4c0cb85e707f23e1a0cbc5550026150c32b83f1032e131a0e4c01311823f1c46140f78a86006c01185e5001e1554009865701ee23c447788db0b323e6c1c98b0f116906de00d809b001e155400985430cae008c1f8849b10b618ac2f281c9072606dc0f181cb103240bc45a41e3902a40bc45941cb87f238ba0e4c0230036126c42d862b013606dc2a1801b004617942aa80130cae0fc47c98f9b1f12107c46d845f1f4106de011801b0936216c290819d01aa28ac807419d802611ea007c163001e004c32888d8801f003c0b188c8801f150c2a8819d0bda006c2aa80130cae008c1f8800f11aa06dc2f392e11fca17943d88595048e3cca007c5430aa217b400d85550026195c007887f0da23f420dbc01311b2231c7e388d4833b006c206802281ef004c23b401b9046004c483802307ea006c47680f7214616fc4718fc71201065e00986511215041e0c7916a8037004c2768906802706740cb83f10aa2150c00988e3120223b41fc85ed0bce38b2009c01b07ca008c00983f509f2454c08687e88037150c0cb85510bda0f9404d80d525ca0f9404d80d5050e06dc0e481cb078a041c0cb80230026152c2a1801b08ba07fc2e0809f1eea1b4c3068876820f065c1f280230a9613e424c92db020e0e1c33186b71541072e0b1819711aa179c46441b787ca026c06a81b7034107261f2809b01aa06841458df31c3207241e582fb1c1507260b188d3033b0f94011849d2045065e3ca83e482d70a1c04d4163801e026a0afc289013505561d08d7e829b1dbc1ac40f3894a334206cc1e5170902be28681a88137026c0798163015e1b34364814d003a2da406c815502be292c1338b6f155a0b120afc5d700123f1c5224155803a20bc0aa80090339055600e882f0bae2da427785211496478499a8155032a0694097816b0e123fc47658b38829b0074290815f031e44bc2eb81a5105e04bc0a68b1d162207241cc866513c905368c491f90f3e2c1c09ec7eb01bd02be04d8521015e063c83784cd034e069426a80430376042c8b640af829a03cc0b1809b015e065c5258347027a067651e865d23f20b9c097842b147d04f63288865147e0e4c34d80df157a3d647d387f1069e0bf43ba813d07ae39e2057c0f302c6072c079814d0136065c0578b1d00b22c5a057c09b0fba1a840ca852120de13349178c1509a61bfc05790490bb209420cbd0b1013505562908f3b16dd053607981630136053400e85211e762da20a6c01d0a42057c44e89d713aa3cec4f2882f115503ce04d90d90daa007407989b713ca01544ee40f381361b442cf86d501e60cd41f4814d06820d2409e82c912a10536588833d027a0b244af40f381361b4425885d70daa03cc4e38b3881e7026c368859f21b203cc51e8055161503ce04d865101e61b4483784d3099e14840a4865d1fb247e419587d3025e1d4c0d2851b0a3a1af435f8383072e0fcc18c853103de0de409e835f1dbd03ce04d85210992436436a8b1d147e015458b40cd939e400c0ad81572261026e0cb80f313c205340b1809b148e055415e80cd16320e4c89786c70a6209a4772828f1e25065e079814d02c6026c52389e1057a) (ReplayFast.packedGroup 6 0x5646318213257608a40c08c5e8427147c0e38c0904ee30c43fc82fb188e314c1e582f5007e136426d832f03be058c18084cf0d2616ac890881b180a2fd414d82271569071e3fc82fb05ea00fc186851f03d20c0420d8213038e302a109cc33185a30ac6138c310c86158c1bc828105b60b745fd87790dca02a401983fd0e76118412e8c35185e172440141c78ff20bd417d803f03be0c0460684d9061a058c02481cd099e0f2c0e38c3f18760a041098693187208a495d421384aa136426d832f0a2e144c25c84b50b1230f481485cd017a0ea410941c787960de416d8762807f147c0f481df02c61fe417a830105f6073428b8515038e30241c8803f0502314c6328c31188e30ec1e583790a3629745b58c5f0b560c3c2e5928f08ed071e28f81df02c61fe417a82fb04ee314c6188c4718760f2c0e3880b1845071e26b84cf254a4a14224403f839a1fe402482fb06020bd40ef851f038e095426b84cf254a00fa109cbef1806089c80f403f8892110c280813f007d071e0b184d9099e071c3498213027e08c2109c4d9099e1a4c28a851704aa0e446208c291896311461b8c1b06f2084c3288ace838f09540b58163096a096c220828d17fa30a46218c4b186e306c62480a907da158c32185cd038e1cfc3ed428d87ba1494146852d17f1149628a851704aa0e44613877d06f21492296c5150a2e09541c883cb051a306460f8c2106f211845c9428d87960a341078ab487bb30ac6208bff183a3154627820f07b9096e298852d18562ffc60e8bf304b63152298cbfd1852306c5f88c4904b702a4108825a8a5b058c29685150a2e09541c883790a620f2c3be85248a632b1c5b5877d061e089c5f6452d984e2fbc60c8c3d07961d12292cabb16d60d0c09f89ea8a3f09ec408451b879608a45634519819e0092286c50d08ca31743528c4c8a1b2ffc3528c008a03145c28984b90102043c27dc0bd0049030e2b180c289ef075c593434d810213fc3e541c19fb607041a643139c16374c10a8c7e808b012402281a086230c44189449789b6135c25c849689db134426a806e89cf00f415e430b8616430a264c03b008605f224fc63b0c660a12237c34313f90e0e7658af908dd0d9648785190d8e17fc24f8add06ca2d041c1416782ce0f52262d251033910262d6840887bb184c92f43a5891e0f7202bc29500ad080601c84c4819b074406640d986ce0362010c2010041044e249811287070e941c1446787f21e243cd846709cd131e07284c38e2e2f42260ca3515e2015457344b1935e362449d44af8a1e217a234c6cd0962148486190fd02c612bc097916708d224641a391f9113a25ca234c4b102c612bc234852121fa246c1a390c3025e47e444e897488d312c4290852d09aa3fec06d916721fa002c297848d2186041c021840123ba058c25780bf025e3b2c1fc879b0f421e443c7894508d224742808347199e10747b28947069e25da258c52122ce47747fe85210a5a13547fd80db218604bc4d089a90e0a26ba257c1070a423ff44cb9167131a02fc4c786af081a2642118cb49109621441188a108937077c142449780de009223ecac907262b4223dc6450cad11de6118c250d4a307222ac5150a2611544168c5088eb331c67086a519bd117e02e802288bb050c09d802487d30fa413b85c288b304ec0a1802287d315d41f442db8e6a1d2416d82dd000e14e412e445598be147a066c587019907b60f68c5a88130d6c4574357859210241ab442f9cf610bc7d7444d9d06108c64a442f9d8e160469e442b883e15740744415a4f63402202c4fd20bd0fd601e92d524990946128919e87e31b1c82741d581aa0afc09041598d6e2caa069c1d501a6185c0ac43e98ade19021f3c0ef10b90f861f0852101650f861f089c3031e248406a81a687cb04bc00943e18166058c50781ad0a423cec5ac43df977e1fcc5e6409b9f46026a10ec21d01350f6e8f9809a860f0c1c04d43d988ba026a1ebca2b01350d8e1b1809a86bf0d7c04d40e381c6026a07ec0fd01350d561aa809a87871e7404d432b8656026a1dbd26b013507860f0809a863b40bc04d4303a51a026a179cee301350b5e79f809a858f401c04d41e783ce026a140c281013509f613e809a84eb09d404d427b84f6026a13fc27f0135035e06b809a84df09bc04d427384e6026a138c27101350996132809a819f033c04d41df83be026a160c5e901350afe163809a85170b0404d42858516026a141c5eb013507a60f4809a84c70a0c04d4261857e026a0e1c261013506365df8bb707ba2f120b7c1d3039a04fc1b4830281bb0b5c08340b382c6026c05983c3144902ce5e483d707b202cc1c980dd1c06387c1b386d881bb0f5c5e4839307a224f43b5875307a20f6c0a4809b179223dc3369059210a04bc92e89b081670f641e883db07ae2f2447d88ff17562d940e18a970166098c275818d15e623dc1428a051fae038406e81891432052485b875502de0c5418e80750cbe1d42142c1030ed611d20c6c09b07a205241eb81df06ce06341c08fa31361098e0e18a97179200245f5418d86060c14097864f20c902ce0e18a9717561a841ec83d107b60f5c8e78e1d016606341b38e04831b0edc5f540b3952e2d941e883db01362bcc47b866d0166063475d8e9f05e609cc76286a50509070e04d8bab16ca))) (q (ReplayFast.packedGroup 6 0x173c04685c5091a149c01487cb0cde1ad411883c51e963d6c0c684770f0901b625381d500ba0b1a01ac52101aa0c0c0d385170a3a000c00c81b7032203dc802826d07ae151c01a8f3d094e07540d583e8806b148407b830304da151c29f80d5034e145c28e8003003209dc80280350786170201ad0930a420c0c06a8107034e147400181b7057a145c00c827701ee0f5c00982f50322077c17d8029006a0f048808309018a0ea4033811a806b007417583c50462068c0424029872e0bac047401984c602e4142400381aa0afc4e780030a8a07340e885530bda057a001c2bf04c20ab429080d5034e14740c38013025e265408380f70606401400e82bd009e20fc8c68019066a075c17d82ff212617141b8800302be09541eb826d05d617241cb8321005200d47458fc91f963d147678fb7038a0574321858307da474c10040358a4240142e28107003a00d41478e3e806b041c2909005003a00d4036806f14aa2a2c5478a81137e17dc089406f8bce26b4543406d949a2a6a01ac521200a17148c68107003a016c527806d006a2dcc03b8ba080db0e4c1628d331f0a119451040298a42401400e85c7018e00a4143869b00b60dfc045875f079a293a001c261003a424c1b8830d0a42401415f85c5066a463415680d5034e147428b81070606178c05c85770e5e0bac1cb832100da01bc08680030b8e016c063808b8b8e00a4143869b0d561f943f887910eea254c1e781368007022c0ae80031b323ee47688f471f3235347e18eef08c20a7c1bc8b4c8007000c68a8ee91d323bac2398d7c80071734055800306f23e341528d8c815736141528f40811739ac72e80ab06f239da037c521200a098415f85c501aa041c181801d00de1b0c873808b005207946818c911cfe397474780a90842118406141e5993a0b742e68379000605762b285671f7501be13082bf0b8a0a3c0638cd91f723a344308fc280db14848028261057e171406a81070606007408c811100da0a3c0638d991da23a342998eee80db148480285c50d8600a463e40198a420afc13080d50606004c036827d04de0c040f482f50a42069c15e851d132a041c802801d2126429c2e2806f0032023435b812b011e08c47a58f5b0052031a046d06f09a61fb43c640198a42401484981a70a2e041c00e921124d20064035858f023a149c29090050b8a39042909005003a031c23a8029045a3d62037c5e105620b2420c859103f20f04362406d8a4240148c680d5132a069c15e883f057e098428e810701ee0c0c00e806f0a7a14fc2a0855b017609b40af87730ae20c14722845b21260bac193806d023212d404680c700520f22063c3ef0f0902367688f6d1a9a3a347dc8fc31dde082423080c680db041c2909005003a01b41fe406f8a4203544ca81a7057a20fc130851d020e0c0c046906f0a5e134426a8119022201bc0ae87c70c95057659581e502bd0236290900501aa26540d382bd107e0afc13082ad002604bc0838303003a115420880710032046460884f5051202140ae808c8513304427a81070a42401400e84930b8e0a2402d8035058a1e1423b83c88927304427a81070a42401400e815d09821e1424989fb159228cc0588ae48927124c71944b5982213d4083801d02ba0a3a014c5c7050e11dc1c9802888e7118423982a716b911de143859d0b360e4c5dc44118a42401413082bf0822115684985c48823148406a81a7057a0afc13083030822424c036c995107e14840d38517020e0074147815d00ce01b4035811d0a4e138c3378e24851f13043c2828f15da2b3c4e98af7156228ea147c05b051e17dc516441181aa14840d382bf04c2147408380f70606401400e841102be0f5c13690930a9e195c1828e4505d60c9c1fe441181aa148415f8261020e0c0c802801d0aee4d8c92c90930cae0c14722866f269e41141fed0e70f0a38fc1f7c5c7001202345768acf1562274a1f0c05512cd0f760e681d1033904de2ce8bb8824f198c09b40b7816e049c86340b78d420ef486380b70bb90d4670f86c706e208c470142db89f20b6a16ec2dd1d32082c65542dd844a083464c42db8d1a1044168429b844a0834652428d994a083466b42758d2a0bfc34642199d22396c10c8c96842f085c1168c8684b7395c7458219192508a60be8343067224fa109c4c5038f176c2e7819c83830c2c083417d82fa248c0e387f5042606f61f583bd037a070406b81a08427071c48a891b0d36247c23490c307c204bc42041c782c6245c4b0817da126247a056c351015a13240be805d0049060628b87cb057905664108159212620a20acc1590fee13c40b1880f07da060432e88010ca212f43cf87eb211e099c404418182c6203c0ac87f7068e0fb43564159803a208201fc04d0ff20c0428f803f0e9e1fe417d8301007e05642f185170a1606041148227041e115423b85891036204c5fb4181807e077c0b187f905ea0c0417d85170a2a13640c08ad30bce143456c8275228a30241c892bb158e315c1bc8c3e83031fe417d8301007e05641e58c0c82b331043528c4a807f147c0ef81630ff20bd418082fb09b2136c01f832f038e302413b8c5318ca30c462383cb02b2451495d8229044e317c9418bf482b3147c0e38c0904ee30c43fc82fb188e314c1e5830118ca136426d82f5007e0cbc1f781df02c6) (q (ReplayFast.packedGroup 6 0xa3e1c992f705662012056c15702ee4b9409f80ac826b2f6482e899c81af035c28c4133826604d4542424d84ce29aa0bdcb9d0cf22dfa09ac133026a44bc5bf41358cf203ae5ce83bd11be03ac4ce4133826602dc09a9149126104d609980b700b60d1c32884e90ce22a1c09a813d14be099c53583930d362af42e3834f1eae17cc7aa413d8ca21dfc3ef8775111a294a09ac135150d02de861812f020e010c290912f02f622848c480b70f3e04f45b6417ba18604bc1a391f88267007427489bd0ca2430c09791891fe244bc3ea877f13dd016e0b18bb317a6007450a813317aa0d1c02d8a83218604bc89791f916f9016e0b1805b0267424c5e9405b97aa016c4cd410982c6016a057c1851d3a087c728406f85a21a3a009c16315660e4c55a401182c60a2c1db801106e2004c0379093015d03ce0db80d0815f229c05780f306ca2e1a079c16316ee0cd499a8b71028e03cc5bf846f0e0e040c3f08b4681e7229c1ba80dd90aa17f42fd82d0815f058c5bb833509d6051c1e880af170e20f45a340af82c62ddc15a933516e2051c80b83d5090203543b5876f00ee040c85b8b7f17a243b424c840f01b604bc057848480df424c4fa401382c60edc03789b913e2004441880eb072e27b419a828b00260f4415a85e707aa1db409989ef218227d2037c163076e00441b8828b00de004e009914914c5004e0b183b700220dc48018f3d114e004c17882ff08ba066426a834880df0cd41e8806f14c643048588a5f231a2984344859d1c5501be0b180f300de2ddc06e902280df03cc037801281e7229c084813680df03ac1cb83d1056a400c4e7812f027611741d98199020e05145c18b470dc63fb45bf8453170e01bc44740d18d42198c1b183f08023058c0228b77008a00441db828b01a2298c4fa8071068601dc27580d5034204bc8768709216e3fc43b784bf02f62dfc1fb80f307a210b45a340d1876e00440228a6313ea0114008828b0686051c2758c77181603540d0812f02e605ec126864f1706383c3718b7f09f210d4395404582c6000a008c3b70516400c02285450a9a073c00885571666195c45390c12162042404f856b0da501160b1804501a2004c01e82f720060edc083828f16ee07ec14582a51d563d645a382af1df6043435b8d87054e3d52152c28b068627d2147c163008a03440838b77008a004c068899520060edc92690a3020e00f403783d107ea117407782c680df400c5c18b47170e0e4c42b8b7101b611740e1806e808b004c801828b0196041c14785dd008a07ec2d083bd053e0e4c5b8429f82c62dda022c28f0026032c08d8045053709bc037428f8026095e80182568197400c065845c85172b0c849816305160f44561801d10d22b141b88231127e016c8608a2f157e171456080dd092a4062145cac3229224fa144c16307810a1e7b08f6908ca1ef212fc50f2659095e077845c849b1cf41d8422d89160db210bc53f1fed084e257922e840f0d0c19b89f280d71064271806b0b2107961cb8389011d01e62af820d04ad00de0b186cd00f2007401b9093081a148454e817d08d207941a382070cb61a8408b8be323f204bc12f82c105060ba41648657062d081e849840d0a422a7423481e50ca20ffc103935f0c8e19142908b1b0a5d081e7d38fbf0726081c45b4037a12611a401b407988d2424c03c8036840f081c4c14079a12610342908a9d003a05f42348079135226644d189330162148c4c1865b129e259c5f1841d168501e603c9093081a148454e801d02fa11a4109893b126a24c429184510816123c2338393084e24b432d8be2842700742908a9d08d21034849820780aa07920fcd2e5046106167308f0d040e39da03cc40d21261b342348079020212c46c8407983f21b3462c852106fa0074234840d02c605f41a38f59042624cc49a8931091e3e5403c892d020224a46c8839b1f020f041908ec1052a0a9c789862f1f4901e600e8521081a424c0b1865b032a06141b8807903be0a2c0ce421388d2103436680550202253c6c841f988d2424c0f6c163006d0796258817d134226a449d89af12da0e8c26141d59782016c53b41c782920acc1ac839f211901f60b7807c811b023465a81c710da322a0e3c2250dad07166868eaf08ca3ad20d5c587070e17120d1c0a7032300c420a418d86a60b44172830482bb3c2c34e8f10826f15142a985ed07b9044e2a085490b8103b60f6842e81d7273c17b40c781d6001407640c384da3f7c8fb40b9903640a408d40ab98fa439c304829b1b79026e3de846108c63d8a013c0271925023665a8223042d022e04586150c1e3a4a045ce870c123a22042c1df06ce09840e3809b03a202141dc819b049a0ba417e408583be198c13081c7042602141b386c70b6e17f45328360810b071c1b3925906f615dc33a86b705c609e2037d003031e0bb489e831910ba069a036cf7516f100d65988ad28007148406a8303034e145c28e80030032011429080d50606069c28b851d000600640ef85210606035408381a70a2e000c0db82bd00da00d408d806900ce019484981210a3a0064009900505ea0bec2e286d3011a149c57f8784806b424c00180d5036e14840d382bd00ba047c18185170a3a006401a816b0aea004c07b819103560bec17a9005003a1d9403685e3132a20fc09781070bda) (ReplayFast.packedGroup 6 0x2cc14a911102fa0ce409784eb112225a207fc0ff029f037c092409da426142c0a784fd080a02740bf4295a25e1ffc093912f12f107560d6804282ef000c4d2918d14a1049e84981d4813b05e401d8177166e053c331836f024e02720dec40f000502c633880b1001244bc49b40df822e19c40de8b8b01630024021c1250086430c09791890f3e1fac0ea8117068a037c4034043803a05f409282e30ca202c414a91cf05b2099c4958fd90fa61d4c0218928852b05f41718347006e24b4494839b05b5075605881c08353002409240b1835204940ea82cb072e0a541dd80b085b724b45218393100a037a058c125003a05f41a380b1125a24a41478932852b0a5416540b180aa02c44c14295872e0a541f08928852b194400e817d09e20acc14a879712550a563288055052a25d2165c01d02fa00dc49c80b11312065433d83d112d6194414a41d5803a05f409281a9068e00dc1df83bd03aa0f44455898883ab430c09783bd077e00740be812503520d1c1cb81d483db13cc00141d5a31247e43d2889f12de1dd41c983ce835300740be812503da430c1df812f23820be20a4c5290005049617e89b3006e075400e817d029206a44c58125077e24ec4b6814720d2040c3b582ca824b06a44c589b3003a05f401b882705fa070449d8125058906a613381499366209c16d8149077a07020a4c2fd136600dc0ea897d05b625b41cf8125003a05f40a483390a4224ec1ac90df107a1db43b785050a0e26bc3c5906b216e06a405f89a90bce11ac353846d092a0fdc0018fe500e212ec0b341a9835204bc2d742db92fa262c17e8399136600740be8339006e07544b6828f13510b0e246849500b103762da86c710aa198c27c89f701ba195416d854706d50a561d5865d068213c40a38fd9090e1f4c0818753036a0a541f9428785a20b0a0ead0931369026e04d828682c7058c0ea41e582c607920fcc16303f100d60b180348053058c014435182c60d42118c163046109460b18250870f058c1ef437f82c61e12135c16304d50c1e0b183068043058c010437d82c61d321b8c163154d0db60b1884286cb058c336436382c62c22047c163011d0d860b187c6869f058c880412582c604921a4c16315ad0d160b1880c8667058c46b431d82c62b4a18cc16317750c5e0b18a768617058c5e0430982c62dd2181c16317790bf60b1899685f3058c4b842ef82c6264a172c163131d0b8e0b1892e85bb058c5e342d582c629e2164c16317850b1e0b186d88557058c50542a582c62832140c163173109360b18ac6835f058c5c9419f82c62e520cbc16316a505ee0b18b54827b058c53f413782c629ea09ac16314d104ce0b183708263058c5e5412b839e3894184858e820f387c7098cf10c6218dc70b842b1c2903ee012819f0632070c05e40938126000a075c3a50e06182419940e18d6e04aa065c447000502de0b18a69068e26ea02dce411c76107c7184059a33a000a021c3471481003e0b58263001715d42f6400380860164001800f17b6016c1e8833b0cba002c1738b9e801f424c007405b8262000c8978a868087003c8a480368017003c001831d133e0c7401b4003801e058c065805900b60ce40b080030016038409880eb2126010c1cb83bd14a62a2432e84f1111a121c0e3876f0c9e0b6485b87a9060d010e84980cb00b2016c19c8043000604c48e782d90382294c544865d038d016e005813500060ef484389188017000c18e800e8007058c0058003001d002e00589808087002c08b88b08017002c09e800f2126007402c8837016e239a005c0cb001e0074849804300b20e4c005404380b20cec02d400b801604cc09e800f020e430c07080cf0a42063c1b981371c06058c08390c30086181c16a8205019e0bb418582ef08ba03ec25684cd0d6e3e5a09bcc2b1df60be417d819c8017058c09e800f0a4204cc00e800b020e430c021909306e603ac3038059122215dc13f8281026e03840cb824f0f660dc4425847d1df504f60998131126104d60078131003a26f48498a8909e2032c09e80588267011400740cb801e03ac0988a5f114225cc86180cb020d04c60079093008a268402a899881d70164075800900b203ac3388607225e04c44de83470266099c535869b157a171c1a78e02826701641c9824c826344bc02c80eb026619c400e807d14d6294c328839307360d1451981af126103ae075800f212644bc54440eb80b2003c00e90931436099c5d080eb05890386070805881d70acc5ad40e185662592043c18d05610166007909302c62ec40438a75003a282402c8bb8810f058c4c681632186041c46280ca80b70ce450d400f801e016c542400f801e03aa03ec16310ca021c36c405b82c6016c09a8bb480b7058c0078b9d0d422ed446f88e111ba2d5c1338b7f073e267403e8a1723ce06f45428bcf005e0dd448780210bea016c1558ae0805f052419c80b30cb210b42f385050a0e062c3b5876d0ede040c3c5906b216e2814353910b01c212ec098846d0df200ba007c163001e2a145da8135133a058c5da83930d36003c542807d142e028c99a8713068641ac57086ab0bc60f0a007c8df02f6003c4ce417b82c60dcc5da82a5228205ec5ec42a582c62ed45bf839907260dcc50b8339133a400c0bd8bcf16ae2f6414780b30d8e3d641b38b0515c1)))) (q (q (ReplayFast.packedGroup 6 0xb1c22d4013932a005c0d0803d02760bec131845f02f2027c04c9153023e129414285d5036e15dc30280fb057a069c2858441086610fc338835300263fec2718289011e1a047d78f1b1f6218440764013932a005c0d0803d02760bec131845f02f2027c04c9153023e129414285d5036e11742bb860503fe03ec06b855b088202943fd804502e606b41b2802300ca34646858cfd1a3608340094065a542398c6b58e4d0066039a011c5f1254218f200bc017023606dc0d08257006d005e00b811b036e068409d814301e200da00bc01700da13dc036922f0a16005c08d825f008a068409d813f028603cc011810500d204040328267026501b600b811b03420bec1ed4065836e198c271868b09f2034403686bc802f02e40d0801701e6019414283011c1638343528e02802f06840a1811b017200dc090801704be03e41a7816b04c62c6c2ba92590aee40a463b8e031b92379c2848211002503660db801905ea031205cc0d901c2068419a81430276005c08d81b7024e03c4144834f0172211c38c83db05ea0cba093c0d901c2068419a8143002e046c05c80f9836e02d48069265018a0bd414240d981b2068419a801702360114079845900ce0194142804d050a0c0453e822706920f2c70f8e1919e2384c35b846508f22ada032c27700c9038608d81a10172116480180368173036419a804502d602e41b240d998ea0cd400b811b01b203846e3821501e60e046f2830f07760a2a079c1a104c60bd410940e18342019c0fd8459064e084a06cc1a1066a046c06c8067205211640b580b90aed03660d0811b07b60bd46f2833518ea050c00b81b71b8e03641878215051603cc284921d01c2050412640f3816a49b442980c585120d3c06240d99bd2371c10a80128173097c0d0806505ea09dc1098017023601140db80b90272050c09d86370c4e0d840dc80f90956400c0cc845c817306840a192bd00ca0bd418081b7017219341aa85a9094a00da05cc4d309ba08f2032c1a1102204fc00b811b008a098c22c806900ca40341c083050ae2035c05c847b09c613fc7ff80368173098c08d900d07020c142b880f301ad005e06c816b04c615d409380b9002e07e400592590ba221e200bc1a1024e046c839801708b205ac131857705ea25fa093c0b9023606dc0d080d904c60bd40a781f920e60ca4093926908ba03dc28782ea829f032409cc121006d03660d08143078a046c02281b7016a11641238067024e0bd410d8348819305ac13186370c662cb205cc0370172400c064801681730b5c0db82bd034e143c01b82f70242046c0d0845902d6098c06c80b92156163436240d98342098c06c8e04819300dc090811b0342400c09382f5050a098c31b86270d81005e09383c51022046c0328067008a032401b8331002e0b1c1bf8f071d72084465f40c9824e0f140d088110236019c06482f50fb20f6a064c1f9002f005c0d082f504c60324022811b00ca01a40338663209e138c34387b30691049e01b811b00ce0ca45938011011e38141888dcc8237046c01b41259aaa367c0d18e9681ff1a640a0837e81bf04cc7224045808a00da06ec0d5006d02be0c280af1d7d036617a82fb06520792058c4470e16000a050c4a50005027685180d51329010e34182c68077108c00140378076036404e8037125606a401d80b1006f036402181a9006e010c05080d90672424c46840378142010c06e9093022e00dc3298655172e049a06ec14f01b1010e04e89372126010a01bc037014305f406e80a10249037606c809d0012037406f892c81bb00ec04e80d9001219e449540d7850a304c13140a182de016e89b92e50272054406b40378076037401b80a101ba03641c98147074203fc8498987103e02cc9828855171e1b1c1668375000646344f18df90c5e016a06ec0d9028e181c06e83a101fe424c093c0d909d6056440e89a5005e25a207fc0d9067213ac0b0803b024a19449a4865d0efe42cc18340b1a12625e2050c0a10162037606c80dd212606a206ec03b12f102c60a380d907420ce46bf86dd0ca2179c0929093134902860a381610076036405080b102aa1944092909301662e3c1a840b1807600de1e8803712f102860b0803b01b20d1c19c8229024a2e3c1e8403b816203641a9835d02fa037401d80a11c060d0c4a4904302ed028606e80a101b100ee06e80d9007602861c98267130d00ee01d864f01620d740be809d01ba24dc0a3835301b2380c63c816507621e6c133810320d2261a01dc64f01620d740be809d01ba24dc0a3881f02ae199c038803b02d204bc0d080ff007602c41ae80dd06a6055c06c84f90d0a02842418e1f03ea0e4c170898681ff06040d2850b0f96035a01dc1430076068206ed093016303640588124808703640d4804281b30b9404e82e301b2015409240d9a1260bba04ec09d068a049c177409d813a424c0ea409d852a036404e898707260e64097813f115205f204ed0c3130e03740be809d0cf2049206ec399061a058419c80dd1156049206ed0c30726207c07f86c71eb20d9c06e8acc81ff0e4c05981b3240a269206cc17f07d60ef408b81c101fe09442fa80b3052a44440be833904aa066c16c82e912d21ee41cf831f038e1dac3b8865d0e821f2409282a9134a07bc2f389490c3e0364169932282ff0ef408b81c101fe) (q (ReplayFast.packedGroup 6 0x4415f8087036e11740778199023e138458d83d8802303540d09003002203bc03180d50022068480184592006035400880ef006a0682008c029012203540d0804900520244130801b031e03540d381a1200600441f3803580c2057a00dc18f01aa45ac12f8ffb09c2015c35e82c70052024426f84d5025a06844ca900300861a5c00d811d0886493200dc1190459004606a818f22d60684897812d1ff6137c27081bf077a00a4048900304c207ec02b825f0d7a021413981d1058e051426a812f08ba029413280110d260cd417890a7056215f41fb80350166006c08c80710726386436185e715d101c65658b4f12ba2e9a00dc11d1f2e01c405c84eb003500d602b912f200607ec0148091031e03548b58035023202648738348813302cc16485f702f500d6164836306da161200dc16d0e123fc425f401181aa06840a1825f1ff61384014809104c2015c35e912f0022400c0fd818f037e0ef4096916b0b2612dc9948e450226106c00d8119013a0a9401a833d069100d604d80350131027604e89d1066e026c04c81ef13cd027619c809b1196026200dc0290122098402b912f0022400c0fd82ad031e06fc1de812d01aa45ac08e848d003502666868e4f08fe3ad200dc0b301320274164817b06c60d242fb801a813b0ce404e8acb17462d3c0f781c4813b0e4c22b85a11e9a1d0c7364099854a287422b8a02810b15242c884b71c89015e0148091031e06fc1de8ffb09c21354096912f01aa068435b80bb1136027c92c815f1ff2033413a83a701bd00a60c781bf077a3fec26f84d5025a44bc06a916b0342265404e84850916000c4ec86b70c06180402b84b3013e0264130808502be07441688028813f03540d08049839a012414d4099831e03548b581bf132a3fec26f848b0d6e121404e80570966387c15686030bea12340d089d900060ef4270814509aa04b4897812f04c202140af802904ea41542c98335013202cc31087c50f9a3fc4386809f07c602e61c98a02813f3b2c5744099816618843e28ff11d960c0a014c231026606ac0144085800622048258231026600a202bc18f037e03544ca8ffb09be122c35b809d225e400c6ff8471010e02141e1891100ad02460c780d522d64bcc043c0d5001501b6146825a80d316240e78263050a17542b4808680cb06541c84063839a1172030c45d0a8a154c0db82bf0bd900fe0ef800a80532e6c65f40199e3a108c79240178892000a009cc791c2e108c709400d850a15c406b400b8026068400b803d036e04ec09f800b00ba117c43a845d013e098c07980ef06020bd40068141003213e487840198b620dc2006c1a1027e005c01e800b10ea006408480450276117c07981b700ba1174077800d04c60bd45b3838f075e04c4157921c803306840978045027e005c01e800b10ea04ec22f80f3036e017422e80ef001a0b1c131804d026e006453989bb016e411a00cc16b0726041a006c017034200f409d800b08be098c02e804d027e21d4087809f09f2003426e867f0885003600b81a1027e00f4005805d013e13e40db813b08be05ac1318575007e0c0443a845d01de03cc06d801304be01143499145086a08cc92c8145005205ac131857524b214240bd8a57036a1c4c8358b5f169e4bdc059400b806e002c006804500d200641638013002e068401e81b7057a018408f8ea901fe0bd409f8517032a064c288825f00c60ca4032406380c200f406c401980d2005c0d0803d036e002c15e80610026018c00c830105ea1a4458080108033065428b851104be0062031c00b032a145c288825f003206dc0d08017007a002c03480450cc6060434282bd0102018c08f825f132a0bd40f4919109520b4c245406980d21b1c08f80690016065428b851104be01b400c4069801a004c022806902820242034c045034204fc0058517002e00f40db82bd069a003400986b5078a0242005c11f001a068409f8013002e01140d3850b00160fd4034834d01220f1435a8140812304dc084813080d3005c0d0811f027e002c1fa806300c2004c0db80c900d201b4142849f0c4e17541af859100dd01b60d08013036e0c0419f868e80d31b1c005c11f034204fc0098017007a097c022899500d2017c036868f0cc61a4c268877b09f2005403084a90916180435b83c500161a641a4400b80160e34061816a80db110410b809f09520dec031848b16260a12034c11f0342005c419800d027e04ec009803d04be01140db89951d520b1c0a0838702c6179c03680fb00d101b6163814102c6179c1bf8ea900c2018c04080ff000612a40f4859d091649647e6406982820dfc0b181b700ca116c04880ff06020bd40f4866b06524964062816b05a6099459580bb0bda3ddc591820f1dad0196144808f04623d7a006c1a1027e004c00b803d008a06dc0c782ed0376443c00684d509c2056c08f8441094a0194163823106ca3c1a032c69300bf195418080d68047047c01b4013802e068401e813b05f6098c22f81b700260054031805f00c20a142ea817904be0114136922f0a16008c099866301a2138c1bd80d70d161af405d847100af359c7208df919f2015c6eb4023a45e142c0d082f1164e05e41a98325069a00da009c017034200f409d82fb04c6117c14285d502f2097c02289950132027c08f9153094a15dc30280130266) (ReplayFast.packedGroup 6 0x30c1918288829f03740a84149849e002a0a2c0dd0342012c07041359a963a2c94a8d9681b7036c0ae861b0c263e62096c2bd09f5041603f813881e312bc01040df8776008206dc15d1f1a18447c840cf90f20b1a05cccdd0c2a3362023c37307b500ee04a8138807338ec04181051bb6036c067803900761c7439a80471c0e02e48bc927901ba38dc0d085370486358205cc0471c0e036c10280b90d12037c08a82c6808f00ec38e87350072036c0678083020a36e46ed8223041238cc6e792790a6a38dc29b8d60807704146dc8047040238a201cc0db019e081405c81051b72011c71480390106376c63d803b041605141108dcf1ac2381c2c48689206a077471a8e39104a1c7439a82a30476388206dc0831bb6385409a80db1bde222c0828db9008e38a404181db0e3a1cd46ed81f10a6e373c6b0853501e600ea06dc10501060ab406e8262817304146dc80471c52020c6ed860701e2033c6f7819d03b61c743d780b91c6638ec3128e37052217342bf85f88173041404180f1033a18c471d4047829215b404181051b72303c21e8c7b017206740af8e35008e100c71d863901b61cdc09640db820a020c05c819d029236e421e8c7b005638d42b085a50e3a1cd43968ddb1c2a081412282371c0e373c3db81f1111502e60a4856d020a020c06d863504c6021c02384030171036e0a4843d18f615b404181051b72376c70a815304fe33d405480db1ac2051429a83851b9e1c7439487351c6e053c1bb89de82a7020c08292bf04c5052604181051b7238cc0a48def033a098c2b980470806168c71d8e370c4a49620a4c105010605240af81518ae647b40d0414f84ba17242f6414981e209fc71a80911c66182471b89df0106376c70a8135872e0ddc08cce1d0041041608c827b010638540d082f5020a04861098020807738cc63d803b1c5104660ef80868107037467a8083023236e40908273019e37bc011813907b6021c1b992670e461d9c09a8e330c2238dc1b98e152076277a09ace15049240947034121810604646dc80dd19ea38d4142812118f6036c6b0814522d21c9437d80dd19ea04d40004145841608946e785351c6504d63e08082825b078c6e740db81b600da090c083023203741428e3519ea36e401880f31ac2029c93d8083023236e42b080dd19ea00c42d2411981ba09bc13b8def027238d404382410231020e048808301e237ba041c08301ba0ab404381df055a024414286251c75020e06e82ad0272033c0438cf51c2a38dc0418db9050a00c40908e2903b6159c38f874705720aec14b83cb1b9e08e4703408384ee0904041412781e20242090c573010e04e404a80890805046630c8888822b14840f6852a820b376c1bc8dfc812f025c01040d581ba0a12069c17119dd033e1028086816f03ec005408381a619040484057837a032406a40218042424c0418b510042015c05b809080af00440418a73022a0e8c0678ba5081a015c2638ba88107008405b8091002204540048a6d081a29bc3668057010625143c180db0bea041421440838f263fc404140578a421b3402b8148816f008405b8115023200245d241198232047629080ec823302dc08a805502321254067814701ba45ac0c38b5107463f0432c8ba90686042c56780f91bdd04661968114816f0044539811f019e058405b9348822b0a04008813500aa06ba076c1ed0231033e02480cf004227fc02a9093140d033e00889ba80d306f406c4021802201a4010838e810f037400540699596067c0248a030686004453884eb01ba002c0d080f1025e045404840218022067c0348b7101f200840438a0306de0a241e24021802222ec0104069917601a403f808906b600440cf809502ae00940678a7101f2077c142826308122d3c7b985d501da0b4419582b106aa0c142b98ba301220c9c1fc82b31e29045687690b70ede10b45a7406981ba03e40ef8b9100d20bca089c1bd0911021e19c811307420454043811c823f03740d0411d8a4204741c5818701ba45aa08ec4e509de0466030852a822b044c27588b9117a2e8c0178b4e822700445388339012203740d0812f14da179c089810b00c20e945374113a04647e45394111813206f4001410f80064ca406a410d837a121201bc11d006d032606480368143028401b4095812a00da040c081006d024e04980368217127401b4109821600da083c111006d041625380368203043c01b40ff823200da07dc115006d0226044803681f3098401b407f80fe00da07ac0f5006d03ce08680368023004401b40f1857e00da077c39b051d03b62ab818c81cf132c1ab40e18836100206fc41b0b89000e225800281b3110c00140d5888a000a068c4390005033621d80028193126400140c58862000a05cc5b90005025604a800281671104001409f886e000a040c081000502762098002813313e40014091808a02ca043c3e5006d01ee636929518e5007e015807b003e089494a8d9a810b08640f9822515b501c630382c680c716ec00140618006128c01b40578942000a024c3b7006d006622380030092015c00c8cb080af107c2128cae8093111c0018f251966108478f403b888e00ea021c4ed15be1a4a01ac35300530eec1fd866f10ca025c1709091058e176c1a981f70e1e0a1c0a9401b9a0633943fe8cfa80230354801825f0342))) (q (q (ReplayFast.packedGroup 6 0x5c413b82731b861adc1e2801b053205ea00dccff1cde4a4411f834a803300140c6817104ee09cc2c980190036007c226811b2156052200dc01904ee17540208c7b084606c473e40198baa164c00c81b101950066002817104ee09cc2c9801f0192006401381251912006c6378c8f18ce321c016c0330dc240f200dc593005a006c6bb8ce51ad200f40e58d6e807b0a4c35b8d6c803749fc37786f10e5a1bdc81e801a804f06347418c951aea341c019822b0a7500660b8827704e6012a002c273000a09dc6d8400584e6034c2ea82730b2600f400c8047014a09cc01e801f014e009c0028dec804f09dc2ea82730b26081411280910f6631c4064928b24ca033c0134005814e00142c98273007a01342118c74809b05c413b827301921bcc638804b8016093c0089264807b09dc0b88273001a00f2023c55f254100f62af9295008209cc2ea81b10096157c6ae803102e209dc13981d1020202d4795882525421c74003874900ba12ec6d5803d004a04a477b8643008e0b7a025cf1d02023602020c0d100fa010413985d5036237b200cc1b100310106068807d018a0104790804d01a9010603e827104de022c06280411a823a042af804b01e649e46ca8ec9014e08340c8404b818a12342c980d91999010607c827104de022c062804b1a0a010463587ab009e014c93b8d10808309bc138808b091a01040798995080e038408680ba8097012c036855f252901b613780c51b79012e138826f01160314246859300da3a546b980f302d6324c21281a1035e012c2038071022202ea036c0310abe03e4138826f011603142d292a10e4a1c9c00286fb0ed21eac00080f51ac60314246859301e649a40368ca500f2004408a8671075d022e05080c5091a164c6a8808b0abe4a549508d9d000a03cc3d580b881b31094065407d80fa164c1fb848d083e032c2ae80a1018a03a406c827104de354c6a88d0524f2344410681db0e4e1da403c81150ce201c206cc07d018a03442ae841f01d2037468e407d883e157406880a104e605c40748d1f02e209dc139859307ee123420f80cb01a2056c0a9817d037a03640c3809900fa01c49a08ea71a4239a410684610e85054e0ad841f091a05ac0be8153021906c62b98126835f148406e816c82ab15cc0aa819500b102165c1801d13e1008e042802280c301840114185830a008a032c0650045036e06d8022817302e40114035806a008a014c0290045017e02f8022801b003401141ad8586008a06bc0d70045003e0078022805f00bc01140ef81de008a075c0eb0045039e07380228117022c01141ab8706008a05dc0bb004505f60be8022835308bc01141a78362008a0bac175004505be0b78022834b2ac4011419f88ae008a0cec3ad0045066e7e3802282cb0594011415b82b6008a0abc157004505560aa802282a3054401141998dd6008a0cad26f0045064e8f48022831f2c940114125824a008a0c6c6110045057615a80228273179c0114127a06e008a082c491004503d624a802281a3186c01140c58c2a008a050c60f004502462ce8022811f1664011407180e2008a03dc2b3004500fe31180238122049c008818d01ba068401f828504c60b5c95e80c508ba11640288023011e02840688e7b1f5634f403d8d92818b049c142800b020a01fc062814900ce046a01fc0dd024e00fa066c18d001606848b58139020a139a048c0dd024e002c24d80dd04be049c005866f01ea03340ae80910046077c023403b8076002a098c131026d063606e81b68123037c048413186060154098418783da036204ec09d002d0616303826880cb181c93e402180ca008201ac0210c0e00d2014c0210c0e00a202fc60700bd0036303800c8303444401040d78c0e035a007c607001d00be303802e80fb01f401040e78c0e072205dc6070175024604880e7004105fe593802082fb181c39740e381c6008208bc117004105e61b9826a82ef087401041758c0e0df20b9c373105505be303836482db48bc010408f86e6023a0b5c37324d905a61b98e4482cf1acc01041658c0e0dea0b1d049004105860f0802082bb2c6c048415b8c0e15da0acd2b50041055e303934e82ab181c6e0415386e6177a0a8c60726c5053e9828020828b099c01041358cf60082095c86300410496303914e81fb0dcc7ef40f78d42008207ac2c10121034631b8090819f0dcc13640cd85060242062c6330121030e0ca802081570e0401040a186e60a2204fc42318d90236125808d0d0a04aa042ce171bd2184470d407b8ace4a52030cf131f3a186c7ca405183860082015c41701ea121200fc14500c2007a013d0750041007e00f80dd034201348f6934b0a7a14fc07e828501f207fc0fe801504ce09b200fc14501a20134066809f010a053c05080dd03421a5c0a48107012203248f6855b017604947e98027207e01ec392801f00561bec0028051018233aa04fc0dd03424d2c0a280cd009a034404f80dd0342012c05080910192101c05d80aa813f01340a280cd01a203740a4810701f20ab40d08697009604bc12f801101920284062809f029e057c16386630d260cd4061850b080e138c0ba855b01760d2406788f9072e47bc02789d102ce03dc1da802781ba054409a8d051ae6395c153802682a302443048dba81ef32041da8dbe8187074407b922f092e) (ReplayFast.packedGroup 6 0xcdc4fa400d80020014008828b157228dc43889d110de003200bc001000a04140088b8711e6288c47a8a93001b13ac01740078002014c00080050726059c09c80dd034200340558017004e0d9c17d800b04e6354c7e88e951e9200c42b288250c864a8438e8007254d005e0008005027205041398e46801b037409081d301ba05b40d082f50cc6058c0af815b032a173c016856900dd00260aa8068800b00ac8498009000a03e41a440098002004409b8005055a00ac09c80dd02f64b9402082a50592068416b8995025e002404c80c9037a0434079810e8013000403b8016800b021c0ef8001006a00ac849808706ce198c00d8099001a03741fc801100120a1406b8263060a079c0bc87110ad20b3c19380051f51006e01583670036003492780dd01ad003600080f50272193c00680bf163d006e015836700c61cac0ef801a80ab198c0ab403580aa021c02a802b212600d41b381df01ba002202ac0f901ee015c139802105b204641cb827f0056424c0bd82ad00aa0b2401a829f06c60d2497282a5067a0c543ab87310352026406481550075015e00082ad0056424c09c8035053e03e41b1834902ea4b94152833d00ae03d404881a9007e1ccc3e740578056424c01a80f902f60ab402a82c90192015c94781fb00ce044a02bc0010056424c0bd82ad00aa0b2407c80c9006a0a7c0088137075605d41b181391dae3b0c35b899500b10156000802b212604e40208011026d010600080e5033100ee4ca80c900ae0434079803a804b030c12f81590342265416b813b00820092015c00100560154032402b80b60ccc08e811f000203d409c805d025e368c0d5844f017e050c085916b00560af2032c00100a60044000813d0336047202ec05b0022019402e82d480cb000402d805505ba0176000811f023a04bc07540178122064a001c003003e005a02dc053000100760ef8009850a035c0ad856904f1000602e8009003a004427580dd034204bc0008a8d00ca05141c98aa51b6a0d0c0ef8ae88003002400e801100ba03740d0812f00b6080439286fb000233c41c9814509d6019602e8b5f170601ec0a6405b89d6017425f8a8d0f361e9408186ed0146442c0a28b82803b0044849805d001206bc1c9869b023a007454882c500f62d8200ec347011e2af2004c009143a424c032400980ba0074475805b17c20024546806d015a0212036c05d06761974173818080b70074475805a80cb004406e92e500ba26fc0048a2080bb0c0c06e81a1027e0aac008831700ba0c240a5852101da01940d7405d80ba0124155405d828a0c0c02e8011062e051c032c06502160c640ce819680cb037408f812f2046033418580f90ca2462418e8ff10faa063a02ec11d0605014e038805d1c1e019402980111532012455581a506720d0c5c68af501f2077c00d80e280cb014c1a380550022037497289c080bb0194029804d00f6017400880550186009c03880dd25ca07ac79b80f9026a04ca032c053009a017400880c31532240c4828135171a03749728845005e2aaa02ec04f00a70044098404f866a03bc026c33500220374972804d14ae4cd44f4404d81ba4b940088139066a05145a38893112a295c4f48055202e052c2758b6706ce05bc55c831b07aa12042828507031606243b6876f00e601d43c5906b216e1b6c35390ed0dea12ec060846c8097001470b40478272140a020c051025900f6040809c806702bc07f86c2805b0bc4078402785fe047a00dc0dd001900662458064800b05c40208005031a00642af821f0036068c01e8047004e35246aa801f1a8a076c38e871f0e5a1d1c3fe802d1a2634f4092858b01be03249a0809e804f006c00c800502e2009c019801f009500ce020827304ee05c400280190036011c00680270abe087c0d18d47207e1c7c3a3802d0065012e139827702e2003402380190abe001410f801b03461adc0258d391a8600b4813903e8097157c10f81a303b61c7c3a3802d19e5011e00c855f000a087c00d81a302e233c201ec0190abe001410f801b034606340b88041008e00f469a8d311a6e007c69781db0e3a1c7c39686fd0e8e1ff468786b7024a34b42388299018e0e7415b404782e209dc139800c807b00642af8005043e006c0d1817104ee164c02383350796076401e87230ce605443ae834b061a05a2023c0470032157c002821f0036068c0b8903f004e00f438e871f1a561cb43a387fd005a344c69e832102e5011e00c855f000a087c00d81a302e2355c01ec1710036001400c821f0abe4a540ec871f0e8e009c01686b719e500ce35b8d3a805b0f1c81840278abe4a540c68cf6803700140c6801b004e04046b2802704e6006c0028019016e022403f8101003e05c413b81d1005a01440128123006633a46c589c9001a1c746c787490976356409492a31b0500ce10f855f1ace1c841ca83c70d6e357a016c0270036001400c821f0abe04040b88ce30322029407e402782e209cc08d817104e6164c005817104ee09cc127883500ce094c05a815b04060c840b0817e8037010404140198032006c04a817104e6002a00dc041010600140c682771b7e17540d882771b6e006c002817104ee009c6d7802d19d9009e13b80190202356a00dc01904e602dc03f81010baa06c40028277024a08e4373810b1b6e356c186808f0122)) (q (ReplayFast.packedGroup 5 0x174c004800f1e16067c01f8ee104fa09643e28e750e722c84023400f800204140d68b62801300040028139000e386400181650ba617542b48195001a002c0088009020a06b454980dd034e4b945114009989e3c2c07382a080070004006800b0272001c70c815b0012000c7ca8f0b04e6003c05882351dc20a8475e86b7053a3df2007c001000a001c00181391c32003402983f70ae6011c1e98054800700040028009001604e40038e1900a6004407a81050132003c0aa8a93034e288c1b48002801f0004002805301ea026408280090016001c00880b100d2024c54981a714450026000800b0272001c70c8053001e03d4082809900122d8a007c00500020134006800b0272001c70c8f4f1e163e34139827f04fa3b846988e750152088c2af8190801b0004002800b000e0ab403d804d001a036c03086b707890036000800b000e014c70a8005000201ec0ae80f500c62ae2005c005000204e40038e19001a0654246815b0022003c2c9800b055a03e413e80ff033e061470f8097019212dc0fe85a1146e2ae40208aee801700040078139000e386400681270baa056c00a80130212002c0008139000e386400681270baa056c0078015002604240ef8262802b03ec059826304820612009c0dd0235000e04981830005003e0008139000e38640068195003e003c00980ff0045003e0008139000e386400681270baa037400a85d3003e014c04c872b007a003a00ac00500020684027802d02d9003e06e81a10aa60b5c22e805f057a041c05e400d8002014c09c80071c3215c42b4800d0e56026429f80dd002a03e4025800e802b007c06e800b01fe004a006c001000a04e40038e190ad215d40ad805300220cd4026836706a607f4019828b073e2e0451b4007800a001c1c980dd004200341e2800b01be0072006c001000a0e4c00380530042012406e81a101f2003400a80f5020a026400b8019013600ec5778029040d006634b91ed0ada1caa00bc00100a603d404c8105009203740d0934b007600a400b8b62802b00e4006c001000a03e41568393000e00840248139091a00641398119005200541cb8593001a00fc3e7877500360f5200cc005000204e407c8015000e0e4c0108029254a03fc0248313001900560008005072603740838025002a001c010802901fe03e44ca8053004e1cac02184d101324a3c00c40278002001407c80dd03420c0407f8393000e014c010804902da142c331802905ae02340064021800203740b6850b0342045c07b80530cc6009c1b386890d16075c17d814f00160084095805104e61adc22e8a010f9601ac01b8177003e15f200dc0050686) (ReplayFast.packedGroup 0 0x228005000204e40038e190016003400185930ad205940ca85c90baa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25131 : (runProg 6 (evenMask 217) (s25131,get4 s25131 0) p25131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h48 h62 h64 h78 h80 h87 h90 h94 h102 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s25131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4003 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z5005,Z986,Z986⟩,⟨(R (R Z1779 u102 102) u106 106),Z6094,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R u127 Z2827 127),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z174,(R Z4344 u22 22),Z174,Z174⟩,⟨Z1140,(R Z5277 u102 102),Z1140,Z1140⟩,⟨Z2032,(R (R Z6776 u16 16) u80 80),Z2032,Z2032⟩,⟨Z3085,Z7470,Z3085,Z3085⟩⟩,⟨⟨(R Z350 u87 87),(R Z4696 u48 48),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1353 90),(R (R (R Z5426 u22 22) u48 48) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2303 45),Z6939,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3413,Z7648,Z3413,Z3413⟩⟩,⟨⟨(R Z614 u80 80),(R Z4850 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1503,Z5676,Z1503,Z1503⟩,⟨(R u49 Z2579 49),Z7111,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3652,(R (R Z7775 u64 64) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4031 u8 8) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R Z5033 u102 102),Z1003,Z1003⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨(R Z2865 u64 64),(R (R Z7371 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z192,Z4478,Z192,Z192⟩,⟨Z1161,(R Z5316 u22 22),Z1161,Z1161⟩,⟨Z2092,(R Z6797 u94 94),Z2092,Z2092⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7505,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4747 u8 8),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1391,(R (R Z5465 u22 22) u102 102),Z1391,Z1391⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6981 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3491,Z7669,Z3491,Z3491⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4873 u8 8),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1578,Z5722,Z1578,Z1578⟩,⟨Z2650,(R (R Z7176 u16 16) u80 80),Z2650,Z2650⟩,⟨Z3712,(R Z7792 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4103 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z5212 u22 22),Z1031,Z1031⟩,⟨Z1882,(R Z6534 u94 94),Z1882,Z1882⟩,⟨Z2889,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4540,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1240,(R Z5355 u102 102),Z1240,Z1240⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),(R Z6849 u94 94),(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R Z7538 u64 64) u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4788 u8 8),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R Z5503 u22 22),Z1423,Z1423⟩,⟨(R u113 Z2508 113),Z7018,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7718,Z3536,Z3536⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4932 u48 48),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1619 u87 87),(R Z5765 u102 102),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2677,(R (R Z7305 u16 16) u80 80),Z2677,Z2677⟩,⟨Z3818,Z7833,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4244,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R Z5250 u102 102),Z1076,Z1076⟩,⟨Z1956,Z6682,Z1956,Z1956⟩,⟨(R u107 Z3028 107),(R Z7425 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z317,(R Z4603 u48 48),Z317,Z317⟩,⟨(R u90 Z1281 90),(R Z5385 u48 48),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2240 107),(R Z6883 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,(R Z7599 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z565,(R (R Z4814 u8 8) u87 87),Z565,Z565⟩,⟨(R u90 Z1451 90),(R (R Z5563 u87 87) u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u49 Z2529 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3596,Z7748,Z3596,Z3596⟩⟩,⟨⟨Z921,(R (R Z4961 u22 22) u48 48),Z921,Z921⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5829 u48 48) u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2731,(R (R Z7330 u16 16) u80 80),Z2731,Z2731⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4007 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,Z5012,Z991,Z991⟩,⟨Z1784,(R (R Z6242 u16 16) u80 80),Z1784,Z1784⟩,⟨Z2841,(R (R Z7357 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z179,(R Z4360 u22 22),Z179,Z179⟩,⟨(R Z1146 u94 94),Z5282,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2047 u111 111),Z6781,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3096,Z7476,Z3096,Z3096⟩⟩,⟨⟨Z382,Z4710,Z382,Z382⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5444 u22 22),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u46 46),(R Z6945 u64 64),(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R u45 (R Z2312 u41 41) 45) u46 46)⟩,⟨Z3433,(R Z7652 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u45 Z631 45),(R Z4855 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1513 u94 94),Z5689,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2605 113),(R Z7136 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,(R Z7780 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4039 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1007,Z5051,Z1007,Z1007⟩,⟨Z1859,Z6454,Z1859,Z1859⟩,⟨Z2870,(R (R Z7377 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z200 1),(R Z4496 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1170,(R Z5320 u22 22),Z1170,Z1170⟩,⟨(R Z2096 u102 102),(R Z6805 u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R u62 (R Z3181 u46 46) 62) u64 64),Z7517,(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4770 u8 8) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5470 u22 22),Z1407,Z1407⟩,⟨(R Z2482 u111 111),Z6997,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3498,Z7675,Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4880 u8 8) u102 102),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1586,Z5735,Z1586,Z1586⟩,⟨Z2660,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2660,Z2660⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,(R Z5218 u22 22),Z1035,Z1035⟩,⟨Z1887,Z6558,Z1887,Z1887⟩,⟨(R u113 Z2928 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z4560 u102 102),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1244,Z5364,Z1244,Z1244⟩,⟨(R u43 Z2223 43),(R Z6862 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 Z3296 127),Z7548,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4794 u8 8) u48 48),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1433,(R Z5528 u87 87),Z1433,Z1433⟩,⟨(R u113 Z2512 113),(R Z7026 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3553,(R Z7729 u64 64),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4940,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z5779 u48 48),Z1630,Z1630⟩,⟨Z2681,(R (R Z7310 u16 16) u80 80),Z2681,Z2681⟩,⟨Z3829,Z7843,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1090 u87 87),Z5258,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1965 u46 46),Z6724,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7433 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z323 u8 8),Z4612,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1287 90),(R (R Z5392 u48 48) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 (R u42 Z2245 42) 43),(R Z6892 u94 94),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4821 u8 8) u48 48) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1455 90),(R Z5581 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2549 113),Z7068,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z7755,Z3613,Z3613⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4974 u48 48) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5847,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2764,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2764,Z2764⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z5018,Z995,Z995⟩,⟨(R u107 Z1818 107),(R (R Z6271 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2847,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z184,(R (R Z4392 u87 87) u102 102),Z184,Z184⟩,⟨Z1152,(R Z5289 u102 102),Z1152,Z1152⟩,⟨Z2052,Z6788,Z2052,Z2052⟩,⟨Z3101,(R Z7482 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z389,(R (R Z4736 u8 8) u22 22),Z389,Z389⟩,⟨Z1365,(R Z5451 u22 22),Z1365,Z1365⟩,⟨(R u109 Z2317 109),Z6955,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R Z7657 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4861 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),Z5708,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2626,(R (R Z7144 u64 64) u94 94),Z2626,Z2626⟩,⟨Z3680,(R Z7784 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4074,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5198,Z1018,Z1018⟩,⟨Z1864,Z6478,Z1864,Z1864⟩,⟨Z2877,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z226 65),Z4518,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1208,(R Z5328 u87 87),Z1208,Z1208⟩,⟨Z2100,Z6823,Z2100,Z2100⟩,⟨(R u127 Z3241 127),Z7525,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4775 u8 8),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1411,(R Z5477 u22 22),Z1411,Z1411⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7003 u94 94),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3512,Z7682,Z3512,Z3512⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4894 u8 8) u48 48),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1602 127),(R Z5753 u102 102),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2668,(R (R Z7295 u16 16) u80 80),Z2668,Z2668⟩,⟨Z3733,(R Z7816 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4212,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,(R Z5225 u87 87),Z1039,Z1039⟩,⟨(R u45 Z1892 45),(R Z6582 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 (R u42 Z2958 42) 62),(R Z7402 u94 94),(R u62 (R u42 Z2958 42) 62),(R u62 (R u42 Z2958 42) 62)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4571 u48 48),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1249 u87 87),Z5373,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2228 107),Z6869,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 Z3300 127),Z7558,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4801 u8 8) u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1442 90),(R Z5539 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2516 113),Z7031,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3560,(R Z7736 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4947 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5792 u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2712 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3854,(R Z7851 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4295 u48 48),Z141,Z141⟩,⟨Z1124,(R Z5263 u48 48),Z1124,Z1124⟩,⟨Z1996,Z6736,Z1996,Z1996⟩,⟨Z3052,Z7448,Z3052,Z3052⟩⟩,⟨⟨Z330,(R Z4640 u102 102),Z330,Z330⟩,⟨(R u90 Z1336 90),Z5400,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2252 43),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3352,(R Z7629 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z591 u16 16),(R Z4839 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1464,(R Z5658 u48 48),Z1464,Z1464⟩,⟨(R u113 Z2553 113),Z7077,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,(R Z7762 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z959,(R Z4994 u102 102),Z959,Z959⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5990,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7338 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u8 8) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z5025,Z999,Z999⟩,⟨(R u107 Z1830 107),Z6358,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2856,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z188,(R Z4408 u87 87),Z188,Z188⟩,⟨Z1156,(R Z5304 u48 48),Z1156,Z1156⟩,⟨Z2082,Z6793,Z2082,Z2082⟩,⟨Z3105,Z7496,Z3105,Z3105⟩⟩,⟨⟨Z398,(R Z4742 u8 8),Z398,Z398⟩,⟨Z1383,(R (R Z5459 u22 22) u48 48),Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z6973 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4868 u8 8) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z5714,Z1573,Z1573⟩,⟨Z2645,Z7164,Z2645,Z2645⟩,⟨Z3686,(R Z7788 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨Z1875,Z6514,Z1875,Z1875⟩,⟨Z2884,(R (R Z7386 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z237 65),(R Z4533 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5335 u48 48) u87 87),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6842,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 Z3252 127),(R Z7530 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4780 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,(R (R Z5485 u22 22) u102 102),Z1419,Z1419⟩,⟨(R u49 Z2499 49),Z7009,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3521,Z7693,Z3521,Z3521⟩⟩,⟨⟨Z767,Z4925,Z767,Z767⟩,⟨Z1610,Z5758,Z1610,Z1610⟩,⟨Z2673,(R (R Z7301 u16 16) u80 80),Z2673,Z2673⟩,⟨Z3763,Z7824,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4224 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1064 u22 22),(R Z5232 u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1946,(R (R Z6598 u64 64) u94 94),Z1946,Z1946⟩,⟨(R u43 Z3002 43),Z7408,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z296 u102 102),Z4580,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1254,Z5378,Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z6875,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3316 u126 126),Z7571,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4806 u8 8) u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1447,(R Z5555 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2521 113),(R Z7044 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,(R (R Z7740 u64 64) u94 94),Z3578,Z3578⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4956 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1656,(R Z5808 u48 48),Z1656,Z1656⟩,⟨(R u113 Z2719 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4304,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1131,Z5270,Z1131,Z1131⟩,⟨Z2020,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2020,Z2020⟩,⟨(R Z3075 u64 64),(R (R Z7460 u64 64) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z341,Z4664,Z341,Z341⟩,⟨(R u90 Z1343 90),(R (R Z5421 u22 22) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2276 107),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,Z7638,Z3375,Z3375⟩⟩,⟨⟨Z605,(R (R Z4844 u8 8) u48 48),Z605,Z605⟩,⟨Z1471,Z5668,Z1471,Z1471⟩,⟨(R u113 Z2557 113),Z7085,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3632,Z7766,Z3632,Z3632⟩⟩,⟨⟨Z982,Z4999,Z982,Z982⟩,⟨(R u42 Z1742 42),Z6046,(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R Z2809 u63 63),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩,(R Z3976 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4004 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z988 u87 87),(R Z5007 u48 48),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1780 u102 102),Z6126,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u127 Z2830 127),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z175,(R (R Z4350 u22 22) u48 48),Z175,Z175⟩,⟨(R Z1142 u94 94),Z5278,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2043 u111 111),(R (R Z6777 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z3089,Z7471,Z3089,Z3089⟩⟩,⟨⟨(R Z351 u87 87),(R Z4697 u48 48),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5427 u22 22) u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2309 45),Z6941,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3417,Z7649,Z3417,Z3417⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4851 u8 8) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1506,(R (R Z5682 u48 48) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2588 49),(R Z7119 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3653,(R Z7776 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4032 u8 8) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z5037 u48 48),Z1004,Z1004⟩,⟨Z1853,Z6386,Z1853,Z1853⟩,⟨(R Z2866 u64 64),(R (R Z7373 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z193,Z4480,Z193,Z193⟩,⟨Z1162,(R Z5317 u22 22),Z1162,Z1162⟩,⟨Z2093,Z6801,Z2093,Z2093⟩,⟨(R u109 Z3150 109),Z7507,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z406,(R Z4748 u8 8),Z406,Z406⟩,⟨Z1392,(R Z5466 u22 22),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6993,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3493,(R Z7672 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (R Z4876 u8 8) u102 102),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1580,(R (R Z5727 u48 48) u102 102),Z1580,Z1580⟩,⟨Z2651,(R (R Z7182 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3713,(R (R Z7793 u64 64) u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4104 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5213 u22 22),Z1032,Z1032⟩,⟨Z1884,Z6542,Z1884,Z1884⟩,⟨(R u49 Z2902 49),(R (R Z7392 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4544,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1241,(R Z5358 u48 48),Z1241,Z1241⟩,⟨(R u43 Z2213 43),(R Z6850 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7542,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4790 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1430,(R Z5521 u87 87),Z1430,Z1430⟩,⟨(R u113 Z2509 113),Z7020,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z7719,Z3540,Z3540⟩⟩,⟨⟨(R Z776 u111 111),Z4933,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1625,(R Z5769 u48 48),Z1625,Z1625⟩,⟨Z2678,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2678,Z2678⟩,⟨Z3823,Z7834,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4254 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,(R Z5253 u48 48),Z1077,Z1077⟩,⟨Z1959,Z6690,Z1959,Z1959⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7427,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z318,(R Z4604 u48 48),Z318,Z318⟩,⟨(R u90 Z1283 90),Z5386,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6885 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3323,(R Z7601 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z567,(R (R Z4815 u8 8) u87 87),Z567,Z567⟩,⟨(R u90 Z1452 90),(R (R Z5567 u48 48) u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2530 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3598,Z7750,Z3598,Z3598⟩⟩,⟨⟨(R u90 Z923 90),(R Z4962 u22 22),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1673 u94 94),(R Z5832 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2734,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4008 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z5013 u102 102),Z992,Z992⟩,⟨(R u43 Z1789 43),(R (R Z6254 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2843,(R (R Z7358 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z180,(R Z4376 u87 87),Z180,Z180⟩,⟨(R Z1147 u94 94),(R Z5285 u102 102),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2048 u111 111),Z6783,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z3097,Z7479,Z3097,Z3097⟩⟩,⟨⟨Z383,Z4712,Z383,Z383⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5446 u22 22) u102 102),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2314 109),Z6947,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3434,(R Z7654 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u45 Z633 45),(R Z4856 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1514 u94 94),(R Z5698 u48 48),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2614 113),(R Z7138 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,(R (R Z7781 u64 64) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4040 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5193 u22 22),Z1008,Z1008⟩,⟨Z1861,(R Z6458 u94 94),Z1861,Z1861⟩,⟨Z2871,(R (R Z7378 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z206 1),Z4498,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1173,(R (R Z5322 u22 22) u48 48),Z1173,Z1173⟩,⟨(R Z2097 u102 102),Z6813,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R u62 (R Z3182 u46 46) 62) u64 64),(R Z7522 u94 94),(R (R u62 (R Z3182 u46 46) 62) u64 64),(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4772 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R (R Z5473 u22 22) u102 102),Z1408,Z1408⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7000 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3500,Z7676,Z3500,Z3500⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R Z4884 u8 8) u48 48),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1589,(R Z5743 u48 48),Z1589,Z1589⟩,⟨Z2662,Z7232,Z2662,Z2662⟩,⟨Z3719,(R Z7802 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4200 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1036,(R Z5219 u22 22),Z1036,Z1036⟩,⟨Z1888,Z6562,Z1888,Z1888⟩,⟨(R u113 Z2937 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4564,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1245,(R Z5368 u48 48),Z1245,Z1245⟩,⟨(R u43 Z2224 43),Z6864,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 Z3297 127),Z7552,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4795 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1435 u26 26),(R Z5532 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2513 113),Z7027,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3555,(R Z7733 u94 94),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4942,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,(R Z5780 u48 48),Z1636,Z1636⟩,⟨(R u49 Z2688 49),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3830,Z7844,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4276,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5259,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1967 u46 46),Z6727,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u107 Z3041 107),Z7439,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4630 u48 48) u102 102),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1292,(R Z5393 u102 102),Z1292,Z1292⟩,⟨(R u43 (R u42 Z2246 42) 43),(R Z6900 u64 64),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨Z3337,Z7618,Z3337,Z3337⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4822 u8 8) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1457,Z5653,Z1457,Z1457⟩,⟨(R u113 Z2550 113),Z7070,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,Z7759,Z3614,Z3614⟩⟩,⟨⟨Z932,Z4991,Z932,Z932⟩,⟨Z1678,(R Z5863 u48 48),Z1678,Z1678⟩,⟨Z2773,(R (R Z7335 u16 16) u80 80),Z2773,Z2773⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,(R Z5021 u102 102),Z996,Z996⟩,⟨(R u107 Z1819 107),(R (R Z6278 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2850,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z185,(R (R Z4401 u48 48) u87 87),Z185,Z185⟩,⟨Z1153,(R Z5293 u48 48),Z1153,Z1153⟩,⟨Z2055,Z6789,Z2055,Z2055⟩,⟨Z3102,Z7483,Z3102,Z3102⟩⟩,⟨⟨Z391,(R Z4739 u8 8),Z391,Z391⟩,⟨Z1371,(R Z5454 u22 22),Z1371,Z1371⟩,⟨(R u109 Z2322 109),(R Z6958 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R (R Z7659 u64 64) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4863 u8 8) u48 48),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1523 62),(R Z5709 u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2628,(R Z7151 u64 64),Z2628,Z2628⟩,⟨Z3682,(R Z7785 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z1870,Z6486,Z1870,Z1870⟩,⟨Z2878,(R (R Z7383 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z227 65),Z4520,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1210,(R Z5329 u87 87),Z1210,Z1210⟩,⟨(R Z2101 u102 102),Z6824,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u127 Z3242 127),Z7526,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4776 u8 8) u102 102),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1412,(R Z5478 u22 22),Z1412,Z1412⟩,⟨(R u49 Z2490 49),(R Z7004 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3515,Z7683,Z3515,Z3515⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4895 u8 8) u48 48),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,Z5754,Z1604,Z1604⟩,⟨Z2669,(R (R Z7297 u16 16) u80 80),Z2669,Z2669⟩,⟨Z3735,Z7819,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4214,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1041,(R Z5226 u87 87),Z1041,Z1041⟩,⟨(R u109 Z1931 109),(R Z6586 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u90 Z2976 90),Z7405,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z285,(R Z4572 u48 48),Z285,Z285⟩,⟨(R Z1251 u87 87),(R Z5374 u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2229 107),Z6870,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3307,(R Z7560 u64 64),Z3307,Z3307⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4803 u8 8) u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1443 90),(R (R Z5543 u87 87) u102 102),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2517 113),(R Z7033 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R Z7737 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4949,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5797 u48 48),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2713 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3858,(R Z7852 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z149,(R Z4296 u48 48),Z149,Z149⟩,⟨Z1125,Z5265,Z1125,Z1125⟩,⟨Z2006,(R Z6747 u64 64),Z2006,Z2006⟩,⟨Z3067,(R Z7452 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z331,(R Z4653 u48 48),Z331,Z331⟩,⟨(R u90 Z1337 90),(R Z5408 u48 48),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2273 107),(R (R Z6924 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,Z7635,Z3357,Z3357⟩⟩,⟨⟨Z593,(R Z4840 u8 8),Z593,Z593⟩,⟨Z1466,Z5659,Z1466,Z1466⟩,⟨(R u113 Z2554 113),Z7078,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3618,Z7763,Z3618,Z3618⟩⟩,⟨⟨Z962,Z4995,Z962,Z962⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5994 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7339 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z5026,Z1000,Z1000⟩,⟨Z1837,Z6362,Z1837,Z1837⟩,⟨Z2859,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z189,(R Z4412 u87 87),Z189,Z189⟩,⟨Z1158,Z5307,Z1158,Z1158⟩,⟨Z2083,Z6794,Z2083,Z2083⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7502,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4743 u8 8) u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1384,(R Z5460 u22 22),Z1384,Z1384⟩,⟨(R u109 Z2326 109),Z6977,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R Z7666 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u109 Z660 109),(R Z4869 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1574,(R Z5717 u102 102),Z1574,Z1574⟩,⟨Z2646,(R Z7166 u64 64),Z2646,Z2646⟩,⟨Z3707,(R Z7789 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1024,Z5205,Z1024,Z1024⟩,⟨Z1876,Z6518,Z1876,Z1876⟩,⟨Z2885,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z239 65),(R Z4534 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5352,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u42 Z2175 42),Z6843,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R u127 Z3255 127),(R Z7531 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4781 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1420,(R (R Z5489 u22 22) u48 48),Z1420,Z1420⟩,⟨(R u49 Z2505 49),Z7010,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3522,(R Z7696 u64 64),Z3522,Z3522⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4926,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u127 Z1611 127),(R Z5761 u102 102),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2674,(R (R Z7302 u16 16) u80 80),Z2674,Z2674⟩,⟨Z3773,Z7825,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4228,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1065 u22 22),Z5247,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1949,(R Z6626 u64 64),Z1949,Z1949⟩,⟨(R u43 Z3007 43),(R Z7410 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z300,(R Z4592 u102 102),Z300,Z300⟩,⟨(R Z1275 u26 26),Z5379,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2234 107),(R Z6877 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3317,Z7584,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4808 u8 8) u22 22) u48 48),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1448,(R Z5556 u87 87),Z1448,Z1448⟩,⟨Z2522,(R (R Z7053 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3582,Z7743,Z3582,Z3582⟩⟩,⟨⟨(R Z906 u22 22),(R Z4957 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1658,Z5811,Z1658,Z1658⟩,⟨(R u113 Z2720 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3862⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4330 u22 22),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1133,(R Z5272 u48 48),Z1133,Z1133⟩,⟨Z2021,(R (R Z6773 u16 16) u80 80),Z2021,Z2021⟩,⟨(R Z3077 u64 64),(R Z7467 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z344,(R Z4693 u48 48),Z344,Z344⟩,⟨(R u90 Z1347 90),(R (R Z5422 u22 22) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2277 107),Z6932,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3378,(R Z7643 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z607,(R Z4845 u8 8),Z607,Z607⟩,⟨Z1477,Z5669,Z1477,Z1477⟩,⟨(R u113 Z2558 113),Z7091,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,(R Z7768 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z983 u87 87),Z5002,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u42 Z1749 42),Z6054,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u127 Z2815 127),(R (R Z7345 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩,(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4005 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,Z5008,Z989,Z989⟩,⟨(R Z1781 u106 106),Z6154,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R Z2836 u87 87),(R (R Z7354 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z176,(R (R Z4352 u22 22) u48 48),Z176,Z176⟩,⟨(R Z1143 u94 94),(R Z5280 u48 48),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2044 u111 111),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3090,Z7474,Z3090,Z3090⟩⟩,⟨⟨(R Z352 u87 87),(R Z4699 u48 48),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5428 u22 22) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2310 45),Z6942,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3420,Z7650,Z3420,Z3420⟩⟩,⟨⟨(R Z617 u80 80),(R Z4852 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1507,(R Z5683 u102 102),Z1507,Z1507⟩,⟨(R u49 Z2591 49),Z7123,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3654,(R Z7777 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4036 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R Z5047 u48 48),Z1005,Z1005⟩,⟨Z1856,Z6394,Z1856,Z1856⟩,⟨Z2868,(R (R Z7375 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z194,Z4488,Z194,Z194⟩,⟨Z1164,(R Z5318 u22 22),Z1164,Z1164⟩,⟨Z2094,Z6802,Z2094,Z2094⟩,⟨(R u62 Z3176 62),Z7508,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4768 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5468 u22 22) u48 48),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6994,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3495,Z7673,Z3495,Z3495⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4878 u8 8) u48 48) u102 102),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1583,(R Z5729 u102 102),Z1583,Z1583⟩,⟨Z2652,(R (R Z7184 u16 16) u80 80),Z2652,Z2652⟩,⟨Z3715,(R (R Z7795 u64 64) u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1033,(R (R Z5214 u22 22) u102 102),Z1033,Z1033⟩,⟨Z1885,Z6550,Z1885,Z1885⟩,⟨(R u113 Z2921 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4554,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1242,Z5360,Z1242,Z1242⟩,⟨(R u43 Z2214 43),(R Z6851 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7544,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z512,(R (R Z4791 u8 8) u102 102),Z512,Z512⟩,⟨Z1431,(R Z5522 u87 87),Z1431,Z1431⟩,⟨(R u113 Z2510 113),(R Z7021 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,Z7723,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4934,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,Z5770,Z1626,Z1626⟩,⟨Z2679,(R (R Z7307 u16 16) u80 80),Z2679,Z2679⟩,⟨Z3827,Z7837,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4256 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1078,Z5254,Z1078,Z1078⟩,⟨Z1962,Z6694,Z1962,Z1962⟩,⟨(R u107 Z3033 107),Z7429,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z320,Z4608,Z320,Z320⟩,⟨(R u90 Z1284 90),Z5387,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,⟨Z3324,(R (R Z7604 u64 64) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z579,(R (R Z4817 u8 8) u87 87),Z579,Z579⟩,⟨(R u90 Z1453 90),(R (R Z5577 u48 48) u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u49 Z2531 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3601,(R Z7753 u64 64),Z3601,Z3601⟩⟩,⟨⟨(R u90 Z924 90),(R Z4963 u22 22),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5843 u48 48),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u62 Z2742 62),(R (R Z7332 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R Z5016 u48 48),Z993,Z993⟩,⟨Z1807,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1807,Z1807⟩,⟨Z2844,(R (R Z7360 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z181,(R Z4384 u87 87),Z181,Z181⟩,⟨Z1149,(R (R Z5287 u48 48) u102 102),Z1149,Z1149⟩,⟨Z2049,(R Z6784 u94 94),Z2049,Z2049⟩,⟨Z3099,Z7480,Z3099,Z3099⟩⟩,⟨⟨Z385,(R Z4734 u8 8),Z385,Z385⟩,⟨Z1360,(R (R Z5449 u22 22) u48 48),Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6949,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3437,(R Z7655 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u45 Z634 45),(R Z4859 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1515 u94 94),(R Z5699 u48 48),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2616 113),(R Z7140 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3674,(R Z7782 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1009,(R Z5194 u87 87),Z1009,Z1009⟩,⟨Z1862,Z6466,Z1862,Z1862⟩,⟨Z2872,(R (R Z7379 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z221 65),Z4500,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,(R Z5323 u22 22),Z1201,Z1201⟩,⟨(R Z2098 u102 102),Z6819,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u62 (R Z3183 u46 46) 62),Z7523,(R u62 (R Z3183 u46 46) 62),(R u62 (R Z3183 u46 46) 62)⟩⟩,⟨⟨Z455,(R Z4773 u8 8),Z455,Z455⟩,⟨Z1409,(R Z5474 u22 22),Z1409,Z1409⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7001 u94 94),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3501,Z7678,Z3501,Z3501⟩⟩,⟨⟨Z724,(R Z4885 u8 8),Z724,Z724⟩,⟨Z1599,(R Z5744 u48 48),Z1599,Z1599⟩,⟨Z2663,Z7279,Z2663,Z2663⟩,⟨Z3721,Z7803,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1037,(R Z5223 u87 87),Z1037,Z1037⟩,⟨Z1889,(R Z6574 u94 94),Z1889,Z1889⟩,⟨Z2942,Z7399,Z2942,Z2942⟩⟩,⟨⟨Z276,(R Z4569 u48 48),Z276,Z276⟩,⟨Z1246,Z5369,Z1246,Z1246⟩,⟨(R u43 (R Z2225 u41 41) 43),Z6865,(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨(R u127 Z3298 127),Z7553,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4796 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1440 90),(R (R Z5534 u87 87) u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2514 113),Z7028,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3557,(R Z7734 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4943,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1646 u16 16),Z5783,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2694 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3831,(R Z7845 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1094 u87 87),(R Z5260 u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1968 u46 46),(R Z6730 u64 64),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7444 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4632 u48 48) u102 102),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1306,(R Z5394 u102 102),Z1306,Z1306⟩,⟨(R u43 Z2250 43),(R (R Z6917 u16 16) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,Z7619,Z3339,Z3339⟩⟩,⟨⟨Z589,(R (R Z4823 u8 8) u87 87),Z589,Z589⟩,⟨Z1458,Z5654,Z1458,Z1458⟩,⟨(R u113 Z2551 113),Z7074,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,Z7760,Z3615,Z3615⟩⟩,⟨⟨Z936,Z4992,Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5974,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7336 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z5022,Z997,Z997⟩,⟨(R u107 Z1827 107),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2852,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z186,(R (R Z4403 u48 48) u87 87),Z186,Z186⟩,⟨Z1154,Z5295,Z1154,Z1154⟩,⟨Z2061,Z6790,Z2061,Z2061⟩,⟨Z3103,(R Z7485 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z392,(R Z4740 u8 8),Z392,Z392⟩,⟨Z1381,(R Z5455 u22 22),Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z6966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z7660,Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4864 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5712 u48 48),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2639,Z7154,Z2639,Z2639⟩,⟨Z3683,(R (R Z7786 u64 64) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1021,Z5201,Z1021,Z1021⟩,⟨Z1873,(R Z6490 u64 64),Z1873,Z1873⟩,⟨Z2879,(R (R Z7384 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z232 65),(R Z4524 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1219,(R Z5330 u87 87),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6834,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 Z3244 127),Z7527,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4777 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(R (R (R Z5483 u22 22) u48 48) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2491 49),(R Z7006 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3517,(R Z7684 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R Z749 u16 16),(R Z4898 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1605 127),(R Z5756 u48 48),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2671,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2671,Z2671⟩,⟨Z3739,Z7821,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4216,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,(R (R Z5227 u87 87) u102 102),Z1042,Z1042⟩,⟨(R Z1939 u102 102),(R Z6590 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u90 Z2987 90),Z7406,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z287 78),Z4576,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1252 u87 87),Z5375,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2230 107),(R Z6873 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3309,Z7561,Z3309,Z3309⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4804 u8 8) u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1445,(R (R Z5546 u48 48) u87 87),Z1445,Z1445⟩,⟨(R u113 Z2518 113),(R Z7035 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z7738 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z883,(R Z4954 u22 22),Z883,Z883⟩,⟨(R (R Z1650 u16 16) u64 64),Z5799,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2714 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3859⟩⟩,⟨⟨⟨Z155,Z4298,Z155,Z155⟩,⟨Z1127,Z5268,Z1127,Z1127⟩,⟨Z2017,(R (R Z6767 u16 16) u80 80),Z2017,Z2017⟩,⟨(R Z3073 u64 64),(R Z7455 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z333,(R Z4655 u48 48),Z333,Z333⟩,⟨(R u90 Z1341 90),(R Z5409 u48 48),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2274 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3372,Z7636,Z3372,Z3372⟩⟩,⟨⟨Z594,(R (R Z4841 u8 8) u102 102),Z594,Z594⟩,⟨Z1467,(R Z5664 u102 102),Z1467,Z1467⟩,⟨(R u113 Z2555 113),Z7079,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3619,Z7764,Z3619,Z3619⟩⟩,⟨⟨Z970,(R Z4997 u48 48),Z970,Z970⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2787,(R (R Z7340 u16 16) u80 80),Z2787,Z2787⟩,(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4029 u8 8) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,(R (R Z5031 u48 48) u102 102),Z1001,Z1001⟩,⟨Z1841,(R Z6366 u94 94),Z1841,Z1841⟩,⟨(R Z2861 u64 64),(R (R (R Z7368 u16 16) u80 80) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z190,Z4472,Z190,Z190⟩,⟨Z1159,(R (R Z5313 u22 22) u87 87),Z1159,Z1159⟩,⟨Z2084,Z6795,Z2084,Z2084⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7503 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4744 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1385,(R Z5461 u22 22),Z1385,Z1385⟩,⟨(R u109 Z2327 109),Z6978,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3488,Z7667,Z3488,Z3488⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4871 u8 8) u48 48),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R Z5720 u48 48),Z1575,Z1575⟩,⟨Z2647,Z7167,Z2647,Z2647⟩,⟨Z3708,(R (R Z7790 u64 64) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R Z5210 u22 22),Z1027,Z1027⟩,⟨Z1879,Z6522,Z1879,Z1879⟩,⟨Z2886,(R (R Z7388 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z244,(R Z4535 u48 48),Z244,Z244⟩,⟨Z1238,Z5353,Z1238,Z1238⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),Z6844,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7533 u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4784 u8 8) u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1421,(R (R Z5499 u22 22) u48 48),Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R Z7015 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3524,(R Z7701 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4928,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u127 Z1614 127),(R (R Z5763 u48 48) u102 102),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2675,(R (R Z7303 u16 16) u80 80),Z2675,Z2675⟩,⟨Z3774,(R Z7829 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4236 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1067 u22 22),Z5248,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1953,Z6646,Z1953,Z1953⟩,⟨(R u43 Z3009 43),Z7418,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z314,(R Z4601 u48 48),Z314,Z314⟩,⟨(R Z1276 u26 26),(R Z5382 u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2238 107),Z6878,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,Z7593,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4809 u8 8) u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1449,(R (R Z5559 u87 87) u102 102),Z1449,Z1449⟩,⟨(R u49 Z2525 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,Z7744,Z3585,Z3585⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4958 u22 22) u102 102),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1660,(R (R Z5818 u48 48) u102 102),Z1660,Z1660⟩,⟨(R u113 Z2725 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3863⟩⟩,⟨⟨⟨Z172,(R Z4332 u22 22),Z172,Z172⟩,⟨Z1134,Z5273,Z1134,Z1134⟩,⟨Z2022,(R (R Z6774 u16 16) u80 80),Z2022,Z2022⟩,⟨(R Z3078 u64 64),Z7468,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4694 u48 48),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1348 90),(R (R (R Z5423 u22 22) u87 87) u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2278 107),Z6934,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3382,Z7644,Z3382,Z3382⟩⟩,⟨⟨(R Z612 u80 80),(R Z4846 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1489,Z5673,Z1489,Z1489⟩,⟨Z2574,Z7102,Z2574,Z2574⟩,⟨Z3641,(R Z7770 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R Z984 u87 87),Z5003,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1754,Z6062,Z1754,Z1754⟩,⟨(R u127 Z2818 127),(R (R Z7347 u16 16) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩,(R (R Z3996 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4006 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z5009,Z990,Z990⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z6166 u64 64),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2840,(R (R Z7356 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z178,(R Z4356 u22 22),Z178,Z178⟩,⟨(R Z1145 u94 94),Z5281,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2046 u111 111),Z6779,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3095,Z7475,Z3095,Z3095⟩⟩,⟨⟨Z380,(R Z4700 u48 48),Z380,Z380⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5443 u22 22),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u45 Z2311 45),Z6943,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3432,(R Z7651 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z618,(R (R Z4854 u8 8) u48 48),Z618,Z618⟩,⟨Z1510,(R Z5688 u48 48),Z1510,Z1510⟩,⟨(R u113 Z2602 113),(R Z7128 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3656,(R Z7778 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4038 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z5048 u48 48),Z1006,Z1006⟩,⟨Z1858,Z6450,Z1858,Z1858⟩,⟨Z2869,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z195 1),(R Z4494 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z5319 u22 22) u102 102),Z1167,Z1167⟩,⟨Z2095,Z6803,Z2095,Z2095⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R Z7511 u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4769 u8 8) u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z5469 u22 22),Z1397,Z1397⟩,⟨Z2478,Z6995,Z2478,Z2478⟩,⟨Z3496,Z7674,Z3496,Z3496⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (R Z4879 u8 8) u102 102),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1584,(R Z5733 u48 48),Z1584,Z1584⟩,⟨Z2659,(R (R Z7186 u16 16) u80 80),Z2659,Z2659⟩,⟨Z3716,(R (R Z7796 u64 64) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4190,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R (R Z5217 u22 22) u48 48),Z1034,Z1034⟩,⟨Z1886,Z6554,Z1886,Z1886⟩,⟨(R u113 Z2924 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4556,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1243,Z5363,Z1243,Z1243⟩,⟨(R u43 Z2222 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 Z3295 127),(R Z7545 u64 64),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4792 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1432,(R (R Z5527 u48 48) u87 87),Z1432,Z1432⟩,⟨(R u113 Z2511 113),Z7025,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,Z7724,Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4937 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,Z5771,Z1627,Z1627⟩,⟨Z2680,(R (R Z7308 u16 16) u80 80),Z2680,Z2680⟩,⟨Z3828,Z7838,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4258 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1089 u87 87),Z5255,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1964 u46 46),Z6716,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u107 Z3035 107),Z7431,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z321 u8 8),Z4610,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u90 Z1286 90),(R Z5390 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 (R u42 Z2244 42) 43),Z6889,(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4818 u8 8) u87 87) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1454 90),(R (R Z5578 u48 48) u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u49 Z2532 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3602,Z7754,Z3602,Z3602⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4971 u87 87) u102 102),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5844 u48 48),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u62 Z2748 62),(R (R Z7333 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z5017,Z994,Z994⟩,⟨(R u107 Z1815 107),(R (R Z6270 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2846,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z182,(R Z4388 u87 87),Z182,Z182⟩,⟨Z1151,(R Z5288 u102 102),Z1151,Z1151⟩,⟨Z2050,Z6786,Z2050,Z2050⟩,⟨Z3100,Z7481,Z3100,Z3100⟩⟩,⟨⟨Z386,(R Z4735 u8 8),Z386,Z386⟩,⟨Z1362,(R Z5450 u22 22),Z1362,Z1362⟩,⟨(R u109 Z2316 109),(R Z6950 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3439,(R Z7656 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4860 u8 8) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),Z5702,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2617 113),(R Z7143 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3675,(R Z7783 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1014,Z5196,Z1014,Z1014⟩,⟨Z1863,Z6470,Z1863,Z1863⟩,⟨Z2876,(R (R Z7381 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z225 65),Z4516,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1206,(R Z5324 u22 22),Z1206,Z1206⟩,⟨(R Z2099 u102 102),Z6822,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u127 Z3239 127),Z7524,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z459,(R Z4774 u8 8),Z459,Z459⟩,⟨Z1410,(R (R Z5476 u22 22) u48 48),Z1410,Z1410⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7002 u94 94),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩,⟨⟨(R Z746 u16 16),(R Z4886 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,Z5747,Z1601,Z1601⟩,⟨Z2665,(R (R Z7293 u16 16) u80 80),Z2665,Z2665⟩,⟨Z3722,(R Z7811 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨Z1038,(R Z5224 u87 87),Z1038,Z1038⟩,⟨Z1890,(R Z6578 u94 94),Z1890,Z1890⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z281 78),(R Z4570 u48 48),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1247,Z5370,Z1247,Z1247⟩,⟨(R u107 Z2226 107),(R Z6868 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 Z3299 127),Z7557,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1441 90),(R (R Z5537 u48 48) u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2515 113),(R Z7030 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,(R Z7735 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4944 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1647 u64 64),(R (R Z5791 u48 48) u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2708 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3832,(R Z7848 u64 64),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z139,(R Z4293 u48 48),Z139,Z139⟩,⟨Z1122,Z5261,Z1122,Z1122⟩,⟨(R Z1969 u46 46),Z6733,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7445,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z328,(R Z4636 u102 102),Z328,Z328⟩,⟨(R u90 Z1335 90),(R Z5398 u48 48),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2251 43),(R (R Z6920 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3351,Z7624,Z3351,Z3351⟩⟩,⟨⟨(R Z590 u16 16),(R Z4838 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1459,(R Z5655 u102 102),Z1459,Z1459⟩,⟨(R u113 Z2552 113),Z7075,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3616,Z7761,Z3616,Z3616⟩⟩,⟨⟨Z941,Z4993,Z941,Z941⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5986,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7337 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4018 u8 8) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z5024 u48 48),Z998,Z998⟩,⟨(R u107 Z1828 107),Z6354,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2853,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z187,(R (R Z4404 u48 48) u87 87),Z187,Z187⟩,⟨Z1155,(R Z5303 u48 48),Z1155,Z1155⟩,⟨Z2080,(R Z6792 u64 64),Z2080,Z2080⟩,⟨Z3104,(R Z7487 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z395,(R Z4741 u8 8),Z395,Z395⟩,⟨Z1382,(R (R Z5456 u22 22) u102 102),Z1382,Z1382⟩,⟨(R u109 Z2324 109),Z6972,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z7662,Z3464,Z3464⟩⟩,⟨⟨(R u109 Z657 109),(R Z4865 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5713,Z1572,Z1572⟩,⟨Z2642,Z7163,Z2642,Z2642⟩,⟨Z3684,(R Z7787 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1022,(R Z5203 u48 48),Z1022,Z1022⟩,⟨Z1874,Z6494,Z1874,Z1874⟩,⟨Z2880,(R (R Z7385 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z233 65),Z4528,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5332 u87 87) u102 102),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6839 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 Z3246 127),Z7528,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4779 u8 8) u48 48),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1418,(R (R Z5484 u22 22) u102 102),Z1418,Z1418⟩,⟨(R u49 Z2495 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3519,(R Z7687 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z750,(R Z4922 u22 22),Z750,Z750⟩,⟨(R u127 Z1608 127),Z5757,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2672,(R (R Z7300 u16 16) u80 80),Z2672,Z2672⟩,⟨Z3756,Z7823,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1063 u22 22),(R (R Z5230 u48 48) u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1944,(R Z6594 u94 94),Z1944,Z1944⟩,⟨(R (R Z2993 u106 106) u126 126),Z7407,(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4578,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1253,(R Z5377 u48 48),Z1253,Z1253⟩,⟨(R u107 Z2232 107),Z6874,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3310,(R Z7563 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4805 u8 8) u22 22) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1446,(R (R Z5554 u48 48) u87 87),Z1446,Z1446⟩,⟨(R u113 Z2519 113),(R Z7036 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3577,(R Z7739 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4955 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5807 u48 48),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2718 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩⟩,⟨⟨⟨Z161,Z4300,Z161,Z161⟩,⟨Z1128,(R Z5269 u102 102),Z1128,Z1128⟩,⟨Z2018,(R (R Z6769 u16 16) u80 80),Z2018,Z2018⟩,⟨(R Z3074 u64 64),(R Z7456 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z335,(R Z4656 u48 48),Z335,Z335⟩,⟨(R u90 Z1342 90),Z5412,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2275 107),(R (R Z6929 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,Z7637,Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4842 u8 8),Z599,Z599⟩,⟨Z1468,(R Z5667 u48 48),Z1468,Z1468⟩,⟨(R u113 Z2556 113),(R Z7081 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,(R Z7765 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z971,Z4998,Z971,Z971⟩,⟨Z1731,Z6022,Z1731,Z1731⟩,⟨Z2797,(R (R Z7341 u16 16) u80 80),Z2797,Z2797⟩,(R Z3975 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4030 u8 8) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,(R Z5032 u102 102),Z1002,Z1002⟩,⟨Z1849,Z6374,Z1849,Z1849⟩,⟨(R Z2864 u64 64),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z191,Z4476,Z191,Z191⟩,⟨Z1160,(R Z5315 u22 22),Z1160,Z1160⟩,⟨Z2085,Z6796,Z2085,Z2085⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7504,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4746 u8 8) u48 48),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1388,(R Z5464 u22 22),Z1388,Z1388⟩,⟨(R (R u109 Z2328 109) u111 111),Z6979,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3489,Z7668,Z3489,Z3489⟩⟩,⟨⟨(R u109 Z664 109),(R Z4872 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1577,Z5721,Z1577,Z1577⟩,⟨Z2648,(R Z7171 u64 64),Z2648,Z2648⟩,⟨Z3710,(R Z7791 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4101 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z5211 u22 22),Z1029,Z1029⟩,⟨Z1881,Z6526,Z1881,Z1881⟩,⟨Z2887,(R (R Z7389 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z247,(R Z4536 u48 48),Z247,Z247⟩,⟨Z1239,Z5354,Z1239,Z1239⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),(R Z6847 u64 64),(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7534 u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4787 u8 8),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1422,(R (R Z5500 u22 22) u48 48),Z1422,Z1422⟩,⟨(R u113 Z2507 113),Z7016,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3525,Z7708,Z3525,Z3525⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4929 u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u127 Z1617 127),(R Z5764 u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2676,(R (R Z7304 u16 16) u80 80),Z2676,Z2676⟩,⟨Z3800,(R Z7832 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4240,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1068,Z5249,Z1068,Z1068⟩,⟨Z1955,Z6674,Z1955,Z1955⟩,⟨(R u43 Z3015 43),Z7424,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z315,(R Z4602 u48 48),Z315,Z315⟩,⟨(R Z1279 u26 26),Z5383,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2239 107),(R Z6880 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3321,(R Z7596 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z559,(R (R Z4810 u8 8) u22 22),Z559,Z559⟩,⟨(R u90 Z1450 90),(R (R (R Z5561 u48 48) u87 87) u102 102),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u49 Z2526 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z7747 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u90 Z920 90),(R Z4959 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1669,(R (R Z5828 u48 48) u102 102),Z1669,Z1669⟩,⟨(R u113 Z2726 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3864⟩⟩,⟨⟨⟨Z173,(R (R Z4340 u22 22) u102 102),Z173,Z173⟩,⟨Z1137,Z5274,Z1137,Z1137⟩,⟨Z2025,(R (R Z6775 u16 16) u80 80),Z2025,Z2025⟩,⟨Z3083,Z7469,Z3083,Z3083⟩⟩,⟨⟨(R Z349 u87 87),(R Z4695 u48 48),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1349 90),(R (R Z5424 u22 22) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2294 u106 106),Z6938,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3388,Z7647,Z3388,Z3388⟩⟩,⟨⟨(R Z613 u80 80),(R Z4849 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1490,(R Z5675 u48 48),Z1490,Z1490⟩,⟨(R u49 Z2576 49),(R Z7106 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,(R Z7772 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R Z985 u87 87),(R Z5004 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z6066 u94 94),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u127 Z2821 127),(R (R Z7349 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩,(R Z4002 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25131 ok25131)
