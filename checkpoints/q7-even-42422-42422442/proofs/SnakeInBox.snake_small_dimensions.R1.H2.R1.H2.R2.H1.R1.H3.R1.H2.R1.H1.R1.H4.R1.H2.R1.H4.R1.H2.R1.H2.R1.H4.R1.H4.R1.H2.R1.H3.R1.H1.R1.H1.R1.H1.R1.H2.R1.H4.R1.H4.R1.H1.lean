import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s13751 : Store4 := (node (node (node (node (node (lf 90117) (lf 16308986035) (lf 1117024664621449384) (lf 94567664025616)) (node (lf 1206988890263601156) (lf 12953559217) (lf 132506789224625) (lf 139650460008506)) (node (lf 10671579283) (lf 15101206735) (lf 1139544861982818492) (lf 1098992669026058320)) (node (lf 128104447385737) (lf 1585320401457348688) (lf 3506497) (lf 128104447385737))) (node (node (lf 4630683653) (lf 11437512784544503578646) (lf 13429734148749317144620) (lf 105562780467216)) (node (lf 927828394321764490) (lf 7046995977) (lf 16712114389) (lf 139654083887216)) (node (lf 8191210140077751713934) (lf 9003002017000365523092) (lf 3547567) (lf 12617924658)) (node (lf 24741897609229) (lf 1990885) (lf 3424599) (lf 24741897609229))) (node (node (lf 9597689991) (lf 105015911276715) (lf 132507192058063) (lf 131952670539816)) (node (lf 97316511015053) (lf 15906611409) (lf 206716307161204) (lf 116011228725310)) (node (lf 1324114368224616454) (lf 1007709) (lf 3522841) (lf 1324114368224616454)) (node (lf 130304812916909) (lf 15638241445) (lf 3309933) (lf 130304812916909))) (node (node (lf 1138699) (lf 69823350956087) (lf 62129722695761) (lf 2064508)) (node (lf 1243039678052057092) (lf 100949364644900102929432590) (lf 17114816747) (lf 855771899526365196)) (node (lf 57727112224777) (lf 8389369941) (lf 3162411) (lf 57727112224777)) (node (lf 62125695639569) (lf 16577847527) (lf 3539321) (lf 62125695639569)))) (node (node (node (lf 1138821) (lf 12685041813) (lf 7449960491) (lf 105562780467216)) (node (lf 1171471) (lf 1459221260487139332) (lf 1085497268139327664) (lf 138551351017536)) (node (lf 12550627467) (lf 16175079633) (lf 14093884494345342271550) (lf 8560036937906308562980)) (node (lf 15637749897) (lf 193520556818512) (lf 3227973) (lf 15637749897))) (node (node (lf 11074084997) (lf 9076653868811560468630) (lf 132507057823917) (lf 9150666003643397701648)) (node (lf 26939175854093) (lf 1477237857751449608) (lf 2023543) (lf 94569274638376)) (node (lf 123708011454609) (lf 12618104422855913029654) (lf 3293453) (lf 15570796648)) (node (lf 59926672416805) (lf 133056612319460) (lf 3375457) (lf 59926672416805))) (node (node (lf 13355835527) (lf 12953559227) (lf 1144046262788374758) (lf 100067101294636)) (node (lf 97317584773263) (lf 15906414733) (lf 16712114409) (lf 1540191)) (node (lf 126455112851590) (lf 1007643) (lf 3490079) (lf 126455112851590)) (node (lf 130304812884109) (lf 16443547813) (lf 3375473) (lf 130304812884109))) (node (node (lf 2885804043) (lf 140200686117023) (lf 13577312605488510795824) (lf 113261912113206)) (node (lf 10671546515) (lf 8781650092566125297862) (lf 9372081034555501134010) (lf 855771900063236116)) (node (lf 92919941079177) (lf 1810645) (lf 3326251) (lf 92919941079177)) (node (lf 11216124826914660876304) (lf 15503777959) (lf 3391869) (lf 11216124826914660876304)))) (node (node (node (lf 872488965) (lf 2007229) (lf 15906726059) (lf 131951059927056)) (node (lf 87420906365067) (lf 15503843527) (lf 68727597867093) (lf 138552290541646)) (node (lf 10551960982613777399830) (lf 696403) (lf 1148555359906676926) (lf 96768163708966)) (node (lf 128655344107691) (lf 1013431976714764448) (lf 3457353) (lf 128655344107691))) (node (node (lf 11074183301) (lf 2040001) (lf 9298240007368016167084) (lf 105563719991326)) (node (lf 26939175837705) (lf 1925323) (lf 8523800631) (lf 105565330604086)) (node (lf 123158188531856) (lf 1777815) (lf 3326223) (lf 127557308317776)) (node (lf 97318390292621) (lf 7852630117) (lf 3490145) (lf 97318390292621))) (node (node (lf 139273) (lf 16980123837) (lf 1144045712696983758) (lf 1490998)) (node (lf 114908697043081) (lf 1062963874826322060) (lf 8389615675) (lf 8560027915313891016712)) (node (lf 26940786663461) (lf 1810587) (lf 3227941) (lf 26940786663461)) (node (lf 8707709976289488437388) (lf 7047274535) (lf 3482023) (lf 8707709976289488437388))) (node (node (lf 10403045515) (lf 140200551833759) (lf 132507192107217) (lf 138550679928886)) (node (lf 12282159239) (lf 1712209) (lf 1711436586065756252) (lf 11409817642)) (node (lf 128104984289447) (lf 778319) (lf 3326257) (lf 128104984289447)) (node (lf 864788446778294416) (lf 8121032745) (lf 3359103) (lf 864788446778294416)))) (node (node (node (lf 1409392645) (lf 1499191) (lf 16846250155) (lf 92368640737296)) (node (lf 113810124955787) (lf 4765294601) (lf 139104933028069) (lf 139652204838996)) (node (lf 105014166282383) (lf 64327135043605) (lf 3227907) (lf 97868346441776)) (node (lf 1417261) (lf 876647) (lf 3457359) (lf 1417261))) (node (node (lf 2617319431) (lf 105016045559979) (lf 13503521126143666995278) (lf 138549069316126)) (node (lf 10035389090457605750792) (lf 15906463941) (lf 17114783975) (lf 131954281152576)) (node (lf 1315106069726666756) (lf 15101272277) (lf 3293461) (lf 1315106069726666756)) (node (lf 130303739125901) (lf 6778560549) (lf 3228009) (lf 130303739125901))) (node (node (lf 756683911430455428) (lf 35738356244535) (lf 62129856946225) (lf 1736788)) (node (lf 7674638247921714299016) (lf 61028331806735) (lf 16980599027) (lf 96766150443016)) (node (lf 57727649128487) (lf 2056347) (lf 3211559) (lf 57727649128487)) (node (lf 62126769446957) (lf 16040927463) (lf 3424633) (lf 62126769446957))) (node (node (lf 1155085) (lf 21475369022) (lf 132507191877809) (lf 116560715481146)) (node (lf 1269787) (lf 62127843434513) (lf 1139548161054703836) (lf 127555966599272)) (node (lf 97318121808009) (lf 1827023) (lf 3424567) (lf 97318121808009)) (node (lf 8855301943827363070096) (lf 9150666052579048063144) (lf 3506559) (lf 8855301943827363070096))))) (node (node (node (node (lf 90119) (lf 1548467) (lf 7449976939) (lf 1179664)) (node (lf 1206988890464952324) (lf 12953559201) (lf 1085498367919587536) (lf 113262583201856)) (node (lf 10671579275) (lf 16174948559) (lf 14093884496544902529118) (lf 1099005863165591656)) (node (lf 11879653513) (lf 1585320401457348688) (lf 3522881) (lf 11879653513))) (node (node (lf 4630814725) (lf 11437512784544503480342) (lf 13429788191944845590572) (lf 116557896908816)) (node (lf 927828394321764486) (lf 7047094281) (lf 16980549861) (lf 138555109113976)) (node (lf 106113677910161) (lf 974919) (lf 3178765) (lf 12752224318)) (node (lf 59926403964965) (lf 1925351) (lf 3490135) (lf 59926403964965))) (node (node (lf 10134560903) (lf 138001260109995) (lf 140203907735759) (lf 136350717116456)) (node (lf 88520417992841) (lf 15906513037) (lf 206716307161192) (lf 1826976)) (node (lf 10847144912192706764806) (lf 680011) (lf 3359007) (lf 10847144912192706764806)) (node (lf 130304007577741) (lf 15906676933) (lf 3342701) (lf 130304007577741))) (node (node (lf 1006739467) (lf 69823350956063) (lf 62129722695729) (lf 2080894)) (node (lf 14295408773) (lf 100949364644899552838074382) (lf 17114816699) (lf 96766418878476)) (node (lf 57727649128457) (lf 15101305045) (lf 3195179) (lf 57727649128457)) (node (lf 62126769446929) (lf 16040911047) (lf 3187075) (lf 62126769446929)))) (node (node (node (lf 1204357) (lf 16443220147) (lf 16040960235) (lf 113259361976336)) (node (lf 43432789811215) (lf 14295801989) (lf 7852679219) (lf 139650862661696)) (node (lf 837756402512576650) (lf 15101206673) (lf 115457101795695841518534718) (lf 8560081973902582349860)) (node (lf 8560081976655523119240) (lf 123709622460577) (lf 3293509) (lf 8560081976655523119240))) (node (node (lf 13221568645) (lf 1581239) (lf 16980517101) (lf 94568603549726)) (node (lf 44531361898509) (lf 1477237857751433224) (lf 8523817079) (lf 105564391079976)) (node (lf 105563922088080) (lf 1777875) (lf 3326221) (lf 15839232108)) (node (lf 59926672416781) (lf 1876069) (lf 3408225) (lf 59926672416781))) (node (node (lf 11208417415) (lf 12685107373) (lf 1080995317913796814) (lf 131952938975276)) (node (lf 114909770817679) (lf 15906611341) (lf 16712016089) (lf 1827004)) (node (lf 1035927981128999046) (lf 104576584825608356753915930) (lf 3522847) (lf 1035927981128999046)) (node (lf 8707709976289488486564) (lf 15369543845) (lf 3408241) (lf 8707709976289488486564))) (node (node (lf 5033287691) (lf 105015911309471) (lf 13577312605488242360368) (lf 116560447045686)) (node (lf 12282159251) (lf 8191291231262545068174) (lf 2072701) (lf 12617678868)) (node (lf 128104447402149) (lf 16980353237) (lf 3178801) (lf 128104447402149)) (node (lf 132503030833321) (lf 1908841) (lf 3416479) (lf 132503030833321)))) (node (node (node (lf 1409359877) (lf 1351829) (lf 16846282987) (lf 136349106503696)) (node (lf 113809185431691) (lf 13893165191) (lf 139104933028083) (lf 139651802185806)) (node (lf 10551960982613777399822) (lf 1745107) (lf 1148553160883421374) (lf 12617826342)) (node (lf 128654404575370) (lf 1013431976714698912) (lf 3539273) (lf 128654404575370))) (node (node (lf 13221798021) (lf 2039977) (lf 1957999) (lf 113260301500446)) (node (lf 44531361882121) (lf 1663115) (lf 17114800375) (lf 131953610063926)) (node (lf 1315075283132653572) (lf 2023623) (lf 3375377) (lf 134154378182736)) (node (lf 130304007577771) (lf 7315693637) (lf 3514795) (lf 130304007577771))) (node (node (lf 335881) (lf 16980091053) (lf 1974385) (lf 1523770)) (node (lf 97317584773257) (lf 1062970472298791052) (lf 8523833459) (lf 6494001586253917896712)) (node (lf 22542605918217) (lf 2056415) (lf 3309861) (lf 22542605918217)) (node (lf 1450033) (lf 7449927719) (lf 3252619) (lf 1450033))) (node (node (lf 11476787339) (lf 1581121) (lf 132507192107185) (lf 139650191573046)) (node (lf 18790662164) (lf 6510223439) (lf 1711436586065690716) (lf 11812470832)) (node (lf 11342766217) (lf 1040479) (lf 3195187) (lf 11342766217)) (node (lf 1080961228892078224) (lf 108807751488355205487820840) (lf 3383707) (lf 1080961228892078224)))) (node (node (node (lf 2483134469) (lf 34638307680295) (lf 15772246187) (lf 8855193839290336739344)) (node (lf 113810124955783) (lf 5436399625) (lf 139104933028053) (lf 136354475212896)) (node (lf 8191210140627843104918) (lf 12544308438262509879364) (lf 3252619) (lf 12617908272)) (node (lf 26941055131685) (lf 1594336947366314084) (lf 3391829) (lf 26941055131685))) (node (node (lf 2617368583) (lf 103916399648939) (lf 140203907735787) (lf 139648580960286)) (node (lf 10035389090457605734408) (lf 13624713357) (lf 17114783927) (lf 136352327729216)) (node (lf 1026915284316102788) (lf 16711885013) (lf 3424537) (lf 1026915284316102788)) (node (lf 97318390243469) (lf 15906709733) (lf 3178861) (lf 97318390243469))) (node (node (lf 92368171745412) (lf 35738356244511) (lf 62129856913489) (lf 1835104)) (node (lf 7674638256168252850312) (lf 100949364644900102929465414) (lf 16980599019) (lf 12617580552)) (node (lf 57727112241161) (lf 9224371956932425629850) (lf 3227943) (lf 57727112241161)) (node (lf 62125695672337) (lf 16577798375) (lf 3449251) (lf 62125695672337))) (node (node (lf 9887652990688889487364) (lf 175926223028272) (lf 132507057856721) (lf 123157785346106)) (node (lf 2080595987) (lf 7584096337) (lf 1139548161054703804) (lf 1540256)) (node (lf 128104984289445) (lf 2089183) (lf 3350935) (lf 128104984289445)) (node (lf 1378133375436873746) (lf 1080992019110461608) (lf 3539327) (lf 1378133375436873746))))) (node (node (node (node (lf 1161938600137375748) (lf 1466533) (lf 8255283307) (lf 100065222246416)) (node (lf 11611021453) (lf 12953460897) (lf 1085498367919390896) (lf 131954281152576)) (node (lf 12550660251) (lf 14027448465) (lf 14093884496544902398014) (lf 15570567272)) (node (lf 15637815465) (lf 193520556818524) (lf 3547567) (lf 15637815465))) (node (node (lf 9463472261) (lf 12282388647) (lf 16175177963) (lf 131951059927056)) (node (lf 1187857) (lf 1477237857751449668) (lf 16980549845) (lf 139654620758136)) (node (lf 123705863954577) (lf 581655) (lf 3195149) (lf 13154877508)) (node (lf 59926403964941) (lf 1990887) (lf 3359067) (lf 59926403964941))) (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 140203773485263) (lf 139649252048936)) (node (lf 97316511015049) (lf 15906611397) (lf 206716307144808) (lf 1540179)) (node (lf 100066833784966) (lf 1007691) (lf 3440927) (lf 100066833784966)) (node (lf 130304812884133) (lf 15906676901) (lf 3162479) (lf 130304812884133))) (node (node (lf 2885787659) (lf 69823216705591) (lf 62129722499121) (lf 102266795671606)) (node (lf 253975) (lf 131405666967695) (lf 16846315707) (lf 12617613324)) (node (lf 97318121824421) (lf 1843421) (lf 3244331) (lf 97318121824421)) (node (lf 11215908654132547092496) (lf 16040911015) (lf 3219847) (lf 11215908654132547092496)))) (node (node (node (lf 1138823) (lf 1548453) (lf 16846266603) (lf 116557896908816)) (node (lf 9961376916589078724614) (lf 125358554259588) (lf 9224480056519836713138) (lf 131955220676686)) (node (lf 1302559) (lf 16174948497) (lf 1148555360443678942) (lf 12617809956)) (node (lf 1342104577746755594) (lf 1013431976714764496) (lf 3375433) (lf 1342104577746755594))) (node (node (lf 11074117765) (lf 1499305) (lf 16175177901) (lf 1294366)) (node (lf 26939175854089) (lf 1663051) (lf 8121147447) (lf 100067101294636)) (node (lf 123158188531870) (lf 1777863) (lf 3162383) (lf 15973449838)) (node (lf 59926403915789) (lf 7315726437) (lf 3440993) (lf 59926403915789))) (node (node (lf 13356032135) (lf 16980091067) (lf 1144046262788374734) (lf 136350985551916)) (node (lf 114910844559503) (lf 1062970472298791108) (lf 2056315) (lf 6125057697579801018376)) (node (lf 126456052375686) (lf 1810635) (lf 3178789) (lf 126456052375686)) (node (lf 8707655931444491223180) (lf 1892455) (lf 3441009) (lf 8707655931444491223180))) (node (node (lf 9597722763) (lf 140200551866551) (lf 13577312604388730732592) (lf 131953610063926)) (node (lf 10671546503) (lf 8781650092566125297806) (lf 68727732084845) (lf 855774099891798052)) (node (lf 11879653543) (lf 2072797) (lf 3211569) (lf 11879653543)) (node (lf 132503030833297) (lf 8121098345) (lf 3441021) (lf 132503030833297)))) (node (node (node (lf 2483101701) (lf 2007205) (lf 16040943819) (lf 138548129792016)) (node (lf 87420906365063) (lf 126457663250566) (lf 16712114419) (lf 131955623329876)) (node (lf 10551960982613777367054) (lf 1990867) (lf 9408965512754617893054) (lf 96768432144426)) (node (lf 1053944578930204810) (lf 843877) (lf 3359055) (lf 1053944578930204810))) (node (node (lf 1105927) (lf 1531963) (lf 69826572574799) (lf 131951999451166)) (node (lf 44533509398541) (lf 15772278987) (lf 17114783987) (lf 136351656640566)) (node (lf 10773348923201055662084) (lf 2023575) (lf 3440913) (lf 10773348923201055662084)) (node (lf 95119232770189) (lf 7315693605) (lf 3539297) (lf 95119232770189))) (node (node (lf 756683911430455428) (lf 1135012671898730668) (lf 62129856946281) (lf 1572928)) (node (lf 114910844559497) (lf 1062970472298741900) (lf 8523833403) (lf 8560036922513145774088)) (node (lf 57727112241189) (lf 2056403) (lf 3326245) (lf 57727112241189)) (node (lf 35737416605737) (lf 7986798631) (lf 3375481) (lf 35737416605737))) (node (node (lf 11476885643) (lf 175926223028272) (lf 132507192074449) (lf 105565599039546)) (node (lf 18790662152) (lf 7583965263) (lf 139105067180221) (lf 855781796473192498)) (node (lf 128104447402121) (lf 778271) (lf 3227955) (lf 128104447402121)) (node (lf 1080969475564863632) (lf 132506789388457) (lf 3441023) (lf 1080969475564863632)))) (node (node (node (lf 4630618117) (lf 30239992635415) (lf 1941613) (lf 9150341744470226436112)) (node (lf 711647915559436422) (lf 7047094341) (lf 16980582645) (lf 136355548954736)) (node (lf 8191210140627843104910) (lf 9003002018649834406084) (lf 3318163) (lf 104465416306736)) (node (lf 26941055131661) (lf 1892581) (lf 3490133) (lf 26941055131661))) (node (node (lf 2617434119) (lf 138001394393267) (lf 132507192090831) (lf 1376296)) (node (lf 79724190736521) (lf 15906513093) (lf 2039929) (lf 139650862661696)) (node (lf 1324087979945549830) (lf 16711950553) (lf 3473689) (lf 1324087979945549830)) (node (lf 130304007577765) (lf 16443580645) (lf 3195245) (lf 130304007577765))) (node (node (lf 92368641532038) (lf 69823350956091) (lf 62129856913457) (lf 1966192)) (node (lf 3422724115) (lf 100948774286038799349235726) (lf 16980598971) (lf 114358336749576)) (node (lf 26940786647049) (lf 6510321749) (lf 3309863) (lf 26940786647049)) (node (lf 35737416572945) (lf 15638257863) (lf 3473785) (lf 35737416572945))) (node (node (lf 1206973497100812292) (lf 175926223028272) (lf 132507057856689) (lf 131953878499386)) (node (lf 2080595979) (lf 6510223377) (lf 1139548161054572732) (lf 882809991307231294)) (node (lf 11342749833) (lf 1826975) (lf 3375425) (lf 11342749833)) (node (lf 1378164162030886930) (lf 1117020816129425576) (lf 86871082516496) (lf 1378164162030886930))))) (node (node (node (node (lf 1106053) (lf 2007219) (lf 7315742763) (lf 102264245534736)) (node (lf 774698310208405636) (lf 1613893) (lf 1085498367650955440) (lf 136352327729216)) (node (lf 12550627475) (lf 132506252353743) (lf 14093884496544365527102) (lf 6494001601647080685604)) (node (lf 128104984289417) (lf 1585320401457348688) (lf 3178821) (lf 128104984289417))) (node (node (lf 10000343173) (lf 12819292327) (lf 16175177957) (lf 8855446040869469945872)) (node (lf 9346855575561) (lf 1477224662940811272) (lf 9298276040563618513108) (lf 139654889193596)) (node (lf 123708011454623) (lf 974871) (lf 3244301) (lf 13960183888)) (node (lf 26941055082509) (lf 1990891) (lf 3318163) (lf 26941055082509))) (node (node (lf 11208351879) (lf 9224227823600260169882) (lf 140203773452495) (lf 1409068)) (node (lf 114908697059465) (lf 14832672909) (lf 136905641238745) (lf 1728700)) (node (lf 126456052383911) (lf 614427) (lf 3473695) (lf 126456052383911)) (node (lf 130303739076749) (lf 16443547845) (lf 3342703) (lf 130303739076749))) (node (node (lf 1812062219) (lf 106115691405471) (lf 62129454063665) (lf 105565330604086)) (node (lf 450583) (lf 131405532684431) (lf 16846250171) (lf 12617629710)) (node (lf 11342766245) (lf 16980386013) (lf 3309867) (lf 11342766245)) (node (lf 11216124835161333661736) (lf 16577781927) (lf 3375485) (lf 11216124835161333661736)))) (node (node (node (lf 80273610948740) (lf 1548437) (lf 15906726091) (lf 123154966773776)) (node (lf 9961593089371192508422) (lf 647239) (lf 2007157) (lf 136353267253326)) (node (lf 10551960965571011592206) (lf 1080987069898670224) (lf 1148555360443547838) (lf 8560081975002093977638)) (node (lf 1342130966025822218) (lf 8302034753247350751392) (lf 3424585) (lf 1342130966025822218))) (node (node (lf 13221601413) (lf 2039991) (lf 16980484269) (lf 102265185058846)) (node (lf 44533509398543) (lf 1695947) (lf 7986896951) (lf 139649520484396)) (node (lf 1008911880453079184) (lf 2023641) (lf 3293455) (lf 16376103028)) (node (lf 97318390292645) (lf 7047258149) (lf 3473761) (lf 97318390292645))) (node (node (lf 1122313) (lf 12953559213) (lf 1144046262788341966) (lf 139649520484396)) (node (lf 97316510998665) (lf 990906280788394124) (lf 8523849851) (lf 6493992579054663139336)) (node (lf 1384489) (lf 2056413) (lf 3195173) (lf 1384489)) (node (lf 8707709974640019669132) (lf 7449944167) (lf 3457393) (lf 8707709974640019669132))) (node (node (lf 11476770955) (lf 140200551866527) (lf 132507192107241) (lf 136351656640566)) (node (lf 12282224791) (lf 8781650092016033906830) (lf 14020088513050675347548) (lf 11007164452)) (node (lf 97318121824393) (lf 794719) (lf 3309873) (lf 97318121824393)) (node (lf 132504104607889) (lf 7584161833) (lf 3506557) (lf 132504104607889)))) (node (node (node (lf 4630585349) (lf 12684927125) (lf 16040943787) (lf 139647641436176)) (node (lf 113810124972175) (lf 7047012421) (lf 16980549875) (lf 136353669906516)) (node (lf 88521357615247) (lf 1744981) (lf 3162371) (lf 12617859114)) (node (lf 128655344099466) (lf 876645) (lf 3440975) (lf 128655344099466))) (node (node (lf 1006706695) (lf 34638576115755) (lf 13503584177088541573222) (lf 136350046027806)) (node (lf 44533509398537) (lf 13893197963) (lf 16577880247) (lf 131953878499386)) (node (lf 1315106069458231300) (lf 9076798002143725928598) (lf 3178773) (lf 1315106069458231300)) (node (lf 130303739125925) (lf 7852564549) (lf 3162467) (lf 130303739125925))) (node (node (lf 79174032212100) (lf 1564735) (lf 62129856946257) (lf 1687630)) (node (lf 114910844690577) (lf 1695823) (lf 17114833147) (lf 8560081958509419560968)) (node (lf 26940786663433) (lf 2056395) (lf 3162407) (lf 26940786663433)) (node (lf 35737416605713) (lf 6912794663) (lf 3408249) (lf 35737416605713))) (node (node (lf 13624500363) (lf 175926223028272) (lf 132507192074417) (lf 113262180548666)) (node (lf 18790645768) (lf 5436465169) (lf 139104127525053) (lf 11946688562)) (node (lf 11879653541) (lf 1843423) (lf 3309875) (lf 11879653541)) (node (lf 1080969475564830864) (lf 1117024664621465828) (lf 3473791) (lf 1080969475564830864)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 68727060930605) (lf 7600833256674315042832)) (node (lf 927820697673220230) (lf 5436383241) (lf 16712114405) (lf 138554572243056)) (node (lf 8191210140627843072142) (lf 9003002018649834406036) (lf 3350935) (lf 127555160834096)) (node (lf 59926672416811) (lf 1925349) (lf 3359063) (lf 59926672416811))) (node (node (lf 4765048839) (lf 138001394393259) (lf 140203907735783) (lf 100066832859176)) (node (lf 88520417992845) (lf 14027366541) (lf 1693419988264583272) (lf 139654083887216)) (node (lf 1324114369164148775) (lf 761931) (lf 3490073) (lf 1324114369164148775)) (node (lf 103915728511117) (lf 15638241477) (lf 3244397) (lf 103915728511117))) (node (node (lf 92368641532036) (lf 35738356211743) (lf 62129856716849) (lf 2031736)) (node (lf 1220629) (lf 100949364644900102929465358) (lf 17114816755) (lf 134149546344456)) (node (lf 57727649128485) (lf 8389402717) (lf 3326247) (lf 57727649128485)) (node (lf 62126769446953) (lf 15638257831) (lf 3506553) (lf 62126769446953))) (node (node (lf 1206988890464952330) (lf 21475369008) (lf 132507057660081) (lf 136351925076026)) (node (lf 3959676955) (lf 7583965201) (lf 1139548160517701820) (lf 1044949473497514064)) (node (lf 15637749925) (lf 1843297) (lf 3440961) (lf 15637749925)) (node (lf 12550856883) (lf 1117024664621465768) (lf 92368640737296) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p13751 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1efa2d3c3b90f1516960ab86d08b47056c3a7411386ea044a1c4c36f07110c6e188831a8a0b0dcc282410f86ea043a08ac3750229141e1b985068a070dcc281450b86e6142a171c37105c50b861b882e085b70dc416d42df86e20b7a28cc5b30a3100162e980048a9f17942a743298bb60ca22d0c5db0bb10d2e2f9834a8af715ec2e3452f8b4e14ba1cdc5e30735145e2f185168a83178c2e2452d8bc614b21cdc5b707350d2e2d2834a8653168419445198b460ca2002c51900090e061b7838087070dbc1c1450986e614221bdc37b0f3512361bd8796804300842a0439386f61cf218ac31509190e461bb8392871b0ddc1c8432186ee0e32189c31306410bae1bc82ea85db0de417642e986f20ba2177c37905dd14561bd85148a1b0dec286451186f6144208fc37d023d046e1be811a823b0df408e450f86f6143a289c37b0a251f6613587d885ab06bc16a412186fa048216ec10f068e0b723fdc2af05a51fe601280548f3712e43cd45d189ae1e121b5c37706d5128e1e083fa870b0dbc25183848b2317441918591055102560488095001d1fde1b783848feb12b426045e98bd213c23f9c0f50efe130a25fc5d7097d04461ba81108fe3037c07b44db81be1e7226cc4db09b20ea22c7c5db0b1d1f9e13a85b18fb603d229dc0e701e9128e2d885ad0b66176c02983f10bbe14ec3f380f4892f125c251843a8fab0dcc26a87d48be317cc1b985f10a091fbe1bb879680bb0dbc12e805c8aeb174c2ba47ed89aa0dcc13284b10a091fae25684c28f0b0df413887848fd30d9c3ef454986ea15223f3c32709851f9614782a8863f0cec18f47bd86ea1ef23f1c0e501e50446072811084db0dec13647e1880214f22cec5b30b3916562f985948fbf1374126849d09f91f7601280868fb71ee42bf431f86260c7a3cfc58304fd1e4e13082788b9f17442e7449b86da10ac27c431f89360c7a2f5c3750f2517a62f585e88f23096c07282790f221e7a3d2c3730f491f661be80ef020a04823ebc3ed05511f3e157835a8bd717ac2eb47c18f8212fa3d3c37b0f9d1e1e1be87a684db09b43c347d5895609743d245498a9204423e9c2e501411e3e3c7827a8f33166c2eb459f86de0d7c3cc45858be6167c19444b5896a12e41d445838b0a160a3e8c5f70b3317442cc47cf89ae143a3e6c05101e91f2e1b784ad09aa099428287af07091f2612c82788e6f0df413787368f8f0fb4261438185f60e023e2c31506b51f0e1ef83fa8f830c8c154436b86ca0c241c6426786fa099c39b431f86d60c7a3dfc5810b6616c41c2476f86261dba3dec38501ca16d4088854b8b0a152a2bcc5db0af11eee2d687b98bb614ea3c9c79302211e8e13087a30f511e3e3c785f08f6f0dec134811b06b2143a3d8c4e109be0ea22a4c5490f6209ea3dac31306d20c7a3cec313063d0e1e1af836f0afa16a42f3827b070e119427945bd877610c218ec3130639017e2d985b080bb1ecc1c2400780ba001c02f449f87b20eec2de4495892a127c1d4443f89a213c221dc43b087e0ea22a1c373070a16a42f985430be21e723d9c2790b621ec62d985808f5f16a43d6c5f30be11eae26e836d085613fa3d4c3730962098428247a784d603bc39b47a58a0a1e8e2f885f30f1b15f413c473f86ea0d7c39f878c8f4317ac2f4479f86ea096c07f81108f3b044419385048f370f64286479989e21cfe1c284998e7e17a2249c49309320ea23cbc36707211e562d885b30bbd1e4e13c87918a861e3e2f9857c8f1b133c278438f86ee0e3a3c5c02302690fa6037875487cf0fa41f383368f13105c224478789c61e1625d850e8f070e8c3c0c04502911dfe2ef853f8b6614fa1fcc3bb07f10ff61df83fc8efb0304043477b882201bc0dc81948d571aa412786aa8ef30f942244777882206423bac40900d11dce1ef81710a3d1d26196832f0e911dc61ec844880d301a40c7476f86c60c7a3b6c0730325162e2d3858a8ed70b9c2a642c7858e0d6a3b4c3db07511d9e03280808b87018c054807a8b7b11bc1fd45b98ba616e2083c109020e003a292c5e50a49156e2b282950ea50e9e1d384488a2f145c0024557878a10c22a0c3b706320a2215cc2c505720d6a290c0f50a0314842a044fb89f60d3c280440f881e16f228fc0470291146e292840f8bca15b21f1c51f0b850b9e2f18556852b146c2ad404980920b9c1f18294881b1034207835a8ad7155c2f1856a8ecb01940ce818c8ac715642f2856285ab05943b2813b073a0e7c16a4765800e00240a483a303251d8e208819283f703740fd47618ac2148a29cc03307960a3228ec51d0a7115862f185608ae715642f2857285ab0524006819285a30b541a682d08ebf02043aec5c10a53169c29445898ba616223adc033079604ea3acc5bf0aa3174c2a8475780e61d5620b8192871f0d8c19c838e8ea700ec0a047518be6150a051c3bf07ed0286050800d01451d3e01c874d87a205023a5c5d90bb615fa3a4c377071614341ab82e8880317442c843ff88020e741ff46d182b20544368474786ee0c0415782ea8e8b01bc0d880868e87105c225441589ce13941d441038206003a209c41508260d6a3a0c5ab0b3717ac2cd473f8bd616aa39ec4e30a211cee15782cc889f105c0cb444d889e0e8c2264739877a0fda39bc10502351cd61b7835d0709) (q (ReplayFast.packedGroup 6 0x1244072837504461644302422381ca088a0e9c60d083619aa06dc33301ca0c2c1a680db06c2124425e83ed0b8e13142ef853f01ea0a7c18e40db81ca19ac1f6825f0e921d042ea85e1009e1d442c1811504fa02240e980da869b12f411683f107fe1964248870304221be2199c0e506ea1a542488333045a1644336433387e219042628053102d0c7638083bd0dfd0aae1c7830b0a7a039417882aa860f1e4432942ab8556180a174c31d08860c1c1a6834f05d20ccc286431b8b3a0ab418d480787da0a3c188850e8feb0d7c3fb479f8f3e178229ec0e505e2184418080510a7a1a323f9c7f30af3078c2bc47f387da168415283230f8d1c0e25e83ff07e21c0a3bfc2950a4d1dbe0f1827e8e930fb43f54591853220622bcc57f04fd14ce19c876e817314cc05c42a58b42163c2628807054915ce2bf827c8a7b022c14782dd01e90fde3f985910a790c76221830710561d2419042ab8556088c143848f0639088e02883ed01ea1dfc262419b83361c32110c3bb07ed03ce2d087b90af21fac3fa80f301ea0884111848b01ba07f42b985a290bf075413f4813892213c2016c17900590e861cf83a109d1065620881948f1b010402a402d879206ec01645138976144a277c4d109de0bbe1ba881285270a4c17746cf83361bba30dc0510c3517c613181118f1a1d443d681108a9312ac131827d0a9215f41a485f08223098c282834902210fc61f886ce8ff301043fc45c78b8e1312409c0ff102520e612e82590ce51d660d687589013056441c480581aa217a3dbc19d08811c3e26787a88e170d94404470981de201236bc1b30eed1b5609387b68be70d9c2f945cf89aa097428245af886a0d142834543899e098c2a144fb87020bec2d785cf08d9127614782da86c7127427d431d86720d8c18e46cd86ca0e322d2c17902750bae36682eb0b4a1c240ae86d485d71b3436b870b02a61c3a15bc17b0d85024e04982b705d511a60ed841f08d106e603781b88ad700ec2b546c3878200b6016813a828f0f7c0a3437d8d8609cc1be486587820604014813a90c714b40474861842a13f242fc187090207e20a5c3e50295214e42981388407080c11447f381ca1fca42ec3e5028d0916102824490b7100c2104145808a051242cc04510af0f7c0a441338aa204ca42ac76b108d0df61bb837d0259214e1ee807a90a300e4422484f82de213602283e50291050e01c8142909710240c74849816e07a2423c03b108b0f4c0a0474d80761d32421c073089d21061f2851e8267006c099483f802a04d241ec41103661db23acc3b510761d64210483b803604d241cc03b07a215ae0f4856b028120de1ca839908411106032818e8087010c02d429188820a4417444d986da136241ac3bf00560a32419c04702990e0e17d83828da70c0422546cf87da1902366c6cf02be05640b186cc8d9f1b3c0b081550da51c1e419871a8d9f1c1c36748338e1a069c372405b804e016a06bc0d70df5081e103872080e3045c038809c846f08dc38b480986020c823f0c41703211c1e0ad87068f770f94404409584d2025229bc2fd00a20e243dd853a829b053425c83e50a2903f60098111022a03f407d80370a6e038208ec5a10f72047226dc34305b50aae1f6805101ea1f8415544b586720d8c1c6411d823a1fd21a2c34505b5047e2d087c6823b136c079410385060e32074c193082e1044242409581d20254074811f023a03b4081411b896a144a080c06d013d03a608080e9023520c61b6842f09fd20061b288308f6f0d441c68519865e0cc43db450f8a32130a1a8c351069e09a440082690a1d20a61b2882890630c2c1c843dd8aa2149a1edc3dd07b60cda411c19b0b4d0e0e4118382905f16843dc84c3064e03ca416c009032520ae1838390837306e43b1482986120e42413c3e308412096215873a904717c42d448218922130240fc00900ad20763d084f08b0f0e6c2c345578822155a3cac06f0325174e2e987950e690c6e18d8287059d206e1ae83829033124439e441b80a20fb43a04077883601dc0c948178bbe205629f80f4821f022c08782de89df179c277481389a20d2a28cc5190bbd204619485f4901f01b4043480d878e0a32405c28d07860b4a404c04702991cee181873a81e3163c2d080f0821f0d1c0874807850e123c18e480584e2046a2fcc37301ce12c428c85f90a05200e16d87d10a050b763dc82dc90030cd408d47ff851e022c16e87fd8b1e0aa2368c48f06260a1c153c6d1054d1f5e01580568f83010402b47bf84de1ebe271850e89b313641ad479b864e13023ccc02b004a0b423cbc2cd005e0a3221ec3450a0503ae19c80ea856b0ad421e82e88f17133c3a7c4ab0a051d0629d877f0fd515160828120894f009416743bd877a1ce41d284a685bb15142cb82dc8e7b14ec3bf87f48da30c9407a45058956141226dc48f09b503c624883ed0f81003e078800e8be70cf419045e586ba124439a8741063513d627a835a8bc71ebc3fb45db851e1f5a2ecc4ab099e14122e3c7990635166e15782e8853312b4188849106c21fd42ea85d70b0a166c14c831a8b8b16842e285c7050e123c18945378a2e14da2e9c4910fe9171e1f684c48b8b163c2d083ed054a0c8c26145b789ae14322d9c5530a52020a075c3630641003e075800e85bb0dc416e436f86de) (ReplayFast.packedGroup 6 0xac42284591861a10b427888350911046e138811b0f0907362c881cc85bf1c1c0dc819a848b07fc27182de8317062c106824486df098413c87a306820dba368c6d10e6d17e63d987f48687200c1a185f887df014c1f7478f86ca0bea0b0c6db0e1a0584394478d8e3606760ce871683371c5c0cd871a8f0305fc3614771905a04ea377c48507b212222c8c0d9108612120cec19d0dc910be205846f0ee10e9e0178590874b1bbc3f7409f8082015404f4315874a0e9a140c2810df50806100831485c710bc17145e98956045208fc4ab023e165a213c361099e12ac24885e910410d6e13d8191884e1602084c19300ee0644084835a854f163c3dc82a68efb010417280c70ed11dae22a885a8ed301cc04f4751875e058409a418f80ca054c0d0818e89c30db416941018182040226fc3690ff510ee1e0817b07f508de11b87228237137c270843b02351d3e12c81d2846f08dc390474d86020abc3cb87fa8e8302c4041451b8a3607a228bc1590e99059e01d8516821f059c08743e582b21dfc3a6413f87a604fa1a6c3e5069a147a39dc3bb08f60fea2aec16f10b1115e0558456871f0f4c423838f087114be2ae852f011d158e1ce839f089112de14e8726825f0d9c097418f881221442b1818e88af00ec031845687b712dc3b441f5838207d21b1c5830edd0c9600d83da812b048c04a40d381a60c920d3c1a706c50a261dc8288833f067c2b44557836e155a298c40b0a6113ae0c48006802713ac00942b783760ada387c51f07461db2144c02305111c0e0ba87808e03009440746ff804a01bc06880868df30ed409a46cd8d9a0c3a37bc43f0d011bc61da883e872b04d41ca875286cf0d9c0958390829b16543d6814c8ddf0cbc2db46d1866a1efa2cbc5970bea05322ebc4ad0bad0fbe1f787e48baf039c2c2438180be0e0225fc491097d037e1b480de855b039c156455f8e2e1c6c0cf872a89e30c34042855e897f13c43d084be89ef09c43c280ef09ed116619e836a86ab116424b43079042124418385d686a70d541a983368af703942bd44578806115a2efc40d0b7917760d785468a7f101c3db448d8fda1aba079c0f30afd10063ed87cc868b09343d5422189ae08820a6c28f05ea10d41a2874e822b01441f682ff0f8e17742ef84010a7e0532045c2f90115044e3d68595086a0be4246408b84c610d408a808b02251b3e3c785068d731dac41f451384e2144a16ec08b05ee0a3c07282dd0f9915ee02887fe8ae705d442c44ff86da2092113c0e7024315cc3e6404980920482087c22710b902e6045810f017113e627f821109f1127617a849c8a630eec237843088af115c1e982d9011e10e42bd85308a971bec106854b0ddd16960b887c280db01b43be454b83461bc22a3c0290b490fde07283ed05fe01441fb87cc81e712b4079427d80a20bfc1f6827d0afe163c3dc814d829a1f3208ec0e7023904562a585fb0a8e1664045843502290b8614782f705c112ce25987ae884b1284212466d89661efa320c7f10da1152607285488ae71ee42b9444d85ca1132286c3d308121432312c2e70ac21d4c1cc80688c4306141fd460d880e019404085e58ec2063a1edc1ad076a214a19dc3650641060e1ed828d06760ffa013c0270306178e062878c8bc30ed40d6883a8ba7109c2f745cf86de09ea16fc22d05bd013602681488b8f0d7c1b787c88b8b178c2e745af89561e9216fc2df09762104114455b8ab601a22cec3df0a3d16461df828c8ad3101c034455f885a0b4209bc855026d150e1e981510ad514f60db886480ab003400480548a3b116442d451588ae216a265c4cb07fd143e2af85690a1b0504001818e89ef0d6409044f58db60786150872483bb13d40ee81e10d7113d631281df0c4102863dd83e5014211342258785073e1ec20c6c18d0ac604fa21ec4f709e90c960c18054829b0c9415440ed829a20cc0768120883300340a4436382be20ea1a4c41903210b8e129836285bf12ec28a411585c20b7c191843c822704540898325064e0d1c1a482e30fa2142a120c241089d1426130878f0e1d13ee208876c89e71f2c356410f8b2a1d44087437986be0de2262c0bd0ff10a66073829889330d7c2a142ef85de0b3a24bc4cf09e5123628483230b5d109e02f87f485270abc149442586761ed2176c2af05d910563fa849909e50de6268841f09e50c0e157830305a50bee1bc87ce85230de4157830305221cec21384250829037e1f6838905f616b406f85c4821f022c087832505c111b620f81db08d9110e1bc8291082b0ea420a87c486f70fb427d433f886a1a0a189c4d7063a125c286428b85160c4a110c37b04421ce427c42db867e0b6a20dc4ad0ca10e2617d8388871f15ec2af425b84b6098c34043758d9e1bc21a7c48d065e1e9a1a6c22d0f750cce0ab8850863b135c24d430789a20d8440e4305841e08443ce42ef878610c2156c4ad0a1d03f61af87bc81eb0bbc15682d281c3202c16740138026198206dc361092210fa009c0db0cb6004c3fa85ad0b521d4432880e50f7203d43f1825f0ba603f2009c3070f22039410c81ff060a1fd42d685a10f721f8c07a80130dee03740fd85770a3a038424885e505421312182c0db0cb50aae157830505a5088e1d7813881bf037c41741d383c609ea06dc82905560ccc06d834d03a6))) (q (ReplayFast.packedGroup 6 0x5c393875f0db61c6c033800f0066066400b8727011a1b94008819d016e1b1436483eb006e1c4c01c815700d61cb423785310eae1b9c06c806300fa149c29182950a5a00fc09e808f055a0bd417986290be6189a035c08d0dca004405b83330ab2149403e80610ec500de20883c502d61dc200bc199057a0b0c39286e5033a005c058841100d61cb423887570dce00dc031807d0a4614b4150872907b2023c16b844a80d7104416186e501620af4392801705820a84394847b0b7a01ac38983330ab2149403e8061032a137427e817f09920ffa035c4110b7a0f7c0b583f908321f7c0ca4033801e019c36d871b00661c9c3af8067001e1c6c36d803300d61b940088727016e020c29382950a46158405681330e2e11041cc81430e2600e40ab8140828705ac24f4133801e019c0db8646815b1b9439687d10e5a1c6c36d8727016e06dc27d86e701b20bb416c861e80d71b6c019806a811b0b243e34033857a0b0c39286e5002e02c404185270a4614a414a85610ade0a8439480330e2600e40ab83330e5a023438b844107320502019c3df02d61cea007c0670db61c6c39580ad0dca00440d580b10106149c291852b0a520a542b083e30ade14fc38b81330e4e0b440ae875f0dca06ac00880b1010614ac1f185230a4e0a54294856f0ac214fc38b81330e4e119441b86c70d8a1b2436583eb001e1c4c0ab8143053614e4156817f04261094321400f8796105c1ec83a9006605ac0a38419001e0f6c0cb804d07fa131c100415d8e4e1cac3968515076208543974133835604cc39680b1011a1ca4231816303d1023629680b1002211d41ec87b50dce00dc031815d0e26055c09e816703ca023407380fb04be17aa0aec3d9078205ac1fd41338a3a0ccc38083b307621c4c39487250e5e0f7c0b5803307fa128440640ad80ce02b40cc86db02661c9c3c0875e82670afc09940ad8c8e1c6c36d80ad0e4e02dc0428602815b02b439541338f021e4a056c2bf0e4a1b6c3f780670e361b6c056872d00ce0f6423a83c102fe0fea056c2bf0e4a0ecc28e85bb05ce158419982a10e261ca41ef816b0d8606d438b819f0fc5019e36d871b0e1a00540ae8067015a1b9438380b1010604cc29340ad858601ae16483d680cf1b6c38d870d02ba005439581a90df2154c29480670e821b92033c71b0e561c340d486db002a057437c854f0ada019c39384651091019e39586db00ce1c3438d81a90c8d019e38d872b0e1a0ed40d4801502ba1be42aa83e30a3a1cb42a9858b057e1c94150872907b21ffc14481cb010a105c3da86e7015a00dc03386d30c1d019e2aa83e30a3a1cb41ec87ff062e0bc436286c906fe0d7440d830f0b520b5c401806b00ce0d2c26684051062108c276872f092a0ef2401c8630a991ffe22984750842100c396417d82fa04ea3fec5270aa21f3a3fdc29d0e49128e151872688b713ec0ce438f88ea128a02ac7270dce1cb422d82d908120e3c0a78054871f0e3c389816f00a91fe6411854d05ce158428687750e261b9c0ba84c48fe3009406880588fdf0a84394475f85461ca200cc065080e1bac21080190ebd1f9e1e281bd0a8d1f960d787568fc7147c373452f80c6145c01d852e8fb7031c02c47d3853a1ca23e8c71700ca212a3e7c70d0772007409c47cb82d22132251c3d90302128a3aec0830eba14523ddc06500c61eec38b47c985b21a323e3c29f0e491f162a882228f871b6c386816102a60eec2d287128f7b01442ff461b8e5a1df437343d78e4a0a7c393425b80a2184203dc063014e01ea0eec1dd000e1b6c30d81e304b5077613981dc807f0f5c01f81408f7720f437347b585ca1d0a3d5c8090e250cfe19f868a84cb099441c868104c21992132c6750d16099433342598caa194c12c86508f4b19543cfc65304ba198a090c1210ca1186632a81e30c05096e02986188223096c3c88681022219fa3c9c4f50e511dae31a83ed0c6d1d4634e84350d1d1cce427871284b7096c32a46d18d0e124432c44bf82e21c4a1a1c761109509c625584cf097d07061b281c1037e1b42101c4b1086a0a3c1a140ef81de09c425d82028b23158c1f3414d87da05320e6c42d0b2202140e644c18e620ef4399446b8f3e13020a6c43508d605342e440f384c21e4c07380f28e9709e43a584c08e9b0f4c21c4701875a1daa214c4e30851139600a87508403139410046b7817a1c020d3c3af034d1ad606687d283070e740c1427d83c609f22bdc2f70af514ce16c838e84171adc3ea86be823b04742bf87c88413082410585328803039c200827e8423083c10885328243039c12c8120881b1034218459b8f461ad2089c1130af90f9e1b2874c866f0c042cd404d866e0f9c026479d877e0fea3c2c05105ee1b72122c27104891b4618087fa87eb07ac1fa424581de09143ec45db8da204c406483348a8b09bc1c943358f7e09bc19a8544885309bc082824686770c2c19d43f588520fd4244459781ce09843f3452184c2089a256c76f0afe1ee408a83270f990e9621983a487170dc425683ed05ea1f1c14785d5055a165426d435985fe165c2c78352821b0434095801286a701442ed40498e1209c407784bb07161e14289835900920d4a1f7c3ef00a614842c9479786461ff2377c6ef08a10e9e24482cd074e0b4a384c70906b21e1239bc4850dde) (q (ReplayFast.packedGroup 6 0x19403f85230a5215842b7876503d2053c0ac8713008a052c0878225046d00d61e28029036e1d5c09d86e702d21eaa015c017003a00040078181093d005e00082df0e1a1c6c00b872900061c9c01a8000802f1c34000801d08160f64237801703321c1c0cd853105961dec26e84fd09261ce200bc71b001e000400e802b0e2605440018727002e1c5c01b86e5003602d404185270a4615442b08135072e1eda01bc71b00561c4c0a882c9004a1c942d3854d0c4a1b9c05e87c0802f007400187270002003c38d81b90dca006c05a80830a4e154414a80170dce00ac3898151072900ae1ec8702802f1b1c36580411086005c217871309c605442d387250056041c15c401d80061c9c000800f0e361cb422f801d03320b7c01483c50276053c0b48713006e1c5c3c68409007d00de1e28029027605a438988650e5206e437280b509f61b9c16c852e803b000c393871b0e5a000400e803d0e52010c38b8033006d010e001872d003a00f424380010e4e1c6c22f81b70c9500f600187270002003c38d853d10ca1c5c0e3803788121b9422080b500ca00f42b3401d80061c9c000871b0e1a0074394803580ae1b94019c2c90ff5007638680030e4e1c6c396845f003a1b9c05780370a861c4a00ec0030e4e1c6c396845f0002003c00e871302a200cc37282c903721c943fc87168067006c05a851b0105007600b800e80070004007871b057a0b0c39286e5003a000c01483c5006606640ce886502761ca40b48713006a1cb43ab86e700c602a40218516806b003c0018001078a00a40198199027605a4389814f05861b9415e8725003a1c6c01a86e700c602a442380438efe01f201ac00100660664161845b0e3500ce0008003001e00a416186e5057a1c9400e871b00661cb41c78729006a1c5c03280810a4e0a543e587130a2e1b9c06387c0806b003c00180330e5a0e3c3948001078a00a416186e5057a1c9400e871b036e1df409d86e702d2170c1f287128067000400183c5001e00a416186e5057a1c9400e80330e2e06dc0be403380ca0d0c040400380020b0c37282bd0e4a1c1c3fe80030e5a000416187070dca0af4392801d001e1c6c2e180810dce01943be87168007000416187070e1a1b9415e8725003a003c38d80330e52057c22e81a7079e15342a9854f05ce14a42b685c30106020437380a50006019438b84110282079c389876d02e610b40ee403380020b0c383870d0dca0af4392801d001e1c6c3e7854d0aa60b9c29485c301021b9c00180170e260544422401782ea1672000c00f0e361cac00b80430e52118c01a8727091200cc37281ab016a000439687cb0e262024373861101861bea000c3ad0e021d742e08001007b14a403f4033806a1c9c39580430e520eb438d8463002e003c01987cb0e2605641e880d100ce01ac3738717036a1d5a019c043006a1224393871b0e561ca42318017001e1cb4201803d0332157c019871302b200fe29986b70dcd00ce396872702d21c3c019403d8e561cb4201803500861224393871b0e52118c0078017007e1c0405e85bb07c615042b8803d0e2605643a682f703d100f60208029016d00d639580430e520eb438d8463002e003c01e86e5035600d439687cb0e2605641e8806b0e2e1df437380a9101100d6395800f002e010c01e86e50e3606ac394846308060f3c38085bb0b820f8c17385610a8214a42b880590e26056428b850d0e9a07a40a086e70e2e0b5c05280350ed10166014804502d202c402c86e7014a018c03f403d8e561ca415f803d015a03460cc83e90abd02b61d6871b08c61f2c389815907a201ac38b81b507d100f6392872b0e521c6c36286c90e5a034438980ad02b20f3c20183ad08c61c0414b85bb0b7e0f8c1738541073616e42b8813f028210dc25784d307e6079c130803d10221412068c0d10052011405bc16900b102b60cc86ff0abd010e00b800f030202b402183d9071e0b4441a83fd04261092021c0ad002e003c0c083c100521b1c365872d016e1214168883507f60ffc0c18043084902de395871b015a1b94007801710ca06640c0802901621b9c03180a900fe14ac1f182150a3a0ec439740b180821f6a056c00f002e219404284ea80af02d400d85b3034d005e38d8057002e1224395872708ca1972035c407104e143a02bc72b0e36005c39384650e1a06a41da800f00ae1b940e882d1016a006c41a80830eba0da4295872d05a60f8c1598421080e1d5438b40578e561c6c00b87270e1a06a401b871302a2019c02b86e680cf1194057856b03d2103c41b4057801e0624262403f8e5a1c9c019c6e705da1f2200bc72b0e361c340d480170dca074400d80330e2600dc394846302be069c3ac85530806101c294872d0e2e020403087548067006c38d81a9076a003c0a886f90a9a154c2aa85610a520f8c29f8032806f15cc00740338b86147430d8716802f1cac38d870d03520ed40078025057e03443928023002e1ca4231815f0df215342aa82e707c61c04210872d080e1c5c3be86e70a2e1c4c0228056802f1c34011872b0e3606a41da83eb002e1c4c0a886f90a9a155417383e30a3a1cb401981cb03121aa2019c2f1009e1b14364806f0efa1b9c01d8753007e04f41ea82a90b1a161410f821d0e4609043904017808a05d43f8400f8e361b6c033800f0066) (ReplayFast.packedGroup 6 0x1438980230e1a054c36d800100060074372801b0e5606b40a783d908ee00b4373806307f602041df8527002a1c92016c743055e1e2406280410f6a01cc0fb809d05a60a141a840238002000c1ec8477004610ec386402b80ca069404040238002000c0028713003a1b941ec84770e5606b400d85e10aa614a401f808301021c5c03187430dce0b9426f872705a202cc41a86da803b0f6423b872b056e1c340048717080e068c00e814f02a61b6c26286e700d2159400a879d0e4900560118014803b0adc38680090e2e068c1ec8477003a1b9c312854d0de2169c36d8725030e1e7200ec477018206140fb82850501002620b801c800b000c1ec800108ee1b1c365817110ba052402583fb0ac612ec265804c80070004396800500061f9c36d80090e5200ac389815b005a1b943dd8011054221443928559057a149439380b300f900b616484f4805700243948001000a000c3f381bd001f05943ad84f4801300040028003078a06f4396817b02761d6c01887250dd6002438b8409006e1c4c1e98215040a1cbc39083b7005500260018005000206f41e2817b0276002423e8557032a0db426e886080070014000870d0006003c394802d0dce20f401c402d8e1a003c394802d0e2605541d780050e5a0094372801b026d00b600787290e1a000c002802d00731c5c0d080250dc900b600787290e1a00b400280010d8e1b2c41e86d70dce08d40dc87630dca00340308075003600d40b78145043200e439380ab053a01f43928527057215d4121872103f6016c375403988fe03540f940358e52005e36d82a309ea0af4393400f80061c340168005000211f4007871703421b9416182c90e4e1c9414f86db030e00e2007c001000a1c34016800f0e2611f4396883d0dce00ec00b86e50f76006c01a807d0a4e148c14a852d108e023c0a7815305ae0b6436d872701aa201426582850d9900d605380ab0db61c9c37d82851009005e0dc8004801f0eec01a40038e1a00140018729075e005c38b800f0e26055401286e5007e0f7441d402585860b243fd8726801f001402186db0e5a10240168001001e0b0c01e8025019e0154043404389ca154c294803f0542010a00bc70d000600b400b800480871c9416486e4802f1c3439481b90ec61b94030801b01021f1429340038e1a00b4002872d000211f400187170812005c0a780370e26054c36d8039001f1b943dd800e8073033c0f94037800a0eec000803588fa169200bc7170e5a1aa40c381710db61c4c0c788510dca1564164854f0b4e1c92001c001000a1c34396883d0dce000c2ae87130076005c37287bb0036020429385230a5a005439282bd0e4e0b64055808e802b15441dc813880070014386802d000211f441e86e70e5a1b6c00a80030dca01ec29382950f861aa442384be805b001439680010332070c0d986e50e2e1eec204800f8bca00fa002c72d00021cac201800f0332001401b8717034a068c372870d056e00b40bc85470e521cbc3ad83ab079e00d4392403783321cac201803702f221942a3875b0e520eac1e48725079e1cbc01ac213040a00d437540378e561c340d680170dc9001600781990e56000436d8037000a1c5c0d286e5056e1ca427a82b70e520afc25140058db6001439484f50eb605dc000400580020b543898039056e0f040bd86e502761d6c00880310e4a0b44375848100861b9c053806300fa149c2c4800500420374103872e808703340f940378db6003c0cc872d0e56100c000870d035a1b9401b871302a60114394845509ea0afc02187270a661b9a022c1530002061431e4043805e01b201bc72b001e1c340d18717035a1b940cc872d000200dc394845500861b9c27a82bf0e4e0bb424187c880871b940378193074605b428f4037801e066439581a30e2e06b4372806f0002064c1d1839f0e5a1dcc0b886e702920a4c1fd84810e4e0b6432b400f8e5a1cac2018001001e1ca41e784550e0216ec2df85610a82162401b80430db6011438b8775109610e4373806505ae010408086e4808b17741e483cb0e5e1c9401082130dd5010e01b872d0e02170429485bb05ce0a8439280430b461c4a021c00102ca0b543ad871703761b940328011010100de39687010b8214a42df85510b76158417380010e1a139436d80370e2e1dd4373803f0dca00f438981550a1900fe00d8766807b05bc26240378e0216fc2a8870d09ca1b6c2dd82e7000200dc38981550bc2211c37286e703621ada01bc70d09ca1b6c000816f0f060074372801b044500760d88794801f1cac3968001001e0adc1e0817b0dca007436d85dd0e2e019442585670a5201fc0528006803b000415b86e50e5a004400e817b0782100c16a81af0e2604ec3ad83d300621c9437583b3042a081439780358e4200ae010848b0b0d00763068716801f0004396872b001e1b6c00e86e5030e1574389802b0dce115c393803381aa001a015c187018a001a00ec187019e001a00bc0cf004a1d12007c70d076a1cb400786e5002e1c4c38680010ee61b9c03180a70649003e1da872d0002000c38b800f0e26005e01c815307a61ae40a0400f802a0ed43b986e70eea15942a88138800700040d886468003003c000801700520f14001819902f9000e38d80030e4e00ac3948467002e0074000800f00661b9405a80350e2e)))) (q (q (ReplayFast.packedGroup 6 0x1984301865900a2018440c86650236144c27b80ef07ea2102003c36506ee001c00183010e160e44075832b065a04ac3a3809b00e21e3c20980090ac60c541f384e904961032003c0070d16002400386870c121a0c1ac86848013002400383090d1203ac02d86868013001c18480eb105204ac1b586890c121a1c36880510e7a0104333400786ca0ddc004800700060c04157870b072203ac195832d02561d1c04d80710232003c2b183150f1e104c1f384e90892103400b81f5085e08d411f823d079a066402681c503921c7438c87150dc61c443eb82eb00ca086c0c640078012001c1788019004500ae34e867f0c261d4412e806280471a9430b86930d420d4c1b1859280330844004800d0032197a003c009001a03ac003802b0046019a015c04f00461a9434c80610d01001e003865d00ce00ac018824b03f21b6402987bc800f0034027800700561a9430b86990d261a8402b8578805700ac0064019895600642138047822a1a52015c4cf049608b43d1802b0d65003634f86a30d4e18541ac869080130c24414836b01d604ac195832d001a1d1c04d80710f1e002412a83a1085a0f9a004c82906d60cb4006812b0e8e026c038866106120ad4157800901d60d9402386a50c2e1a641488443092201441e386de808f011c330400d80120c24033800d0047008c32f40678c2e1e14349400d861200240068047899e08d4414812b061203ac1b5804100d6109c2cd404184960cc419787d904d607fc1168229069a011c0f88857090d003630a87850d2100261b5832d061203ac1b28009055e1d1c02087c10fae129a004c0070012095421681eb0e6e0e9a004c235001a001c027824b0fba019c1168009083a01a43528699103219ca034c06900d50026169879905a20ac441a828d0012120a035c69701e619aa034c4cf06c2125c2f387ad0f52109c33740678d461a9c079822d0ce1018e0f186ce80c3036c18385ef064e205202dc68b099e196400d85e70f5a1e942ec40598c2a19c402c876e807319bc01c805981ce16c2016c4530059015e17a80f080ab18ec0a68632809b0b340e482ce8097134418883610036012c20e80f50bcd012e268831106c2124400d84ef063617ba022c3ed04e1010e1f6857a807f0dc4403403d83b2191a01dc273021a12b42fe40398c261d3c3374037801e09fa01ac7a30ca100ce0ec81e30c0100c60ef81e30bfd00ae26786050c92107c0158668805b09cc00785090ca100ae21a82f908d217242e585950f5a1e84281849706460b6a014c6170faa181a013c6a10be218d2012c63907ee1852011c7d50ca5007e30281d70c91007626785af04c618b200dc3611025006630b8615084e188a00bc40b0ef10036006881e802b0aec163401187260d24288400f8c321972004c39d08a1001616e863480070cdc196870a80030004001800508e6002400787290fce005a007c3d9087500260018001000a1c34004814f001e1b6c427871302aa127c394400f88e6013c3e140098e1a0014001800100121b6c0088727001e1c5c00a86e50036068401f85270aa204d41d78729030e127a00ac1c3019e00540128728802b11cc0c381f2801f001400180010d8e1b2c0d9800f06da0b1429887d30e490046002800300021b1c36582bd05860b0439286e5001e1c5c0d0803f07ba169a007c40b08e606cc3bb810909ba138c2b1843080131c340018001000a11cc02780090e4e003c38b808d0dca0684021872907760f64310400f800a000c00086c70d9606cc3b1807700ea00d41dd83d909b214c2004c04f0e1a001415e82c30e4a1b941dc80090e2e068401f83dd107d002600282c10006102c00084730d8e1b2c0d987630eee042403a84dd0bbe00d2002c00300021cac0028729075a00243728015001e053c00886db003a1c9c168846107961d6c2ee82130332006438b401d8002004436d800f029e00ca008c00f029e005400080030e56001439480090dca00440ad871310820b543738717034a00ac3b08568801f005400080030e56001439480090dca003c36d884f02f200a438983d1003a0b441e5875b0bba066438b84070ab6178c373401d909e1c4c0bc80d508f20074373801f0e2e101c0d2855a803f06bc0f9401d81aa0b9404f400f800a1ca400787130002000c39580090dca004400f86e700c6029c00e807c803f0004001872b000a1ca400486e5002200543f287170056007629382950b45003e00080030e56001439480090dca004400a83ad02ca003c420885d05aa06643738717014e01ec203852b05460f8c3938421045e0fb406b861c802b0014394800300021c3400a816102aa1cca00ac00100061cac002872900121b9400d81ad0bc2154c294803f0102020c38b806100c6113c37380150e4e02cc36d86fb00821e64069401588f21ad43da844d07c21efa004c0090e1a06ec00a86db019e05e43ad872503e611e425b401589460afc0f0400f809e003a004c0090e2e101c0d180150db6213c3898155109e1c4c1e880090e2e068c20383ad0ab61b9c020810105ca1c9c23084210b7e154437c801f004e1baa00ac3ad09ca15541f182a108421c9423082bf0e4d0016001800108ee0f6421d8023029e000400180050e26007437284770e561c340d681530db6005438b81cf080e00fc291856100d21b9c06281f2802b) (q (ReplayFast.packedGroup 6 0x3411a8019045a0d7c1c2863c8033096413c400d897a0034009c6470496194a005c4bd00150036330800d0cbd00460c8827e801b002c0cc800500060954271800d04de041412280ed002e0d7c2ed87f70b5a16d42d087b90b06194413f853b0fd6075402783eb031618f2006c0050016000c09680130c59002e32a8005800a093c32340058cc2197c0088005002e0064124800b0c5e09a4091800c80171fd42d587a109a2006c32c862d0246002a00cc2490ca61fd42d687b90b1e16ac3d0835f09a210fc00d86030cb20da402880188023001412480110c5e092433e841f0cfe000c33d835f0fea16b42d0801d0c0e1d2409187090cc9007612480030cf6076c1bd40118006004434e869b06f20d7c1c085ee80231344002801706be1fd42cf84150b5a123c248841f0b1e1ee432c863506d200740088094803b184412d801985fa1902002c6610492194c1278249002e0a0c1af84d101fe105407e854b04ae001200bc0030cb50046071828a801f107c20a400d83de1bcc1278249000a08341ba400b86a2146418240098922037c32c400783b21972002c7e10021000e0028007000a000c12688010252094c323865506760cf4197832b100204a41b28009022216dc3d3843304ae135c07282790bd61e442be80f9068e165417d83130cee127433e400986760cf4197832d1002049418583650c5e1f5431d83130c6a1dac11081d90e621c7c17a80c90e8e18ca001c0050006001e19d833d0cbd000e002833b065a0cac4008125061603ac1b280090006001418580eb0cb219842488005100204a40058255010a0c2c075800706760cf41b2800d0096197433b82f507da1302006c00510020494316400b80121984002833b065e2004094830b01d609b43d782570cb2124400586830cce0dc414c88188017106c3a540098cc2001440081250252195400e86628007000c157809305d211142238747017e0aac16780e105de0f0c005824b0f62042c3c7400784aa07b42788539039900161b28005067a040c32a8365000a0cf4190838d0256001c024870b05e21164004860b0c22181407383ef046617fa004c005000e0d9419e8321071a04ac024866d08b2003c0908652800f001c00282e30c8e08bc3f48365067a0c84178870b08b2099400680190066005c30b86070c0a1354004401984ca1a2c19f86830cea199c1b9828f09aa039c258850b0bea17dc194859909b5005e00b82270ce5005e29081d3022619a2006c6110d0a1a8412d86b303ae165a003c603000a0cf438583650cc20c841788007045e0034345803b0ce500362678009005a199a004c7a304061a0a003c00508b21972002c005000e0d9418082830721001632f800704a2002400380050c06195c36a82f705ba18e431a876b06a6163c2e6846d049e18aa002c00700120d9400680050c2200ac3054005802e006400283ed06b215ec31d4017824e0e4425a838d05e21964198836104ce005c34680450d25005e248836100a2005c07883590bda1bda00bc4270d41002600382831051001e1b28377000e005c004800306020abc385839101d604bc195832d065e1d1c08c81170f4e10f42c84009802e001c01186830c121a1c342800905ee0d4c02883590b261a2c28085d10a76199a011c025025612d400b800706ca008c30885fd0c26182c31180e507da00fc38284ab0442185a011c36705e204ac011869d0d1e18dc02881e3011602e41d286a48047008c1a7825704fa00143464023804e078c011854900a9009601280eb05e20ce400b836500521844309860b07da0a3c152857f006d00a601280170cbe03ac178833906ca1fcc32e40258052005c01286110c26182c31183ed06e20a3c18882ad0c0a0124015c11f0c2d009600b8007004a00aa014c365002e001c012802b0c22184c30583ed05ea1cc4110802880570144017869d0cfe00ac35285d1007100ae26a802a805f00bc2e88259001e09f413a868d0d2a1acc2be8371051e0c442eb402f8416006417f835900450096126800680331a342f48692802f001c1b2836b08560c24414832d067204bc00b82af09fe0c0c3a383a7005e02640df8086802f195432f8007068a0dac1978017062600a200bc00706d60cbc189834506d60ce400c87d5002e19e200cc69305ee094c028830908560d9432381d7003213841668079050e02ec153853480330d5c27c40178612005c3cf8278802f0144215857d0afe1eb42d087b90f9a03dc193879b0986123c18c83eb09360a9c24184cd05ee10cc28186928013182434386830d0a010c31840078caa001c1b2800905d2000c18082af0e16111c1c8832d065e04ac3a387bf0136046412a81c1009a028c3eb80170d3a184c02882ff0db9005e007871d0e3e096411683f08013197c00c8009000e005c0868603002e00c4028802505fe1dbc08a83ed0f2e15fa012c3650cfa018434a80eb0672012408e86b2802f1a7c00b80250a2613dc05080ee80330024003826d00321a74309866f0077078c2004019800e09b40048017021a006430885fd0c1618142a28433071500661368017003200c601d863480330d9419a85450f7e0224219832f095212e419087b508520064104804680331244410846b0baa078c2ca82e10d19005e30a869f00a20162004c00710520c241b5812b01d60cbc3df865f04aa) (ReplayFast.packedGroup 4 0xfac186848280371e1c3ec80cb01921212006c00f0492003435d400f8016194a006c00d001e006c007800b0cb2133c2cf84910cfd006e12484cf0da2167a007c2310ca9002e00e802306be006c00787f50b521eb43f686b1001e008c005822d06be1aec1c286aa80470d7c02e800f0fea16a43d687ed045e199a007c00b001e093c00286ae801f002c118824f06be08ac279864c801700740cc823504aa08ac3fa85a90f5a1fb43284009802e198432e800b045e007400780090cbe133c1af84ab082a1fdc2d685a10022118c2614009899e1954124867f0012167a007c01d06be003c00dc5c50cbd003e32a822b0017002c00d801d001e1acc26787a90bf6160c130867d0496192c0038276801f133c1af800f099e0d7c25882610705003e332824b001e192200ec0050cc5006e005801d0016001433184d104ba0d7c3fa85cf070e16ac3d687a106aa141a005c00b0caa0924329400b800a002c32887f50b5216ac3d687a10fda0de435f400b80161ac412786ac8017001400587f50b521eb4246400b849e1fd42d487ad0fda1af2002c01700160014139801b04aa12cc12b85f90cc100762e386b28037092c3298661001608bc00285c70ca1002e005865e800b19541188004801b083c212400b8006196c33087f50b6a160c00584bd000a))) (q (q (ReplayFast.packedGroup 3 0xe2432e4007800e00f43254009800a094432a40058cc2005c00e8005001600240078013000609cc096837d06be18b413184990e7e0d6c2e980f901f6125c0d481ab0a9608e411f823b0d821b8437686f5042e122c0fe86e90aee162c00a80210df9002600782490ca9001600286630012003c125800d04e6133c00181310f0e1e8c00f80108013003c125800d00120014267835f0fea16ac3d08497083a00d408287870fb209ac0ff80970122032c06480e9048e139c377801a801b000c0078249001a04c43c386090a6e199a006c4cf06be1fd420a85a90b5a10742d087ad001e0924004800d0f1610cc00d86b10fd6) (ReplayFast.packedGroup 2 0x3632f8009000a0934117800d0d020dbc332400d800a0024117823304a6003400781d50c9e0dbc324400f8c8a0dbc31f400d801e00340084013800a0024126879e802315f42c087ad00be1cd434c87ed0cd5003e13d825d0c9e217c322400d841e0c7a005c7350cb1001e00282530012001c13f858100be)) (q (ReplayFast.packedGroup 1 0x934329800504a209340048007001a003c00c858100be002c252831c801f001400680090ba21e44316400d8012004c00687b300121fdc1a085af0cc5) (ReplayFast.packedGroup 0 0x4001865b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13751 : (runProg 6 (evenMask 217) (s13751,get4 s13751 0) p13751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have good : Claims4 f s13751 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u90 Z1287 90),(R Z2680 u100 100),(R (R Z4753 u14 14) u78 78)⟩,⟨(R (R Z272 u14 14) u38 38),(R u92 Z1662 92),Z2885,(R (R Z5147 u14 14) u78 78)⟩,⟨(R u109 Z657 109),(R u102 Z2077 102),(R Z3210 u128 128),(R Z7386 u16 16)⟩,⟨Z1031,(R (R Z2456 u44 44) u64 64),Z3618,Z1031⟩⟩,⟨⟨(R u1 Z44 1),(R Z1383 u28 28),(R Z2757 u38 38),(R (R Z4816 u23 23) u87 87)⟩,⟨(R Z350 u87 87),(R u36 Z1853 36),(R u90 Z2988 90),(R (R Z5189 u14 14) u78 78)⟩,⟨Z776,Z2206,Z3339,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨Z1101,(R u113 Z2508 113),Z3719,Z1101⟩⟩,⟨⟨(R u65 Z115 65),Z1503,Z2819,(R (R Z5084 u14 14) u78 78)⟩,⟨Z382,(R u102 Z1983 102),(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6262 u16 16)⟩,⟨(R (R Z959 u17 17) u23 23),(R u45 Z2300 45),Z3439,(R (R Z959 u17 17) u23 23)⟩,⟨Z1136,(R u113 Z2552 113),Z3816,Z1136⟩⟩,⟨⟨Z194,Z1579,Z2852,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R (R Z484 u14 14) u26 26),Z2021,(R u109 Z3145 109),(R Z6924 u16 16)⟩,⟨Z1005,(R u45 Z2335 45),Z3517,Z1005⟩,⟨Z1220,(R u113 Z2612 113),Z3864,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u90 Z1339 90),(R u49 Z2694 49),(R (R Z4758 u14 14) u78 78)⟩,⟨Z300,(R (R Z1756 u33 33) u38 38),(R Z2892 u128 128),(R (R Z5155 u14 14) u78 78)⟩,⟨(R u109 Z664 109),(R u102 Z2089 102),(R Z3236 u64 64),Z7406⟩,⟨(R u92 Z1035 92),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3635,(R u92 Z1035 92)⟩⟩,⟨⟨(R u65 Z64 65),Z1412,Z2773,Z4898⟩,⟨Z356,(R (R u36 Z1862 36) u44 44),Z2999,(R (R Z5313 u23 23) u87 87)⟩,⟨Z823,(R (R u43 Z2225 43) u44 44),Z3378,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩,⟨Z1108,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3758,Z1108⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1546 90),(R Z2835 u87 87),(R (R Z5090 u14 14) u78 78)⟩,⟨Z387,(R u102 Z1988 102),(R u92 Z3093 92),(R (R (R Z6599 u30 30) u64 64) u128 128)⟩,⟨(R (R Z985 u81 81) u87 87),(R u45 Z2311 45),Z3465,(R (R Z985 u81 81) u87 87)⟩,⟨Z1141,(R u113 Z2557 113),Z3826,Z1141⟩⟩,⟨⟨(R u1 Z206 1),Z1608,(R Z2864 u64 64),(R (R Z5131 u14 14) u78 78)⟩,⟨(R u107 Z551 107),Z2043,Z3153,(R Z7180 u16 16)⟩,⟨Z1018,(R u109 (R u102 Z2360 102) 109),Z3525,Z1018⟩,⟨(R Z1224 u23 23),(R u113 Z2617 113),Z3874,(R Z1224 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 (R u90 Z1346 90) 92),(R u113 Z2714 113),(R (R Z4764 u14 14) u78 78)⟩,⟨Z328,(R u107 Z1827 107),Z2958,(R (R Z5176 u14 14) u78 78)⟩,⟨(R Z747 u16 16),(R u45 (R u43 Z2103 43) 45),(R Z3261 u128 128),(R (R Z7511 u64 64) u128 128)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z2484 u128 128),Z3656,(R (R Z1090 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u90 Z1452 90) 92),Z2782,(R (R Z5063 u14 14) u78 78)⟩,⟨Z365,(R u109 (R u102 Z1924 102) 109),(R u43 Z3018 43),(R (R Z5522 u23 23) u87 87)⟩,⟨(R (R Z829 u76 76) u78 78),(R u107 Z2230 107),Z3390,(R (R Z7836 u64 64) u128 128)⟩,⟨Z1124,(R u49 Z2527 49),Z3762,Z1124⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u90 Z1558 90),(R Z2839 u87 87),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z392,(R u102 Z1992 102),(R u45 Z3115 45),Z6788⟩,⟨Z990,(R u109 Z2317 109),Z3491,Z990⟩,⟨Z1147,(R u49 Z2579 49),Z3830,Z1147⟩⟩,⟨⟨(R u65 Z231 65),Z1617,Z2869,(R (R Z5136 u14 14) u78 78)⟩,⟨(R u107 Z558 107),Z2049,(R (R Z3181 u30 30) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z1022,(R u45 (R u43 Z2393 43) 45),Z3551,Z1022⟩,⟨(R Z1248 u87 87),(R u36 Z2648 36),Z3880,(R Z1248 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1360,(R u113 Z2725 113),(R (R Z4785 u23 23) u87 87)⟩,⟨Z341,(R u36 Z1841 36),Z2983,(R (R Z5182 u14 14) u78 78)⟩,⟨Z758,Z2175,Z3321,(R (R Z7642 u64 64) u128 128)⟩,⟨Z1095,(R u49 Z2495 49),Z3684,Z1095⟩⟩,⟨⟨(R u1 Z91 1),Z1494,(R Z2810 u23 23),(R (R Z5071 u14 14) u78 78)⟩,⟨(R Z378 u16 16),(R u102 Z1975 102),(R u107 Z3042 107),(R (R Z5547 u23 23) u87 87)⟩,⟨(R (R Z908 u17 17) u26 26),(R u107 Z2269 107),Z3418,(R (R Z908 u17 17) u26 26)⟩,⟨Z1131,(R u49 Z2532 49),Z3795,Z1131⟩⟩,⟨⟨(R Z190 u100 100),Z1573,Z2844,(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z402,Z2006,(R u109 Z3137 109),(R (R Z6828 u64 64) u128 128)⟩,⟨Z996,(R u109 Z2327 109),Z3500,Z996⟩,⟨Z1216,(R u113 Z2602 113),Z3860,Z1216⟩⟩,⟨⟨Z247,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z2876,(R (R Z5142 u14 14) u78 78)⟩,⟨Z618,Z2059,(R Z3205 u128 128),(R (R Z7365 u16 16) u30 30)⟩,⟨Z1027,(R u109 (R u107 Z2419 107) 109),Z3575,Z1027⟩,⟨Z1253,Z2676,Z3885,Z1253⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u92 (R u90 Z1334 90) 92),(R u49 Z2682 49),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R (R Z273 u14 14) u38 38),(R u92 Z1663 92),(R Z2887 u128 128),(R (R Z5150 u14 14) u78 78)⟩,⟨(R u109 Z659 109),(R u102 Z2078 102),(R Z3232 u64 64),(R Z7390 u16 16)⟩,⟨(R u92 Z1032 92),(R (R Z2457 u16 16) u44 44),Z3619,(R u92 Z1032 92)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1385 u28 28),(R Z2759 u38 38),(R (R Z4820 u23 23) u87 87)⟩,⟨(R Z351 u87 87),(R u36 Z1856 36),(R u90 Z2990 90),(R (R Z5190 u14 14) u78 78)⟩,⟨Z811,(R u43 Z2222 43),Z3372,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩,⟨Z1102,(R u113 Z2511 113),Z3722,Z1102⟩⟩,⟨⟨(R u65 Z116 65),Z1510,Z2821,(R (R Z5085 u14 14) u78 78)⟩,⟨Z384,(R u102 Z1985 102),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128)⟩,⟨(R Z960 u17 17),(R u45 Z2306 45),Z3460,(R Z960 u17 17)⟩,⟨Z1137,(R u113 Z2554 113),Z3817,Z1137⟩⟩,⟨⟨(R u1 Z195 1),Z1582,Z2853,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u90 Z505 90),Z2022,(R u109 Z3147 109),(R (R Z6981 u64 64) u128 128)⟩,⟨Z1008,(R u109 Z2356 109),Z3519,Z1008⟩,⟨Z1221,(R u113 Z2613 113),Z3866,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u90 Z1340 90),(R u113 Z2708 113),(R (R Z4761 u14 14) u78 78)⟩,⟨Z309,(R u102 Z1775 102),(R u49 Z2902 49),(R (R Z5156 u14 14) u78 78)⟩,⟨(R Z665 u78 78),(R u102 Z2090 102),Z3237,Z7429⟩,⟨Z1038,Z2479,Z3639,Z1038⟩⟩,⟨⟨(R u65 Z65 65),(R u92 (R u90 Z1440 90) 92),(R u102 Z2774 102),(R (R Z5058 u14 14) u78 78)⟩,⟨Z357,(R (R u36 Z1863 36) u44 44),(R u43 Z3005 43),(R (R Z5330 u23 23) u87 87)⟩,⟨(R (R Z824 u76 76) u78 78),(R u107 Z2226 107),Z3380,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩,⟨Z1111,Z2522,Z3759,Z1111⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1550 90),(R Z2836 u87 87),(R (R Z5098 u14 14) u78 78)⟩,⟨Z388,(R u102 Z1989 102),(R u92 Z3098 92),(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨(R Z986 u81 81),(R u45 Z2312 45),Z3467,(R Z986 u81 81)⟩,⟨Z1143,(R u113 Z2558 113),Z3827,Z1143⟩⟩,⟨⟨(R u1 Z207 1),Z1610,(R Z2865 u64 64),(R (R Z5132 u14 14) u78 78)⟩,⟨(R u107 Z554 107),Z2044,Z3158,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨Z1019,(R u109 Z2361 109),Z3545,Z1019⟩,⟨Z1240,Z2628,Z3875,Z1240⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 (R u90 Z1347 90) 92),(R u113 Z2718 113),(R (R Z4765 u14 14) u78 78)⟩,⟨Z330,(R u107 Z1828 107),Z2973,(R (R Z5177 u14 14) u78 78)⟩,⟨(R Z748 u16 16),(R u109 (R u107 Z2129 107) 109),(R Z3262 u128 128),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z2485 u128 128),Z3660,(R (R Z1091 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u90 Z1454 90) 92),Z2787,(R (R Z5066 u14 14) u78 78)⟩,⟨Z366,(R u109 (R u102 Z1925 102) 109),(R u107 Z3031 107),(R (R Z5528 u23 23) u87 87)⟩,⟨(R (R Z904 u17 17) u26 26),(R u107 Z2238 107),Z3392,(R (R Z7842 u64 64) u128 128)⟩,⟨Z1125,(R u49 Z2528 49),Z3763,Z1125⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u90 Z1563 90),Z2840,(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z396,(R u102 Z1993 102),(R u45 Z3117 45),Z6794⟩,⟨Z992,(R u109 Z2320 109),Z3495,Z992⟩,⟨Z1201,(R u49 Z2588 49),Z3854,Z1201⟩⟩,⟨⟨(R u65 Z232 65),Z1625,Z2870,(R (R Z5137 u14 14) u78 78)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u36 Z2054 36),(R (R Z3182 u30 30) u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1023 92),(R u45 (R u43 Z2394 43) 45),Z3555,(R u92 Z1023 92)⟩,⟨(R Z1250 u87 87),Z2650,Z3881,(R Z1250 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1371,(R u113 Z2726 113),Z4795⟩,⟨Z344,(R u36 Z1844 36),Z2984,(R (R Z5184 u14 14) u78 78)⟩,⟨Z773,(R Z2176 u44 44),Z3322,(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨Z1096,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3708,Z1096⟩⟩,⟨⟨(R u1 Z100 1),Z1497,Z2815,(R (R Z5072 u14 14) u78 78)⟩,⟨(R Z379 u16 16),(R u102 Z1976 102),(R u107 Z3044 107),(R (R Z5548 u23 23) u87 87)⟩,⟨(R Z932 u81 81),(R u107 Z2271 107),Z3434,(R Z932 u81 81)⟩,⟨Z1133,(R u113 Z2549 113),Z3810,Z1133⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1575,Z2846,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z404,Z2017,(R u109 Z3139 109),(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨Z999,(R u109 Z2328 109),Z3501,Z999⟩,⟨Z1217,(R u113 Z2603 113),Z3861,Z1217⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z1649 u16 16) u30 30) u64 64),Z2878,(R (R Z5143 u14 14) u78 78)⟩,⟨(R u45 Z631 45),(R u36 Z2066 36),(R Z3206 u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z1028,(R u109 (R u107 Z2420 107) 109),Z3613,Z1028⟩,⟨(R (R Z1275 u17 17) u26 26),(R Z2677 u100 100),Z3886,(R (R Z1275 u17 17) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u92 (R u90 Z1335 90) 92),(R u49 Z2686 49),(R (R Z4756 u14 14) u78 78)⟩,⟨(R u102 Z289 102),(R u92 Z1668 92),(R Z2890 u128 128),(R (R Z5153 u14 14) u78 78)⟩,⟨(R u109 Z660 109),(R u102 Z2079 102),(R Z3234 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1033 92),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3620,(R u92 Z1033 92)⟩⟩,⟨⟨(R u65 Z62 65),(R u92 Z1388 92),(R u102 Z2763 102),(R (R Z4822 u23 23) u87 87)⟩,⟨Z353,(R (R u36 Z1858 36) u44 44),(R u90 Z2991 90),(R (R Z5191 u14 14) u78 78)⟩,⟨Z812,(R u43 Z2223 43),Z3373,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩,⟨Z1105,(R u113 Z2512 113),Z3733,Z1105⟩⟩,⟨⟨(R u65 Z117 65),Z1515,Z2827,(R (R Z5087 u14 14) u78 78)⟩,⟨Z385,(R u102 Z1986 102),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z6597 u30 30) u64 64) u128 128)⟩,⟨(R (R Z983 u81 81) u87 87),(R u45 Z2309 45),Z3463,(R (R Z983 u81 81) u87 87)⟩,⟨Z1139,(R u113 Z2555 113),Z3818,Z1139⟩⟩,⟨⟨(R u1 Z200 1),Z1585,Z2856,(R (R Z5127 u14 14) u78 78)⟩,⟨(R u43 (R u12 Z519 12) 43),Z2032,(R u109 Z3150 109),(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨Z1016,(R u109 (R u102 Z2357 102) 109),Z3521,Z1016⟩,⟨(R Z1222 u23 23),(R u113 Z2614 113),Z3868,(R Z1222 u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u92 (R u90 Z1344 90) 92),(R u113 Z2712 113),(R (R Z4762 u14 14) u78 78)⟩,⟨(R Z321 u23 23),(R (R Z1781 u97 97) u100 100),Z2942,(R (R Z5174 u14 14) u78 78)⟩,⟨Z724,(R u102 Z2091 102),(R Z3258 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1063 u17 17) u23 23),(R Z2482 u128 128),Z3652,(R (R Z1063 u17 17) u23 23)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 (R u90 Z1441 90) 92),(R u102 Z2776 102),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z359,Z1890,(R u43 Z3009 43),(R (R Z5419 u23 23) u87 87)⟩,⟨(R (R Z826 u76 76) u78 78),(R u107 Z2228 107),Z3382,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩,⟨Z1114,(R u49 Z2523 49),Z3760,Z1114⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1552 90),(R Z2837 u87 87),(R (R Z5099 u14 14) u78 78)⟩,⟨Z389,(R u102 Z1990 102),Z3105,Z6779⟩,⟨(R (R Z988 u81 81) u87 87),(R u109 Z2315 109),Z3488,(R (R Z988 u81 81) u87 87)⟩,⟨Z1144,Z2575,Z3828,Z1144⟩⟩,⟨⟨(R u65 Z221 65),Z1611,(R Z2866 u64 64),(R (R Z5134 u14 14) u78 78)⟩,⟨(R u107 Z556 107),Z2046,Z3163,(R Z7299 u16 16)⟩,⟨(R u92 Z1020 92),(R u109 (R u102 Z2363 102) 109),Z3546,(R u92 Z1020 92)⟩,⟨Z1243,(R u36 Z2645 36),Z3876,Z1243⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R u90 Z1348 90) 92),(R u113 Z2719 113),(R (R Z4766 u14 14) u78 78)⟩,⟨Z331,(R (R Z1833 u97 97) u100 100),(R u90 Z2976 90),(R (R Z5179 u14 14) u78 78)⟩,⟨(R Z749 u16 16),(R u109 (R u107 Z2140 107) 109),Z3263,(R (R Z7577 u64 64) u128 128)⟩,⟨(R Z1093 u81 81),(R u49 Z2490 49),Z3680,(R Z1093 u81 81)⟩⟩,⟨⟨Z88,Z1466,Z2795,(R (R Z5069 u14 14) u78 78)⟩,⟨Z369,(R u109 Z1930 109),(R u107 Z3037 107),(R (R Z5529 u23 23) u87 87)⟩,⟨(R Z906 u17 17),(R u107 Z2240 107),Z3394,(R Z906 u17 17)⟩,⟨Z1127,(R u49 Z2529 49),Z3764,Z1127⟩⟩,⟨⟨(R Z188 u76 76),(R Z1569 u78 78),Z2841,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z398,(R u102 Z1995 102),(R u45 Z3121 45),Z6801⟩,⟨Z993,(R u109 Z2323 109),Z3496,Z993⟩,⟨Z1212,(R u49 Z2590 49),Z3858,Z1212⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1646 u16 16) u28 28) u30 30),Z2872,(R (R Z5138 u14 14) u78 78)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u36 Z2055 36),Z3193,(R Z7345 u16 16)⟩,⟨Z1025,(R u45 (R u43 Z2395 43) 45),Z3557,Z1025⟩,⟨(R Z1251 u87 87),Z2667,Z3883,(R Z1251 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1374,Z2734,Z4796⟩,⟨(R Z347 u87 87),(R u36 Z1849 36),(R u90 Z2985 90),(R (R Z5187 u14 14) u78 78)⟩,⟨Z774,Z2202,Z3326,(R (R Z7666 u64 64) u128 128)⟩,⟨Z1098,(R u113 Z2506 113),Z3713,Z1098⟩⟩,⟨⟨(R u1 Z102 1),Z1499,Z2816,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z380,(R u102 Z1981 102),Z3052,(R (R Z5550 u23 23) u87 87)⟩,⟨(R (R Z957 u17 17) u23 23),(R u107 Z2274 107),Z3436,(R (R Z957 u17 17) u23 23)⟩,⟨Z1134,(R u113 Z2550 113),Z3811,Z1134⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1576,Z2847,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R u1 Z414 1),Z2018,(R u109 Z3141 109),(R (R Z6873 u64 64) u128 128)⟩,⟨Z1001,(R u45 Z2330 45),Z3505,Z1001⟩,⟨Z1218,(R u113 Z2604 113),Z3862,Z1218⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z1650 u16 16) u28 28) u64 64),Z2879,(R (R Z5144 u14 14) u78 78)⟩,⟨(R u45 Z633 45),(R u36 Z2067 36),(R Z3207 u128 128),(R Z7370 u16 16)⟩,⟨(R u92 Z1029 92),(R u109 (R u107 Z2421 107) 109),Z3614,(R u92 Z1029 92)⟩,⟨(R (R Z1279 u17 17) u26 26),(R Z2678 u100 100),(R (R Z4751 u14 14) u78 78),(R (R Z1279 u17 17) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 (R u90 Z1337 90) 92),(R u49 Z2688 49),(R (R Z4757 u14 14) u78 78)⟩,⟨(R Z294 u78 78),Z1731,(R Z2891 u128 128),(R (R Z5154 u14 14) u78 78)⟩,⟨(R u109 Z663 109),Z2083,(R Z3235 u64 64),Z7399⟩,⟨Z1034,(R (R Z2459 u16 16) u64 64),Z3632,Z1034⟩⟩,⟨⟨(R u65 Z63 65),(R u92 Z1391 92),(R u102 Z2772 102),Z4894⟩,⟨Z354,(R (R u36 Z1859 36) u44 44),Z2993,(R (R Z5192 u14 14) u78 78)⟩,⟨Z813,(R u43 Z2224 43),Z3375,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩,⟨Z1107,(R u113 Z2515 113),Z3756,Z1107⟩⟩,⟨⟨(R u65 Z126 65),Z1518,Z2830,(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z386,(R u102 Z1987 102),Z3092,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩,⟨(R (R Z984 u81 81) u87 87),(R u45 Z2310 45),Z3464,(R (R Z984 u81 81) u87 87)⟩,⟨Z1140,(R u113 Z2556 113),Z3825,Z1140⟩⟩,⟨⟨(R u1 Z205 1),Z1601,Z2859,(R (R Z5128 u14 14) u78 78)⟩,⟨(R u43 (R u12 Z522 12) 43),Z2041,(R u109 Z3151 109),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R u92 Z1017 92),(R u109 Z2358 109),Z3524,(R u92 Z1017 92)⟩,⟨(R Z1223 u23 23),(R u113 Z2616 113),Z3873,(R Z1223 u23 23)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u92 (R u90 Z1345 90) 92),(R u113 Z2713 113),(R (R Z4763 u14 14) u78 78)⟩,⟨(R Z323 u23 23),(R u43 (R u36 Z1789 36) 43),Z2946,(R (R Z5175 u14 14) u78 78)⟩,⟨(R Z746 u16 16),(R Z2100 u100 100),(R Z3260 u128 128),Z7507⟩,⟨(R (R Z1065 u17 17) u23 23),Z2483,Z3654,(R (R Z1065 u17 17) u23 23)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 (R u90 Z1443 90) 92),(R u102 Z2780 102),(R (R Z5062 u14 14) u78 78)⟩,⟨Z363,(R u109 (R u102 Z1918 102) 109),(R u43 Z3015 43),(R (R Z5430 u23 23) u87 87)⟩,⟨(R Z827 u78 78),(R u107 Z2229 107),Z3388,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩,⟨Z1122,(R u49 Z2526 49),Z3761,Z1122⟩⟩,⟨⟨Z141,(R u90 Z1556 90),(R Z2838 u87 87),(R (R Z5101 u14 14) u78 78)⟩,⟨Z391,(R u102 Z1991 102),(R u45 Z3108 45),Z6781⟩,⟨Z989,(R u109 Z2316 109),Z3489,Z989⟩,⟨Z1146,(R u49 Z2576 49),Z3829,Z1146⟩⟩,⟨⟨(R u65 Z226 65),Z1614,Z2867,(R (R Z5135 u14 14) u78 78)⟩,⟨(R u107 Z557 107),Z2048,(R Z3179 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨Z1021,(R u45 (R u43 Z2383 43) 45),Z3550,Z1021⟩,⟨Z1247,(R u36 Z2647 36),Z3878,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u90 Z1350 90),(R u113 Z2720 113),(R (R Z4767 u14 14) u78 78)⟩,⟨Z335,(R u36 Z1840 36),(R u90 Z2979 90),(R (R Z5180 u14 14) u78 78)⟩,⟨Z752,Z2155,Z3317,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1094 u81 81) u87 87),(R u49 Z2491 49),Z3683,(R (R Z1094 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z89 1),Z1477,(R Z2809 u23 23),(R (R Z5070 u14 14) u78 78)⟩,⟨Z372,(R u109 Z1931 109),(R u107 Z3041 107),(R (R Z5538 u23 23) u87 87)⟩,⟨(R (R Z907 u17 17) u26 26),(R u107 Z2241 107),Z3412,(R (R Z907 u17 17) u26 26)⟩,⟨Z1128,(R u49 Z2530 49),Z3765,Z1128⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1572,Z2843,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z399,Z1996,(R u109 Z3134 109),Z6824⟩,⟨Z995,(R u109 Z2325 109),Z3498,Z995⟩,⟨Z1215,(R u49 Z2591 49),Z3859,Z1215⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1647 u28 28) u30 30) u64 64),Z2873,(R (R Z5141 u14 14) u78 78)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u36 Z2056 36),Z3204,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨(R u92 Z1026 92),(R u109 (R u107 Z2409 107) 109),Z3560,(R u92 Z1026 92)⟩,⟨(R Z1252 u87 87),(R Z2675 u100 100),Z3884,(R Z1252 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1377,Z2749,Z4806⟩,⟨(R Z349 u87 87),(R u36 Z1850 36),(R u90 Z2987 90),(R (R Z5188 u14 14) u78 78)⟩,⟨Z775,Z2204,Z3328,(R (R Z7681 u64 64) u128 128)⟩,⟨Z1099,(R u113 Z2507 113),Z3716,Z1099⟩⟩,⟨⟨(R u1 Z104 1),Z1501,Z2818,(R (R Z5076 u14 14) u78 78)⟩,⟨Z381,(R u102 Z1982 102),(R (R Z3073 u44 44) u64 64),(R (R Z5583 u23 23) u87 87)⟩,⟨(R (R Z958 u17 17) u23 23),(R u45 Z2299 45),Z3437,(R (R Z958 u17 17) u23 23)⟩,⟨Z1135,(R u113 Z2551 113),Z3813,Z1135⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1578,Z2850,(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z459,Z2020,(R u109 Z3143 109),(R (R Z6883 u64 64) u128 128)⟩,⟨Z1002,(R u45 Z2332 45),Z3506,Z1002⟩,⟨Z1219,(R u113 Z2605 113),Z3863,Z1219⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z2882,(R (R Z5145 u14 14) u78 78)⟩,⟨(R u45 Z634 45),(R u36 Z2068 36),(R Z3208 u128 128),(R Z7383 u16 16)⟩,⟨(R u92 Z1030 92),Z2435,Z3616,(R u92 Z1030 92)⟩,⟨(R u90 Z1281 90),(R Z2679 u100 100),(R (R Z4752 u14 14) u78 78),(R u90 Z1281 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13751 ok13751)
