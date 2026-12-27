import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s39244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 1153029266276384782) (lf 90117)) (node (lf 11611234469) (lf 1135030264486920288) (lf 1153029269497610302) (lf 11611234469)) (node (lf 1646665) (lf 7084387493895012302902) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 17181179999) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171595) (lf 3440961) (lf 140749300826160) (lf 1171595)) (node (lf 16443220147) (lf 9297996766251510611992) (lf 16443220147) (lf 16443220147)) (node (lf 131405666967751) (lf 9150593969139103825978) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 936845485086998576) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 3457393) (lf 8560136017098110894116) (lf 14295408773)) (node (lf 16711688377) (lf 12214255646) (lf 16711688377) (lf 16711688377)) (node (lf 974937) (lf 8265096221399022469198) (lf 974937) (lf 974937)) (node (lf 141303419363505) (lf 140753327775852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572064459407374) (lf 1335342) (lf 8781505959779352690736) (lf 86441664369572064459407374)) (node (lf 105565935583414) (lf 918844286689706056) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056395) (lf 1004393985898496014) (lf 2056395) (lf 2056395)) (node (lf 113643491687329514818043960) (lf 8560090965708674318344) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1089541) (lf 3178773) (lf 8707691946493453205524) (lf 1089541)) (node (lf 61026184060967) (lf 83565970964504) (lf 1153052360450097232) (lf 61026184060967)) (node (lf 119311039013061) (lf 7822338321638029361206) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449944167) (lf 140752454975524) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154239499) (lf 3375437) (lf 1044938478381236284) (lf 3154239499)) (node (lf 1098981675118133396) (lf 7600977376260437671960) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5436465229) (lf 112163071557696) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823917) (lf 950373882530496562) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 8781442903887011250214) (lf 10330428896601853558792)) (node (lf 105015911211163) (lf 1008916274136809502) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 9298276022413756923988) (lf 1827015) (lf 1827015)) (node (lf 9445818464106941382832) (lf 765699906710355976) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11611185285) (lf 1116994970222878778) (lf 8707691962986127622194) (lf 11611185285)) (node (lf 141300197744825) (lf 16912842876) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980353237) (lf 1062972117136277518) (lf 16980353237) (lf 16980353237)) (node (lf 9445854497302812360920) (lf 7674701293364533772296) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 1098968479770247204) (lf 13221798021)) (node (lf 4362477615) (lf 954857689203769368) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1099000915765919782) (lf 8121098345) (lf 8121098345))) (node (node (lf 5436219407) (lf 3539285) (lf 1044949473497514064) (lf 5436219407)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858317001) (lf 8855355999663247949896) (lf 114912858317001) (lf 114912858317001)) (node (lf 110620845065368920025317422) (lf 140751649833016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6789122479188201341064) (lf 1135014318682636312) (lf 8560090984400371990570) (lf 6789122479188201341064)) (node (lf 106115557187757) (lf 1117009263874179102) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973286937) (lf 950349690455752712) (lf 5973286937) (lf 5973286937)) (node (lf 13724936103172250681444) (lf 6789140484234552836104) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3288653833) (lf 12885450816) (lf 8707746009480191049784) (lf 3288653833)) (node (lf 565315) (lf 927847081589604398) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 1044951121959649300) (lf 141302345441489) (lf 141302345441489)) (node (lf 68727329366077) (lf 738678309348737038) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 204809) (lf 3162419) (lf 828755800662409258) (lf 204809)) (node (lf 11289920813158002606098) (lf 7379517368183718068248) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12249124504285601153092) (lf 7822338323837052616762) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117024664621449416) (lf 1062965521945559082) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10182981044251920580612) (lf 3162467) (lf 6936723459416915230756) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 109955994992670) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745107) (lf 138551887888456) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1071979319612260414) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805797013) (lf 131954482479134) (lf 1153019372953288752) (lf 10805797013)) (node (lf 2072765) (lf 138550008840238) (lf 2072765) (lf 2072765)) (node (lf 679963) (lf 1004407179635572744) (lf 679963) (lf 679963)) (node (lf 9298276040563618513108) (lf 7010528434717234380808) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10920940896786848186376) (lf 13691543628) (lf 7674728343549600366652) (lf 10920940896786848186376)) (node (lf 117111478853765) (lf 1135020364117164078) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 122608164274236) (lf 1876131) (lf 1876131)) (node (lf 141304224686305) (lf 7010528438015769264142) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1153035863346249742) (lf 1138821)) (node (lf 130304007577765) (lf 15033983072) (lf 8707908142365311565886) (lf 130304007577765)) (node (lf 57729796874249) (lf 7822257256844736544822) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1004396186398179364) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3547567) (lf 140749435043890) (lf 10403045515)) (node (lf 12685090981) (lf 7822284261949826400280) (lf 12685090981) (lf 12685090981)) (node (lf 113813078204559) (lf 131953878499386) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 1044957720908464176) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563219) (lf 3178869) (lf 1153025969217847332) (lf 2080563219)) (node (lf 1531963) (lf 1008908577555300382) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 123159127523406) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 720654014831771656) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123708011454617) (lf 954870335600754742) (lf 8560226095687728234544) (lf 123708011454617)) (node (lf 1581121) (lf 1008918478260535372) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1004399483456716814) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 7674674271766769500168) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 7674728321559367811092) (lf 2483200005)) (node (lf 25841409253391) (lf 900803493189894168) (lf 1153052362060709992) (lf 25841409253391)) (node (lf 119310502109321) (lf 7822347328837284118582) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 950357389050527782) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3490125) (lf 882809991307231294) (lf 5301854223)) (node (lf 31339772796967) (lf 112160387203096) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223439) (lf 8855392024062220468288) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590605) (lf 1098994319501459506) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573028832560988168) (lf 3416479) (lf 1153022670817132582) (lf 10330573028832560988168)) (node (lf 9224227824150620029098) (lf 13422362654) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1630359) (lf 131956428636256) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 846764700003172360) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811120685952352403462) (lf 900827140743299136) (lf 8707908135768241799218) (lf 88859811120685952352403462)) (node (lf 106115557171361) (lf 927841584031383598) (lf 106115557171361) (lf 106115557171361)) (node (lf 2072797) (lf 140751649488910) (lf 2072797) (lf 2072797)) (node (lf 9445854497302006923448) (lf 8560172030501967134728) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 801732003874881574) (lf 4764852231)) (node (lf 7583834161) (lf 11543969816) (lf 7583834161) (lf 7583834161)) (node (lf 13893214411) (lf 9150449853951027707962) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 1004399485335765034) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 149538950479886) (lf 3539287) (lf 1062977066146562152) (lf 149538950479886)) (node (lf 135802505322675) (lf 9298275989428408090648) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178595529) (lf 9150512912042392404040) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 950373883201585212) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7969822190145161576584) (lf 13087473688) (lf 1153022671085568042) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 1117015860944044062) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 950352988990685192) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028083) (lf 8707601867903835865096) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7046750217) (lf 1008916280780783688) (lf 8560226100085774745656) (lf 7046750217)) (node (lf 1663171) (lf 1135012667535654958) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 116009483894820) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050138345532) (lf 801728704132038670) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 1098971778305130538) (lf 110511187370119)) (node (lf 16308953267) (lf 8264961083723387158552) (lf 16308953267) (lf 16308953267)) (node (lf 14027432133) (lf 9298077849736501100602) (lf 14027432133) (lf 14027432133)) (node (lf 7315742763) (lf 1098994318964588586) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3178857) (lf 8707610890496253411364) (lf 10268876947)) (node (lf 66524279136281) (lf 136347495284766) (lf 66524279136281) (lf 66524279136281)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1062965523690389572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684894357) (lf 286750) (lf 8707691961886615994416) (lf 12684894357)) (node (lf 35738356244527) (lf 1008906383632629814) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608356753915930) (lf 936823495659749384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 6789194527430081380360) (lf 8121147447) (lf 8121147447))) (node (node (lf 10994736874783047434250) (lf 1008922877850550356) (lf 8560226102284798001212) (lf 10994736874783047434250)) (node (lf 7822338331541218279556) (lf 1117009263874179118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 116011631378500) (lf 1892515) (lf 1892515)) (node (lf 141303956250817) (lf 7674638246268285353998) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1153055654555844622) (lf 1204359)) (node (lf 15906218149) (lf 16107462768) (lf 1153035866970128452) (lf 15906218149)) (node (lf 99135754527527676485877768) (lf 9297996782744185028662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 1004403882979688484) (lf 15638241477) (lf 15638241477))) (node (node (lf 1417355) (lf 3293509) (lf 936849888300892216) (lf 1417355)) (node (lf 16443187365) (lf 105563317338136) (lf 16443187365) (lf 16443187365)) (node (lf 8191291231262545068174) (lf 7822320312737077985344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590604) (lf 1098994319367241776) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893319) (lf 3252619) (lf 8707908128071660404772) (lf 10268893319)) (node (lf 33539064487979) (lf 12482723870) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 138552290541646) (lf 1777875) (lf 1777875)) (node (lf 141303419314385) (lf 6936615357632695353352) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 13087719478) (lf 8707908134668730171440) (lf 352291)) (node (lf 35738222010417) (lf 1135023665873649748) (lf 35738222010417) (lf 35738222010417)) (node (lf 6241820749) (lf 950362884998135822) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 9002839845076273135624) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000343173) (lf 3473689) (lf 801730904363253796) (lf 10000343173)) (node (lf 61026049810447) (lf 1008889885857398808) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 9150539923744552026166) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1004406082137194534) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597698182) (lf 3440975) (lf 1071961175657136190) (lf 9597698182)) (node (lf 93696104730989123407757334) (lf 113259898847256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436448841) (lf 8855446067257749012544) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 1004407182856798264) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462601) (lf 3383707) (lf 8560145025396877279270) (lf 101715094462601)) (node (lf 1548349) (lf 1135019264605519902) (lf 1548349) (lf 1548349)) (node (lf 6510288981) (lf 9298276037806919712880) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 1044923083607834632) (lf 16846315699) (lf 16846315699))) (node (node (lf 126455045701766) (lf 1008911880586788928) (lf 8560136028093227171896) (lf 126455045701766)) (node (lf 141300197695665) (lf 12214255662) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843423) (lf 1004393986301149204) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 8781587002582412951560) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 936839992696242214) (lf 13355786375)) (node (lf 12886352044) (lf 927825091356901400) (lf 12886352044) (lf 12886352044)) (node (lf 1679437) (lf 7600959380553625829434) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 950362886877184042) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422724115) (lf 3318163) (lf 1071986464424575084) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 109962706092062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353741) (lf 8855446071655795523656) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436235982) (lf 1062972120223285308) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2080595979) (lf 102265520603166) (lf 1153025969620500522) (lf 2080595979)) (node (lf 12953559213) (lf 1135039055815114782) (lf 12953559213) (lf 12953559213)) (node (lf 15101272217) (lf 950357387037261832) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028069) (lf 6789149491433807593480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825508361) (lf 1135017070347386952) (lf 8707908139066776682552) (lf 3825508361)) (node (lf 46734412128261) (lf 13422362670) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397715736690848) (lf 116009886548010) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445872513900345131196) (lf 936836692953399310) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 109960357789828) (lf 3391803) (lf 846773497706807344) (lf 109960357789828)) (node (lf 133603213631667) (lf 100065759117336) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898132676) (lf 9298086856935755857978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1004400585250062384) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253525) (lf 3260781) (lf 7010555471708161441828) (lf 1253525)) (node (lf 8120639513) (lf 864791188308672542) (lf 8120639513) (lf 8120639513)) (node (lf 102762089264516544363790356) (lf 9150593979034708475980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 140751650029648) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832607393) (lf 107214867365946) (lf 7674692308155511570480) (lf 14832607393)) (node (lf 35738356146207) (lf 864793394579767354) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 1062965519663857672) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 8560081958509419560968) (lf 16577880247) (lf 16577880247))) (node (node (lf 837764100167843978) (lf 1135023665269669972) (lf 1153049060572987452) (lf 837764100167843978)) (node (lf 1630279) (lf 1117015860944044078) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 127558315409512) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 9002839848374808018958) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1335435) (lf 3440913) (lf 1098966279941685268) (lf 1335435)) (node (lf 26941189349391) (lf 16644333688) (lf 8781695128555888640080) (lf 26941189349391)) (node (lf 110514274869385) (lf 9150449851752004452406) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1044957720103157796) (lf 15906676901) (lf 15906676901))) (node (node (lf 1679533) (lf 3408201) (lf 1098979474886524984) (lf 1679533)) (node (lf 846777896962130068) (lf 8855337958876459368472) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1712209) (lf 7600977398250670227520) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 1004403883919212594) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 819738705199775878) (lf 3449251) (lf 6936768496512700645414) (lf 819738705199775878)) (node (lf 94905178124558541550665754) (lf 1116998268757737502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777815) (lf 123159530176596) (lf 1777815) (lf 1777815)) (node (lf 9445818464107210014928) (lf 6789068426640514777096) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1400995) (lf 918841538850160698) (lf 1153051258790969392) (lf 1400995)) (node (lf 1441187618913452080) (lf 15033794656) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15101305037) (lf 950373880114577422) (lf 15101305037) (lf 15101305037)) (node (lf 141303956185305) (lf 8560136001704948105224) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1351813) (lf 3408159) (lf 936838893184614436) (lf 1351813)) (node (lf 61027123585039) (lf 10200793112) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560226109437932765320) (lf 9150593966940080570422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1044957720237375526) (lf 15503777959) (lf 15503777959))) (node (node (lf 13825597574) (lf 3375445) (lf 1044942876427747396) (lf 13825597574)) (node (lf 135802102669491) (lf 9298113859841822457880) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 136352327729216) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1062965522885083192) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 918841536568459288) (lf 1153049059096592422) (lf 101715631349897)) (node (lf 1423205656265465914) (lf 1135020364117164062) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6510288969) (lf 1004380791356112904) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 140748226887688) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3825524773) (lf 1135012670153392192) (lf 7674701319752812838968) (lf 3825524773)) (node (lf 9445602264933595545776) (lf 1080966172666970158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 950360686377500692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846250171) (lf 9003056017858387312648) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 1098969579281874982) (lf 11208417415)) (node (lf 131954281685164) (lf 1134990677302951960) (lf 131954281685164) (lf 131954281685164)) (node (lf 100344827939109294114947140) (lf 9150485882748046737466) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465828) (lf 950367284923760682) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3473761) (lf 140753461575790) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1409054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898670284) (lf 9150666034429723279432) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 1004410481794383934) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269899) (lf 116561319460894) (lf 8707908131370195288106) (lf 1269899)) (node (lf 139101174472877) (lf 16912449566) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150593986187708924056) (lf 828737104602660872) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114389) (lf 8707610875103090622472) (lf 16712114389) (lf 16712114389))) (node (node (lf 7046897713) (lf 1008918477656555596) (lf 1153052358839484472) (lf 7046897713)) (node (lf 117111747322053) (lf 1135019264605519918) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 101165807853624) (lf 1892581) (lf 1892581)) (node (lf 9445872510601273245884) (lf 1098966279539032078) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2885804043) (lf 3326269) (lf 1044931881311469616) (lf 2885804043)) (node (lf 12416606357) (lf 7600896311467144855576) (lf 12416606357) (lf 12416606357)) (node (lf 100949364644900102929465358) (lf 9150539925943575281722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1004406082808283184) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295441557) (lf 3211631) (lf 6936804524210208047140) (lf 14295441557)) (node (lf 106115288719513) (lf 954863182198259742) (lf 106115288719513) (lf 106115288719513)) (node (lf 8117540287063797563540) (lf 131955086458956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 1099005866588143720) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960965571011592206) (lf 1409059) (lf 7231979457584931782704) (lf 10551960965571011592206)) (node (lf 34638307647519) (lf 1080966176693944378) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826971) (lf 140752454746120) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 6789203534629336137736) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1053944578863022218) (lf 1080987066810892384) (lf 1153052359107919932) (lf 1053944578863022218)) (node (lf 15503794375) (lf 16107044910) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 130856850292846) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 1153024868229808142) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 155659) (lf 3260675) (lf 8707800029585975410702) (lf 155659)) (node (lf 130303739125925) (lf 15033172003) (lf 8560226103384309628990) (lf 130303739125925)) (node (lf 57729796874309) (lf 7379535399074901999670) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 17181696160) (lf 7315693637) (lf 7315693637))) (node (node (lf 1269899) (lf 3473729) (lf 846774597218435122) (lf 1269899)) (node (lf 12013838485) (lf 102264782405656) (lf 12013838485) (lf 12013838485)) (node (lf 114912858267791) (lf 123157785346106) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722712141) (lf 950373882396278832) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1237015) (lf 3482023) (lf 8707709969688055742500) (lf 1237015)) (node (lf 16711622809) (lf 864793387331960862) (lf 16711622809) (lf 16711622809)) (node (lf 729111) (lf 9150539936938691559502) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 140753327874156) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12953329817) (lf 1597486) (lf 1153025970023153712) (lf 12953329817)) (node (lf 12886466746) (lf 954873083708735560) (lf 12886466746) (lf 12886466746)) (node (lf 1663131) (lf 950352989393338382) (lf 1663131) (lf 1663131)) (node (lf 13872496543862660726840) (lf 6936804508817045258248) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 1153022669609173012) (lf 1409359877)) (node (lf 34637904994319) (lf 819738698689265688) (lf 1153055658985029712) (lf 34637904994319)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 950352991003951142) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080497671) (lf 3391821) (lf 1062952876890751036) (lf 2080497671)) (node (lf 1098981675520786580) (lf 8265060162915189489688) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 53331750412361) (lf 7822347334334842257472) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 1044951123972915250) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573011789929414664) (lf 3219847) (lf 1153018272770555942) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 1080973869248479262) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 136353669906516) (lf 2023647) (lf 2023647)) (node (lf 9445818463007429755056) (lf 792721504474628104) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15369347237) (lf 1135009371618508858) (lf 1153024870645727282) (lf 15369347237)) (node (lf 106115691323553) (lf 837769590141796398) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810645) (lf 1071979316391034894) (lf 1810645) (lf 1810645)) (node (lf 9445854497302812360888) (lf 8560145008904202862600) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1105927) (lf 3178789) (lf 140748495519780) (lf 1105927)) (node (lf 62126769446959) (lf 1008900884732313624) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302231115) (lf 138550679928886) (lf 5302231115) (lf 5302231115)) (node (lf 7584161865) (lf 140751649685542) (lf 7584161865) (lf 7584161865))) (node (node (lf 5436219401) (lf 3359063) (lf 1062963872007028816) (lf 5436219401)) (node (lf 135802102669479) (lf 9150666008041444212760) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085573325) (lf 9298077857433082495048) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503516619794991923246) (lf 140752455139384) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7969714099905612644488) (lf 10200834072) (lf 1153019372550635562) (lf 7969714099905612644488)) (node (lf 12953559227) (lf 1135023662652096542) (lf 12953559227) (lf 12953559227)) (node (lf 8120901657) (lf 1004392885984198664) (lf 8120901657) (lf 8120901657)) (node (lf 13724918087124272316500) (lf 6936714436824497684488) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7046832167) (lf 13087801408) (lf 8781532985775163473976) (lf 7046832167)) (node (lf 581699) (lf 954868679756480558) (lf 581699) (lf 581699)) (node (lf 123709622460577) (lf 1062965520469164052) (lf 123709622460577) (lf 123709622460577)) (node (lf 68726792364093) (lf 747685508603494414) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4899151881) (lf 3227955) (lf 846770199171924010) (lf 4899151881)) (node (lf 11289920815357025861650) (lf 7527091320773662916632) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12249124504285802504260) (lf 8265060181606887161914) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1925227) (lf 1062972119015325738) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678052057092) (lf 3195235) (lf 7010510435711887654948) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 112155286683678) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728707) (lf 8265069198701746569292) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 1099000917376532542) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1319067) (lf 136352529055774) (lf 7010591507102250238000) (lf 1319067)) (node (lf 16980091053) (lf 1409070) (lf 16980091053) (lf 16980091053)) (node (lf 1007691) (lf 950367282642059272) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 7231889363602151653384) (lf 2023543) (lf 2023543))) (node (node (lf 1400875) (lf 13691805772) (lf 8560172059089269456956) (lf 1400875)) (node (lf 125908377247941) (lf 13825065006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 104464342736958) (lf 1925351) (lf 1925351)) (node (lf 141304224686273) (lf 6936768483318561112078) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1153049057485979662) (lf 1204357)) (node (lf 12685025453) (lf 1117024662070427760) (lf 1153049060707205182) (lf 12685025453)) (node (lf 99135754527527676485877828) (lf 8264979114614571089974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 950356289404665892) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3178821) (lf 846777895753318456) (lf 11476787339)) (node (lf 12685090965) (lf 8855301930079440338968) (lf 12685090965) (lf 12685090965)) (node (lf 131405532717199) (lf 9298276008120105762874) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792429645) (lf 1062965522348212272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2080563207) (lf 3228021) (lf 7674728330355460833316) (lf 2080563207)) (node (lf 34638710399027) (lf 1080966172666970142) (lf 34638710399027) (lf 34638710399027)) (node (lf 581655) (lf 131955220676686) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 6051171642093026263048) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 123158188531864) (lf 1008906383028650038) (lf 8707800048277673082928) (lf 123158188531864)) (node (lf 35738356260921) (lf 13691617356) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 950357387439915022) (lf 6510321749) (lf 6510321749)) (node (lf 141303956300009) (lf 8560117987306438590472) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 747687708834709540) (lf 4630683653)) (node (lf 61026049810471) (lf 918817891967811608) (lf 1153052362329145452) (lf 61026049810471)) (node (lf 128106595131529) (lf 113261912113206) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 950360687585460262) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3539277) (lf 936853186835775550) (lf 5301985295)) (node (lf 34638441930791) (lf 7822347312344609701912) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965263) (lf 9150539929242110165056) (lf 7583965263) (lf 7583965263)) (node (lf 139104127590573) (lf 140752455090226) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560971784) (lf 3441021) (lf 8560136018197622521894) (lf 10330573028832560971784)) (node (lf 9224227824150620029082) (lf 1008918473160097822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023575) (lf 9298276029010826690656) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 855771899257929736) (lf 16846332147) (lf 16846332147))) (node (node (lf 127005875298439) (lf 918839888039215168) (lf 1153051258925187122) (lf 127005875298439)) (node (lf 141300197728441) (lf 1008906378532012078) (lf 141300197728441) (lf 141300197728441)) (node (lf 794719) (lf 140752454795278) (lf 794719) (lf 794719)) (node (lf 9445854496202495295672) (lf 1153029265873731592) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 828753601639153702) (lf 9597689991)) (node (lf 925745) (lf 837753097467314200) (lf 925745) (lf 925745)) (node (lf 15772278987) (lf 9298023806540972556346) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 950357389318963242) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023082331226120) (lf 3359067) (lf 1071984265401319528) (lf 1225023082331226120)) (node (lf 100617327796375) (lf 136349643374616) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353743) (lf 113263120072776) (lf 132506252353743) (lf 132506252353743)) (node (lf 131957436268774) (lf 1044951124644003900) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7969822190145161560200) (lf 13087637534) (lf 8707709972986590625834) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 1135030259721961502) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 1004396184519131144) (lf 14564368537) (lf 14564368537)) (node (lf 16712114419) (lf 9002749773083725561864) (lf 16712114419) (lf 16712114419))) (node (node (lf 3825606693) (lf 1080973874818842696) (lf 8707800052675719594040) (lf 3825606693)) (node (lf 1613893) (lf 12885426222) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 122606553661476) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 141304224768189) (lf 846764700405825550) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 110511187370117) (lf 3424567) (lf 140748898172970) (lf 110511187370117)) (node (lf 12550824083) (lf 8855256894083166552088) (lf 12550824083) (lf 12550824083)) (node (lf 14832771277) (lf 112162668904506) (lf 14832771277) (lf 14832771277)) (node (lf 7449960491) (lf 1099000916034355242) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220755) (lf 3178861) (lf 1153012775078117412) (lf 1220755)) (node (lf 4362543129) (lf 138546786975774) (lf 4362543129) (lf 4362543129)) (node (lf 64327672045589) (lf 9298113888429124780108) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312605488510992464) (lf 1098994320709419076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832378005) (lf 1335326) (lf 8781478938181588418608) (lf 14832378005)) (node (lf 35738356244511) (lf 1116992774689718326) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1004417075240370184) (lf 1827037) (lf 1827037)) (node (lf 16712130803) (lf 6936768480020026228744) (lf 16712130803) (lf 16712130803))) (node (node (lf 10994736881380117200906) (lf 1080980471888609364) (lf 8707800054874742849596) (lf 10994736881380117200906)) (node (lf 8412634141899923931268) (lf 1135023662652096558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 116012436684880) (lf 1990891) (lf 1990891)) (node (lf 141303956119745) (lf 9002803819577788989454) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 747685509006147604) (lf 1335431)) (node (lf 8707709976289488486564) (lf 16107724912) (lf 1153051260133146692) (lf 8707709976289488486564)) (node (lf 99135754527527676485861384) (lf 102266795671606) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1004406082002976804) (lf 15638241445) (lf 15638241445))) (node (node (lf 1679499) (lf 3342661) (lf 1044936279357980728) (lf 1679499)) (node (lf 16443187349) (lf 7600959361861928157208) (lf 16443187349) (lf 16443187349)) (node (lf 8781650092566125297806) (lf 9150485886046581620800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358860) (lf 140751649767472) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12282175639) (lf 3375481) (lf 1153049058962374692) (lf 12282175639)) (node (lf 33539064422427) (lf 927847081589604382) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827033) (lf 8855446078252865290324) (lf 1827033) (lf 1827033)) (node (lf 141303419314353) (lf 7674485120582419595272) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 417827) (lf 864793393975787578) (lf 8781695110963702595632) (lf 417827)) (node (lf 1441187619047702584) (lf 14228488276) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 1004406080526581774) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283577) (lf 1153022668803866632) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 828752502127525924) (lf 11074084997)) (node (lf 34637770711055) (lf 1080947480969068568) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 9298113876334496874550) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 1004407181648838694) (lf 16040911047) (lf 16040911047))) (node (node (lf 113259295359110) (lf 3457359) (lf 1098982773421408318) (lf 113259295359110)) (node (lf 105015777091763) (lf 8265096191712208519192) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 950373882933149752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954912905) (lf 107212584501272) (lf 1153025969352065062) (lf 88520954912905)) (node (lf 68723839311931) (lf 13690830878) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385289) (lf 136355548954736) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 1062937482117349384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981061849222) (lf 1008913531800387648) (lf 8707709980683172020280) (lf 1035927981061849222)) (node (lf 141300197695649) (lf 864793387331960878) (lf 141300197695649) (lf 141300197695649)) (node (lf 1827023) (lf 950352989795991572) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 9002947931467330224136) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134610055) (lf 3522857) (lf 1044926383753330726) (lf 10134610055)) (node (lf 16107577516) (lf 954846689523777560) (lf 16107577516) (lf 16107577516)) (node (lf 59928551710789) (lf 7822320309438543102010) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899593) (lf 1004406082405629994) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 3375457) (lf 1099008062188847212) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 113261241024542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132506252353737) (lf 9150593976835685220424) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407344877774) (lf 1098994320172548156) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3959676955) (lf 107214866432030) (lf 7674728333653995716650) (lf 3959676955)) (node (lf 1581245) (lf 16107044894) (lf 1581245) (lf 1581245)) (node (lf 16711885001) (lf 1004400582565707784) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 6936723444023752441864) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7046897701) (lf 13423108168) (lf 1153049060304551992) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 927853678659469358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 116010289201200) (lf 876645) (lf 876645)) (node (lf 9445872513900345000124) (lf 1044923084010487822) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 900803497552822404) (lf 3178813) (lf 855780696961564720) (lf 900803497552822404)) (node (lf 8929061901273685835922) (lf 7084387477402337886232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1695823) (lf 113262180548666) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 950360688256548912) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295441557) (lf 3309933) (lf 7674638258362913259556) (lf 14295441557)) (node (lf 12953526455) (lf 900819985864507422) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 9298167931624653324364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1062977069569114216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1548437) (lf 112163273670732) (lf 8560136023695180660784) (lf 1548437)) (node (lf 34638576148527) (lf 900822191598796858) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 1071979315988381704) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 8707655911099364409352) (lf 16577781943) (lf 16577781943))) (node (node (lf 1053944578930204834) (lf 1135023667417153620) (lf 8781713131959281877052) (lf 1053944578930204834)) (node (lf 5302198343) (lf 1135030259721961518) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 129756533358700) (lf 1990819) (lf 1990819)) (node (lf 1157563659344150720) (lf 1153022669206519822) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1597579) (lf 3457297) (lf 7010555462912068419604) (lf 1597579)) (node (lf 61026184060971) (lf 16644595832) (lf 1153049061915164752) (lf 61026184060971)) (node (lf 128107132035271) (lf 105565330604086) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 1062972118612672548) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729888388) (lf 3424585) (lf 140749837697080) (lf 112161729888388)) (node (lf 1098981675520901284) (lf 9150485864056349065240) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 44535523156041) (lf 8265060184905422045248) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 950362887414054962) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253401) (lf 3473785) (lf 7010555472807673069606) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1135012667535654942) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728711) (lf 9150666041026793046100) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014896) (lf 7674512142180183867400) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1466531) (lf 954870335869190202) (lf 1153052358302613552) (lf 1466531)) (node (lf 106115691421857) (lf 1117024660526923888) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980386013) (lf 1004417075643023374) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185273) (lf 8707709954294892953608) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1613957) (lf 3440927) (lf 1044925284241702948) (lf 1613957)) (node (lf 1450033) (lf 94568200912920) (lf 1450033) (lf 1450033)) (node (lf 8560262138234951729288) (lf 9298167919530025418806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1062965521677123622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113259295359110) (lf 3391829) (lf 1062957274937262148) (lf 113259295359110)) (node (lf 105015777091751) (lf 116558433779736) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223433) (lf 138551351017536) (lf 6510223433) (lf 6510223433)) (node (lf 62129856700463) (lf 1071972722139840568) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119307817394313) (lf 954852741401444376) (lf 7010555475006696325162) (lf 119307817394313)) (node (lf 173731159187514) (lf 13825064990) (lf 173731159187514) (lf 173731159187514)) (node (lf 8120967257) (lf 950340894362599432) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 6125057697579801018376) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2617548809) (lf 1135014321366990912) (lf 1153025970560024632) (lf 2617548809)) (node (lf 9445602264933595545760) (lf 1116994970222805038) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457348696) (lf 950362885400789012) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1135045111048913082) (lf 1153049057083326472) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 140748629737510) (lf 13356032135)) (node (lf 1466419) (lf 10200924184) (lf 1466419) (lf 1466419)) (node (lf 12249052440094493458500) (lf 9298059835337991585850) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080992019110461640) (lf 950373881993625642) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46730922074131) (lf 3490145) (lf 140753864228980) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 100059182383134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670280) (lf 131954818023496) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 1004417078864248894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1532059) (lf 123156241842206) (lf 1153049059365027882) (lf 1532059)) (node (lf 16980123837) (lf 100067101294638) (lf 16980123837) (lf 16980123837)) (node (lf 761931) (lf 1004403881100640264) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 9002758780282980319240) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046832137) (lf 1008918479804039244) (lf 1153055657374416952) (lf 7046832137)) (node (lf 125907840344261) (lf 13690830894) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 116010826072120) (lf 1925349) (lf 1925349)) (node (lf 141304224751857) (lf 140748226936846) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 5033287691) (lf 3350935) (lf 1062946279820984368) (lf 5033287691)) (node (lf 16443187379) (lf 7822257240352062128152) (lf 16443187379) (lf 16443187379)) (node (lf 100949364644900102929432590) (lf 9298113878533520130106) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 950363986791481392) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220741) (lf 3285391) (lf 8560118002699601379364) (lf 1220741)) (node (lf 136902151184567) (lf 1008906378532012062) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003002018649834406036) (lf 9298276018015710412876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 140753059340392) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 1597612) (lf 7674701315354766327856) (lf 10551960982613777399830)) (node (lf 106115691405495) (lf 1116994973712973882) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 950340894765252622) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 7010564463514253410312) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 97318390292645) (lf 1080987068958376032) (lf 1153055657642852412) (lf 97318390292645)) (node (lf 13490512007) (lf 1135043453861691438) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 134154579869812) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 7674701296663068655630) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8781587005880947834894) (lf 77978150488493595035746308)) (node (lf 15906218155) (lf 15033720928) (lf 8781587032269226901566) (lf 15906218155)) (node (lf 44535120437257) (lf 7527109351664846848054) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1004393987374891044) (lf 7315693605) (lf 7315693605))) (node (node (lf 1400971) (lf 3506497) (lf 855781796473192498) (lf 1400971)) (node (lf 16443138213) (lf 7379562404179991855128) (lf 16443138213) (lf 16443138213)) (node (lf 131405666967695) (lf 9150666026733141884986) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792478797) (lf 1004417077924724784) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080579607) (lf 3506545) (lf 1153024869706203172) (lf 2080579607)) (node (lf 136902151184537) (lf 918836583665713182) (lf 136902151184537) (lf 136902151184537)) (node (lf 680007) (lf 116562057658446) (lf 680007) (lf 680007)) (node (lf 141303419347177) (lf 140753462091886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15100813465) (lf 837769597188259894) (lf 7674728336952530599984) (lf 15100813465)) (node (lf 12886466742) (lf 1117002670294368328) (lf 12886466742) (lf 12886466742)) (node (lf 2056347) (lf 1004396184921784334) (lf 2056347) (lf 2056347)) (node (lf 13872496542763149099064) (lf 7010591485112017682440) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 8707709960891962720276) (lf 2483101701)) (node (lf 61027123601455) (lf 837753097467183128) (lf 8781713156148537688168) (lf 61027123601455)) (node (lf 114912455598217) (lf 9298077847537477845046) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1004396186532397094) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239495) (lf 3440973) (lf 1098981673909780540) (lf 3154239495)) (node (lf 1499191) (lf 8855355973274968883224) (lf 1499191) (lf 1499191)) (node (lf 5436465225) (lf 8265069192104676802624) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 1044957721042681906) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573028832560988180) (lf 3375485) (lf 6936804525309719674918) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 1117002666804314142) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826967) (lf 138552693194836) (lf 1826967) (lf 1826967)) (node (lf 1990771) (lf 801728703729385480) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 12483584058) (lf 7674701316454277955634) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 864791188308672558) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980353229) (lf 1098994317085540366) (lf 16980353229) (lf 16980353229)) (node (lf 9445854497302812229816) (lf 1153025967338799112) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 765703206855852070) (lf 1006706695)) (node (lf 7583703087) (lf 1116987275789402136) (lf 7583703087) (lf 7583703087)) (node (lf 7181279307) (lf 7822284280641524072506) (lf 7181279307) (lf 7181279307)) (node (lf 8121032777) (lf 140752454991910) (lf 8121032777) (lf 8121032777))) (node (node (lf 149536802717704) (lf 3424599) (lf 1071971071261786192) (lf 149536802717704)) (node (lf 105015642841255) (lf 9298239960631389061144) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 112163608428616) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 1004407183125233724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969822190145161576596) (lf 10939990040) (lf 7010591503803715354666) (lf 7969822190145161576596)) (node (lf 139101174472891) (lf 14227767326) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272277) (lf 950350789967396872) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101522781798484) (lf 7674584199774221926408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825524745) (lf 918844288233209928) (lf 9002893914660080746552) (lf 3825524745)) (node (lf 1614019) (lf 1008911876090232878) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 1098994317488193556) (lf 141302345441441) (lf 141302345441441)) (node (lf 14020088513050675347548) (lf 765699907113009166) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598025) (lf 3277107) (lf 855777398426681386) (lf 598025)) (node (lf 12550856883) (lf 7600878297068635340824) (lf 12550856883) (lf 12550856883)) (node (lf 14027432139) (lf 8855355991966666555450) (lf 14027432139) (lf 14027432139)) (node (lf 7449976939) (lf 1071972721200316458) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678253408260) (lf 3309923) (lf 7674593222366639472676) (lf 1243039678253408260)) (node (lf 3825655833) (lf 116553870065694) (lf 3825655833) (lf 3825655833)) (node (lf 1990867) (lf 8855365009061525962828) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 140752455188542) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1548443) (lf 138549404860446) (lf 7674674293757002055728) (lf 1548443)) (node (lf 1564735) (lf 837769597792239670) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 936823494854443016) (lf 614427) (lf 614427)) (node (lf 8121147507) (lf 7674611221371986198536) (lf 8121147507) (lf 8121147507))) (node (node (lf 10994520702000933650442) (lf 13825064995) (lf 8707746011679214305340) (lf 10994520702000933650442)) (node (lf 117111747289221) (lf 1008922871206674478) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 116011228725310) (lf 1990887) (lf 1990887)) (node (lf 141304224555201) (lf 7010555459613533536270) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1153051256509267982) (lf 1597573)) (node (lf 15906250925) (lf 1135039060579942512) (lf 1153051259730493502) (lf 15906250925)) (node (lf 99135164195684672269221896) (lf 8855274924974350483510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 1004399484933111844) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3227973) (lf 855785095008075832) (lf 13624270987)) (node (lf 16443220153) (lf 9150449835259330035736) (lf 16443220153) (lf 16443220153)) (node (lf 131405532684431) (lf 136351925076026) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 1062972119417978928) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3691241495) (lf 3277173) (lf 8560226089090658467876) (lf 3691241495)) (node (lf 34638710399019) (lf 1116994970222805022) (lf 34638710399019) (lf 34638710399019)) (node (lf 974871) (lf 9298276019115222040654) (lf 974871) (lf 974871)) (node (lf 141303419347121) (lf 6124958618387998687240) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 303139) (lf 1135014320695902262) (lf 8781587024572645507120) (lf 303139)) (node (lf 35738356260913) (lf 13825835086) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 950360685974847502) (lf 6510321741) (lf 6510321741)) (node (lf 141303956299961) (lf 8707691939896383438856) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 765702107344224292) (lf 4630814725)) (node (lf 34637770743823) (lf 927825091356770328) (lf 1153055660864077932) (lf 34637770743823)) (node (lf 128107668971721) (lf 8265096208204882935862) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 1004403883113906214) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 3359055) (lf 1044939577892864062) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 9150512885654113337368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395977) (lf 9298113881832055013440) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 950362887816708152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520954929289) (lf 3506557) (lf 8707709970787567370278) (lf 88520954929289)) (node (lf 9224227824150619963546) (lf 1080976068271767582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002143725928598) (lf 136354475212896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 882793497022201864) (lf 16443662515) (lf 16443662515))) (node (node (lf 100066766635142) (lf 918841539252813888) (lf 7010609525898806263864) (lf 100066766635142)) (node (lf 141300197728433) (lf 1116992771199516718) (lf 141300197728433) (lf 141300197728433)) (node (lf 778319) (lf 116009215361044) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 8560226073697495678984) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 846768000148668454) (lf 10134560903)) (node (lf 7583834161) (lf 900803493190025240) (lf 7583834161) (lf 7583834161)) (node (lf 13893197963) (lf 105565599039546) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 950360687853895722) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 149538950479880) (lf 3391835) (lf 1099005863165591656) (lf 149538950479880)) (node (lf 135801968418983) (lf 138548666662936) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796814) (lf 1044957721713770556) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269787) (lf 100066497314846) (lf 1153024870108856362) (lf 1269787)) (node (lf 139100906021037) (lf 15033171998) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272265) (lf 950356287525617672) (lf 15101272265) (lf 15101272265)) (node (lf 16980549875) (lf 1153011673687425032) (lf 16980549875) (lf 16980549875))) (node (node (lf 3288637449) (lf 1117002669690388552) (lf 8781587028970692018232) (lf 3288637449)) (node (lf 46734412161093) (lf 1117002666804314158) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 116009618112550) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139105067245805) (lf 855771899660582926) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 83572078723204) (lf 3506487) (lf 801737501433020464) (lf 83572078723204)) (node (lf 16308986035) (lf 9150404799263056248856) (lf 16308986035) (lf 16308986035)) (node (lf 15906513101) (lf 7822347331036307374138) (lf 15906513101) (lf 15906513101)) (node (lf 16040960235) (lf 140751649718314) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 3195245) (lf 6789194542823244169252) (lf 14295408787)) (node (lf 8120705081) (lf 376862) (lf 8120705081) (lf 8120705081)) (node (lf 64327135043605) (lf 116561923440716) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 140751649931332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1548449) (lf 548894) (lf 1153022671488221232) (lf 1548449)) (node (lf 35738356211759) (lf 1135007173199233078) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 1044951121154342920) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 7231916385199915925512) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815948431499) (lf 1117009266760155220) (lf 1153035866433257532) (lf 102815948431499)) (node (lf 8412670170696942895236) (lf 14227767342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 122609506451536) (lf 1925315) (lf 1925315)) (node (lf 141303419248833) (lf 1153018271159943182) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 792721505279934484) (lf 1597575)) (node (lf 26941189349415) (lf 1135043456478969976) (lf 1153055658179723332) (lf 26941189349415)) (node (lf 114912455614661) (lf 7527136373262611120182) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 1004407181514620964) (lf 16443613413) (lf 16443613413))) (node (node (lf 1417349) (lf 3342663) (lf 1062950677867495480) (lf 1417349)) (node (lf 16443220133) (lf 7822320290746845429784) (lf 16443220133) (lf 16443220133)) (node (lf 8781650092566125265038) (lf 9298059838636526469184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 140752455073840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282159251) (lf 3408249) (lf 6494019617145101828134) (lf 12282159251)) (node (lf 67624059232299) (lf 954868679756480542) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777863) (lf 9150593983432754987092) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 8559928836122088685576) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 900827140340645946) (lf 1153049059767681072) (lf 1351843)) (node (lf 1441187619047702576) (lf 1080987067414872160) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 1004407180038225934) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 7231970428395444469768) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 855774099891798052) (lf 13221568645)) (node (lf 61027123585063) (lf 1116976278524903448) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 116560447045686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 950367284655325222) (lf 16040911015) (lf 16040911015))) (node (node (lf 113259295359110) (lf 3490127) (lf 140750240350270) (lf 113259295359110)) (node (lf 101717107957927) (lf 8855392002071987912728) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 123158187999296) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368015970476) (lf 1044951124375568440) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715631349909) (lf 878307490654584856) (lf 8560226090190170095654) (lf 101715631349909)) (node (lf 173727132655674) (lf 1008919572671741982) (lf 173727132655674) (lf 173727132655674)) (node (lf 8120901717) (lf 138554572243056) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 1071944681372106760) (lf 2007157) (lf 2007157))) (node (node (lf 1035927981061849222) (lf 1080969474624847936) (lf 9002857885863061717048) (lf 1035927981061849222)) (node (lf 141300197630113) (lf 927843783054671918) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 950356288330924052) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 1153035862943596552) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 1062940782262845478) (lf 11208351879)) (node (lf 131954281685164) (lf 1008889885857529880) (lf 131954281685164) (lf 131954281685164)) (node (lf 59928820162629) (lf 8265042167208377647162) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 950363986388828202) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013723795) (lf 3408225) (lf 140753327358060) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 131952938975262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229322191048) (lf 9298167929425630068808) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 140751649865788) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 109964249595934) (lf 8560172049193664806954) (lf 3959644171)) (node (lf 16980123837) (lf 1135043453861691422) (lf 16980123837) (lf 16980123837)) (node (lf 14564270233) (lf 828737103797354504) (lf 14564270233) (lf 14564270233)) (node (lf 16980582645) (lf 7674593206973476683784) (lf 16980582645) (lf 16980582645))) (node (node (lf 7046733833) (lf 13423370312) (lf 8781713129760258621496) (lf 7046733833)) (node (lf 97926681115941660810297348) (lf 1008918473160097838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 122607358967856) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 1062937482520002574) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 109961364447366) (lf 3244349) (lf 882802294725836848) (lf 109961364447366)) (node (lf 12685090995) (lf 7379535382582227583000) (lf 12685090995) (lf 12685090995)) (node (lf 61028331806735) (lf 8265096210403906191418) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 1004403883784994864) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 3342701) (lf 8560081973902582349860) (lf 10268876933)) (node (lf 12416639129) (lf 918834384642424862) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 123158993305676) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 1062977070374420584) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282853200020) (lf 123158389948512) (lf 8707709976285125509168) (lf 990895282853200020)) (node (lf 34638576148511) (lf 954865387127341114) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1098994316682887176) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142774) (lf 9002803816279254106120) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1053936882281627786) (lf 14228414548) (lf 9003074060844199149628) (lf 1053936882281627786)) (node (lf 98531217785703672605851654) (lf 15033172014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 129757338665068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563658807279808) (lf 7674692289463813898254) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1597587) (lf 3490065) (lf 7674638249566820237332) (lf 1597587)) (node (lf 34637904994343) (lf 16912769148) (lf 8781713142954398154832) (lf 34637904994343)) (node (lf 114912455614601) (lf 109963377180726) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1071979317867429924) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3457353) (lf 855787294031331388) (lf 1171471)) (node (lf 1098981675520901268) (lf 9298059816646293913624) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53331750412365) (lf 9150503900445091135552) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 1004407182454145074) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301653) (lf 3506553) (lf 7674638259462424887334) (lf 31337759301653)) (node (lf 105015911276715) (lf 12885426206) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 9298239993616737894484) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 738678308946083848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 1116994970222805027) (lf 1153055656837546032) (lf 1351717)) (node (lf 106115691389105) (lf 16107536496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 1044951121556996110) (lf 1843421) (lf 1843421)) (node (lf 141303956054201) (lf 1153024867827154952) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 1062939682751217700) (lf 11074183301)) (node (lf 4362477615) (lf 819749700382408728) (lf 4362477615) (lf 4362477615)) (node (lf 8560262142083443769480) (lf 123157516910646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1071979318001647654) (lf 1908841) (lf 1908841))) (node (node (lf 3288457225) (lf 3473749) (lf 1098986071956291652) (lf 3288457225)) (node (lf 105015777091735) (lf 8855446045267516456984) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965257) (lf 7600977402648716738632) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 1071979319209607224) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 119309428072601) (lf 954870333587488792) (lf 7674638261661448142890) (lf 119309428072601)) (node (lf 173731159212093) (lf 1008922871206674462) (lf 173731159212093) (lf 173731159212093)) (node (lf 6510288921) (lf 116009215262728) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867093) (lf 6272631650169745866760) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7046750245) (lf 12885426211) (lf 7674728341350577111096) (lf 7046750245)) (node (lf 9445602264933595480224) (lf 1135009369000722478) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457348688) (lf 1004407180440879124) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2072701) (lf 1153051256106614792) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 792727003643379754) (lf 7305658333200028598407)) (node (lf 11289668611578869858322) (lf 6863008534118911098904) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12249124497688531386436) (lf 109963645616186) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117020816129425608) (lf 1044951123436044330) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46730922074117) (lf 3514795) (lf 6494001601647080685604) (lf 46730922074117)) (node (lf 1515577) (lf 102258474074142) (lf 1515577) (lf 1515577)) (node (lf 1080987069898653896) (lf 9298276015816687157320) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 1044957721847988286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627475) (lf 123158389325854) (lf 7010564485504485965872) (lf 12550627475)) (node (lf 1548461) (lf 102266124582958) (lf 1548461) (lf 1548461)) (node (lf 761883) (lf 950362884595482632) (lf 761883) (lf 761883)) (node (lf 16980549845) (lf 1153012773199069192) (lf 16980549845) (lf 16980549845))) (node (node (lf 7046897673) (lf 1117004870861127756) (lf 7674701321951836094524) (lf 7046897673)) (node (lf 112713432342661) (lf 1008919572671741998) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 122607895838776) (lf 1990885) (lf 1990885)) (node (lf 141304224751841) (lf 6494001589552452780046) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2885902347) (lf 3375425) (lf 1071953479075741744) (lf 2885902347)) (node (lf 12685041829) (lf 8264979098121896673304) (lf 12685041829) (lf 12685041829)) (node (lf 131405666967755) (lf 116560715481146) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 1004407182319927344) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3342703) (lf 9002839860469435924516) (lf 14295408773)) (node (lf 136901614297241) (lf 1116992771199516702) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002017000365523092) (lf 136353133035596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 140753059438696) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 105564055535662) (lf 8560145030894435418160) (lf 10551960982613777399822)) (node (lf 105565935583414) (lf 12483657786) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056403) (lf 122606285078542) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 7231925392399170682888) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879686315) (lf 1117015865977405536) (lf 7674728344649111994430) (lf 11879686315)) (node (lf 15503843527) (lf 16643981358) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 17181179987) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1153025967741452302) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1106053) (lf 3293443) (lf 9002947934765865107470) (lf 1106053)) (node (lf 11879686309) (lf 15033172035) (lf 1153035866567475262) (lf 11879686309)) (node (lf 57729259970569) (lf 7600896327959819272246) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 950352990869733412) (lf 7852564549) (lf 7852564549))) (node (node (lf 1663115) (lf 3522881) (lf 1044932980823097394) (lf 1663115)) (node (lf 16443138197) (lf 7527136356769936703512) (lf 16443138197) (lf 16443138197)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722662989) (lf 1044951123838697520) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3691192343) (lf 3539313) (lf 8560145024297365651492) (lf 3691192343)) (node (lf 1116998273120780440) (lf 954865381221548062) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 679959) (lf 9298167932724164952142) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 140753864745076) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15101075617) (lf 918841538581725238) (lf 1153029268558086192) (lf 15101075617)) (node (lf 12819316918) (lf 13423181896) (lf 12819316918) (lf 12819316918)) (node (lf 9224371956932425629850) (lf 950356287928270862) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 7231952413996934955016) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630585349) (lf 3293461) (lf 1153024868632461332) (lf 4630585349)) (node (lf 61026184060943) (lf 864774695634059288) (lf 1153051262549065832) (lf 61026184060943)) (node (lf 128107668906181) (lf 112162400469046) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1004399485067329574) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 3457357) (lf 140750106132540) (lf 3154370575)) (node (lf 34638441930803) (lf 9298077831044803428376) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192783) (lf 113262583201856) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 1062965522482430002) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84628054252196339615170568) (lf 3391869) (lf 8560118003799113007142) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 1135017065582231582) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023623) (lf 9150666047623862812768) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 828750301493657608) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691372583) (lf 13087752250) (lf 1153025970157371442) (lf 3691372583)) (node (lf 141300197744801) (lf 918834384642424878) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810637) (lf 1099000914155307022) (lf 1810637) (lf 1810637)) (node (lf 9187586568371679461560) (lf 7674728314962298044424) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 792724804620124198) (lf 2617368583)) (node (lf 532529) (lf 1135001674298916888) (lf 532529) (lf 532529)) (node (lf 99740291179273090748661770) (lf 8265006138411358617658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820872) (lf 950356289807319082) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 149538950201352) (lf 3490135) (lf 140751448309840) (lf 149538950201352)) (node (lf 105015642841239) (lf 131951596797976) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085573321) (lf 8855365006862502707272) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 950367286131720252) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822186296669536392) (lf 10201096216) (lf 8707691958588081111082) (lf 7969822186296669536392)) (node (lf 1548475) (lf 1080987063388209182) (lf 1548475) (lf 1548475)) (node (lf 14564368585) (lf 1004393985495842824) (lf 14564368585) (lf 14564368585)) (node (lf 13724936103172250566740) (lf 8560027915313891016712) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 7046897703) (lf 954873085252239432) (lf 1153029269094957112) (lf 7046897703)) (node (lf 1630403) (lf 1080969471201902638) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 140752454844436) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050675216444) (lf 792721504877281294) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4899151881) (lf 3309875) (lf 1044928582776586282) (lf 4899151881)) (node (lf 12282388627) (lf 7822239225953552613400) (lf 12282388627) (lf 12282388627)) (node (lf 13758980293) (lf 9150503897146556252218) (lf 13758980293) (lf 13758980293)) (node (lf 7315742795) (lf 1071979318270083114) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268876947) (lf 3342691) (lf 8560036937906308562980) (lf 10268876947)) (node (lf 8120639543) (lf 123151745138718) (lf 8120639543) (lf 8120639543)) (node (lf 1728659) (lf 113263388508236) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1004417079266902084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1319061) (lf 138551552344094) (lf 8560118009296671146032) (lf 1319061)) (node (lf 35738356244535) (lf 918834391085056054) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 950373879711924232) (lf 1007643) (lf 1007643)) (node (lf 8121147495) (lf 8560054936911655288840) (lf 8121147495) (lf 8121147495))) (node (node (lf 10994736881380318601250) (lf 13826023502) (lf 1153029269363392572) (lf 10994736881380318601250)) (node (lf 8412670172896167502018) (lf 1080980466318344238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 122608298491966) (lf 1892547) (lf 1892547)) (node (lf 141303956250849) (lf 7231916388498450808846) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1153052356020912142) (lf 1138823)) (node (lf 12684992677) (lf 16107044899) (lf 8707800059272789360708) (lf 12684992677)) (node (lf 99135754491495030974873608) (lf 9150422830154240180278) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443580645) (lf 1004400584444756004) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3260741) (lf 882806692772347960) (lf 13624500363)) (node (lf 12416491669) (lf 9298023787849274884120) (lf 12416491669) (lf 12416491669)) (node (lf 8781650092566125297862) (lf 138550948364346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 1071979318672736304) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268893331) (lf 3309941) (lf 1153035864822644772) (lf 10268893331)) (node (lf 67624193466427) (lf 1135009369000722462) (lf 67624193466427) (lf 67624193466427)) (node (lf 103367511432038938879508502) (lf 136353267253326) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 6789041405042750504968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 12215148598) (lf 1153035865627951152) (lf 319523)) (node (lf 35738356228145) (lf 1008922876307046484) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 1004403881503293454) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 8781478916191355863048) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1122437) (lf 3424537) (lf 792723705108496420) (lf 1122437)) (node (lf 61027123585067) (lf 954846689523646488) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 8855392018564662329398) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 950362886608748582) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3408207) (lf 1062953976402378814) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 9298086838244058185752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843418185) (lf 116561118134336) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 1004406083345154104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349911) (lf 3539325) (lf 1153024869840420902) (lf 101715631349911)) (node (lf 9224218816401005428890) (lf 1117004865827602462) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 138553498501216) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 936836692550746120) (lf 16577880243) (lf 16577880243))) (node (node (lf 126456052375714) (lf 954870336271843392) (lf 7674692312553558081592) (lf 126456052375714)) (node (lf 106115288670369) (lf 1135007169977434158) (lf 106115288670369) (lf 106115288670369)) (node (lf 778271) (lf 950350790772703252) (lf 778271) (lf 778271)) (node (lf 8389615675) (lf 8707800026287440527368) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 882796797167697958) (lf 11208302727)) (node (lf 132504104607917) (lf 918817891967942680) (lf 132504104607917) (lf 132504104607917)) (node (lf 8634004080183119200394) (lf 7527172404258653405242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 1004403883382341674) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3473755) (lf 140753058922600) (lf 1204243)) (node (lf 135802505322663) (lf 100067101294622) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178579145) (lf 116561655005256) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436268750) (lf 1062965523153518652) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 2080595987) (lf 107214597963806) (lf 7674701312056231444522) (lf 2080595987)) (node (lf 16980091067) (lf 1117024657037197342) (lf 16980091067) (lf 16980091067)) (node (lf 16711950553) (lf 1004399483054063624) (lf 16711950553) (lf 16711950553)) (node (lf 16443662549) (lf 6494001586253917896712) (lf 16443662549) (lf 16443662549))) (node (node (lf 7046832165) (lf 1117002671837872200) (lf 1153035866164822072) (lf 7046832165)) (node (lf 46734143692805) (lf 1135017065582231598) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005126304) (lf 122606687879206) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224719085) (lf 882793497424855054) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 900803497552822404) (lf 3359035) (lf 828759099197292592) (lf 900803497552822404)) (node (lf 16308920467) (lf 9297978751853001097240) (lf 16308920467) (lf 16308920467)) (node (lf 15906480325) (lf 8855364999165921312826) (lf 15906480325) (lf 15906480325)) (node (lf 16846266603) (lf 950357389721616432) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 3244397) (lf 6936768495413189017636) (lf 10268876933)) (node (lf 66524816023577) (lf 837769590141796382) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974726248130400632900) (lf 8855446073854818779212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 1098994321514725456) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1810593) (lf 1597470) (lf 7010609521500759752752) (lf 1810593)) (node (lf 35738356211743) (lf 12215222326) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 1044957718224109576) (lf 1810635) (lf 1810635)) (node (lf 16712130743) (lf 7674638242969750470664) (lf 16712130743) (lf 16712130743))) (node (node (lf 129205167038635) (lf 1117009268907638868) (lf 8707908141265799938108) (lf 129205167038635)) (node (lf 8412670172895966150788) (lf 1080987063388209198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 127557510103144) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281824) (lf 7674674275065304383502) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 1044923084413141012) (lf 1204363)) (node (lf 34637904994347) (lf 1135043458626453624) (lf 8707908152260916215888) (lf 34637904994347)) (node (lf 128106595147973) (lf 7822284278442500816950) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 1044951123033391140) (lf 15906676933) (lf 15906676933))) (node (node (lf 1679493) (lf 3375433) (lf 1071957877122252856) (lf 1679493)) (node (lf 16443023509) (lf 8265042148516679974936) (lf 16443023509) (lf 16443023509)) (node (lf 8781650092016033906830) (lf 109964048269376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 950360688390766642) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159239) (lf 3424633) (lf 6789194543922755797030) (lf 12282159239)) (node (lf 34638576115755) (lf 1008911876090232862) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 9298167936022699835476) (lf 2023641) (lf 2023641)) (node (lf 141303419117745) (lf 1152999579059339272) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368227) (lf 918836589504331834) (lf 8781713125362212110384) (lf 1368227)) (node (lf 1441187619047669808) (lf 1135030262943416416) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 950367283044712462) (lf 15101305045) (lf 15101305045)) (node (lf 136905641107641) (lf 7674692286165279014920) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3359007) (lf 882795697656070180) (lf 1220741)) (node (lf 61026049777679) (lf 1134990677302820888) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 8855446061760190873654) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 1044951123167608870) (lf 16577781927) (lf 16577781927))) (node (node (lf 13825597578) (lf 3539279) (lf 936856485370658884) (lf 13825597578)) (node (lf 101717107957911) (lf 9150539907251877609496) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965261) (lf 131954281152576) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 1044957721445335096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101715094446217) (lf 900827138058944536) (lf 1153035864956862502) (lf 101715094446217)) (node (lf 1423205656265465914) (lf 1117005965339246622) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 5973385241) (lf 138555109113976) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 1098966279136378888) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3288653861) (lf 1080971125838446656) (lf 1153024871048380472) (lf 3288653861)) (node (lf 7121298999747529801888) (lf 1008908577555300398) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600517712) (lf 1004399483859370004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846315707) (lf 8707908112678497615880) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 1071947981517602854) (lf 13355835527)) (node (lf 16107700401) (lf 1116976278525034520) (lf 16107700401) (lf 16107700401)) (node (lf 59929625468997) (lf 8855337977568157040698) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052579048063176) (lf 1004407181917274154) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 1099009161700474990) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 136350985551902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080978823360118984) (lf 123158724870216) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 140752455172156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 112163272884254) (lf 8560226092389193351210) (lf 1269907)) (node (lf 12953559213) (lf 16643981342) (lf 12953559213) (lf 12953559213)) (node (lf 16711884953) (lf 950360685572194312) (lf 16711884953) (lf 16711884953)) (node (lf 16712114405) (lf 8560036922513145774088) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825606665) (lf 954875284275494988) (lf 1153051259327840312) (lf 3825606665)) (node (lf 97926681115943859833552900) (lf 1117004865827602478) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 122607493185586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 1071944681774759950) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 109961364447364) (lf 3277117) (lf 936845490254381104) (lf 109961364447364)) (node (lf 12416606373) (lf 7527109335172172431384) (lf 12416606373) (lf 12416606373)) (node (lf 100948774286038799349235726) (lf 8855392020763685584954) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 950362887279837232) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 3162479) (lf 1153018272636338212) (lf 117108257235077)) (node (lf 16711622839) (lf 927841584031383582) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 9298239989218691383372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 1071984269629177960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636696870935) (lf 136352529481848) (lf 1153024870511509552) (lf 34636696870935)) (node (lf 34638576082975) (lf 1008908582655885370) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056415) (lf 140751649439752) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 1153018270757289992) (lf 2039929) (lf 2039929))) (node (node (lf 8633913990596238000266) (lf 14228676692) (lf 1153051259596275772) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 1135039055815114798) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 130856044986478) (lf 1876069) (lf 1876069)) (node (lf 1157561459784024256) (lf 8707709957593427836942) (lf 1157561459784024256) (lf 1157561459784024256))))) (node (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 1153018271562596372) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 16913031292) (lf 1153051260938453072) (lf 26941189316623)) (node (lf 128106595147913) (lf 7600977392753112088630) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 140751649669156) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080497675) (lf 3342667) (lf 936852087324147772) (lf 2080497675)) (node (lf 1098979476094877844) (lf 109961363914776) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 62127843434573) (lf 9298077853035035983936) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 950367285460631602) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31337759285257) (lf 3539321) (lf 8560081975002093977638) (lf 31337759285257)) (node (lf 138001528610995) (lf 918844280247222302) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728663) (lf 131955623329876) (lf 1728663) (lf 1728663)) (node (lf 9445818464107209818288) (lf 747685508200841224) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1315106069256880132) (lf 1116994973108994106) (lf 7010591508201761865778) (lf 1315106069256880132)) (node (lf 106115691389089) (lf 16644407416) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 1044957718626762766) (lf 14832804045) (lf 14832804045)) (node (lf 136904835801273) (lf 7231979435594699227144) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 1071946882005975076) (lf 13221666949)) (node (lf 401455) (lf 900814493675225112) (lf 401455) (lf 401455)) (node (lf 8560262142083443753096) (lf 131953610063926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1098994318696153126) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435940873) (lf 3490133) (lf 140750643003460) (lf 5435940873)) (node (lf 135802505339063) (lf 9150593950447406153752) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096337) (lf 8265060189303468556360) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995246) (lf 1098994319904112696) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119309428007049) (lf 1080971123154092056) (lf 1153018273038991402) (lf 119309428007049)) (node (lf 12953559227) (lf 1080980466318344222) (lf 12953559227) (lf 12953559227)) (node (lf 8120901705) (lf 122606285029384) (lf 8120901705) (lf 8120901705)) (node (lf 66528306045013) (lf 6493992579054663139336) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3825606695) (lf 12886237248) (lf 8560172056890246201400) (lf 3825606695)) (node (lf 9445602263833815416992) (lf 12482723886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457315920) (lf 950373880517230612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727732019261) (lf 1153055654153191432) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1122313) (lf 3326251) (lf 801734202898137130) (lf 1122313)) (node (lf 11289920815357227327522) (lf 7084369463003828371480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12249124504285802504266) (lf 7600977394952135344186) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1117024664621465800) (lf 1044957720505810986) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1243006692703223812) (lf 3539297) (lf 6789149506826970382372) (lf 1243006692703223812)) (node (lf 4362543159) (lf 105557411610654) (lf 4362543159) (lf 4362543159)) (node (lf 696403) (lf 136352864600136) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1062972120357503038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12550627467) (lf 131952334995486) (lf 7674647272159237783600) (lf 12550627467)) (node (lf 16980091053) (lf 123156845821998) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 1004406080123928584) (lf 680011) (lf 680011)) (node (lf 16443547861) (lf 6789167505832317108232) (lf 16443547861) (lf 16443547861))) (node (node (lf 10920940896786848202760) (lf 1135019269370642508) (lf 1153025970828460092) (lf 10920940896786848202760)) (node (lf 125908377215173) (lf 1117005965339246638) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 116011094507580) (lf 1876163) (lf 1876163)) (node (lf 141304224751809) (lf 7010510423617259749390) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 5033517067) (lf 3408193) (lf 1098975076840013872) (lf 5033517067)) (node (lf 12685041813) (lf 9150422813661565763608) (lf 12685041813) (lf 12685041813)) (node (lf 114912858300559) (lf 8855446063959214129210) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 950367285326413872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1745045) (lf 3441009) (lf 1153022670682914852) (lf 1745045)) (node (lf 12953526425) (lf 1135007169977434142) (lf 12953526425) (lf 12953526425)) (node (lf 729159) (lf 138552156323916) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 1099008065611399276) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777367054) (lf 107215269134382) (lf 8707718983484380266544) (lf 10551960982613777367054)) (node (lf 105565935583414) (lf 12886310976) (lf 105565935583414) (lf 105565935583414)) (node (lf 1728667) (lf 1004392886386851854) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 7674647250169005228040) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 130304007577771) (lf 1135030262339436640) (lf 8560172060188781084734) (lf 130304007577771)) (node (lf 13893165191) (lf 16912449582) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 17181597856) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 7674728318260832927758) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p39244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e240c980d104fa1ff4430826304c20c2418582a51f420e841bf48578e8a038c404890e84fb0a547d992bf1f2e215c7d787c10c02204c78d88eb12121d1427484ed1f4e0f1430f83ef08a209f242bc8131e3603847c492bf1f2e0a547d981950c32069410182771eca23d47bf819106221c9c068826310ae3596431891110b1243633286210d1a175c475892111c1204e070828f1f111f463e885710fb120161e283ee8d2723c44028877067909f614a8fb3257e3e5c7d787c10c0209f47b786910d26198c36a86e5246a3eb431486ca900318a432c44eb911e23ec48640e184fa3dbc95f8f9707220a547d98039256a08041088f6511ea3ebc0c887c101c23c6c1418f7f0622215c962833681c34afc7cb8039256a084414a8fb31f5e1f040d1860104023d94334819111ea35a46b280e109d213b42758fa7078a0fbc228869111d61ff442a885703d20c4c18a807f00f215a44658813102a031a070c27d1ede4afc7cb8039256a084414a8fb31f5e1f040d1860104023d94334819111ea07640df8fad1eaa4b7c34688eb11de1ff440088551046242c0f487470002000c17880e0a5bf18bc14a8fb3257e3e5c7d787c10c0219a40c881950daa19643bb874712121ff442a81e925bb01e496d8f12a56b09f47b7819525694afe13e8f6f032a0a247c48039041e4ad60d2861303b23eb214ad2bf052a080495a52db80aa06c296bc1ad035e003c2f181f8a5ab06bc95ec62f1f594ad614a861d04fa3dbc0ca81a5052e0a4414280091e363e247bf839103264a1419a88730ffa4ad44308f5505524b22942c195061207c214ac61d032a4abc47a8f65032209f47b782951f2e4a1442b885505221ff47c4887307220cd2942cf6506224af247acf6504fa3dbc942821911ea015478948f59eca09f47b78195250a086c0d886351f61203640688f4909b200442648e78bae203447352d38cd2079a95cc6d50d954aae35792a98cde19c42c3529f8bea007c0d585f5003e1dcc08b82d890af079c33482111f5d209e491885684fb081c0ca92af25523c6c30e8fb3040e209c94e861308724ae494f8f891f5a1de42fb85d9254e3d949698fa700560f040ca81af0362010c02a8f1300f209f49558fa1058a3dfc0688727000a1d0c96b87fa84fb0a949548f1b0c3a3ecc1038827253a184c21c92b9253e3e247d687790bee4b4c13e8fa1058a4b6a953c195256a06942ec85db254d4b4e10381950322064c7b28f7f256a06942ec85db035e09940f952b5800e00240d885e303e94aae1868317256a3dfa13ed2a91e36081c94e8fa725a63ecc2768607253e3e240ca8039034a184c30c8fad1f5e1de495592d51f2e09f496dcf7f0e4e4b243a192d990c24b5e4908908a5ab3c6c27686071f120e2c3e087471216200443a8338a5571764413819525554b4e9548f1b040e4a7c7c48285052a3dfc7cb80d106160a9c1c5825d25a32184967c7fd259b21cc19a52cb8ce607d2964c0d104b921964028864a58f056c19552c5a55a21ca961c19503494b0630e8207032a4aba95fc2951f2d4af61428f7ea5770f14020861f07d54ae627484ed1f4e4ade1e280410c3e0fb2413c8271ea94ad613e8f96904f081c94f92b31f5a071c7c448099012209a959c2072563065430992af80720692956c92110a94aae15281aea553059c79752a78362003c0fa52a58a8e4a8e2d184faa5432444446529f832a4a747d3929f0012008401e8f1b04ee0a441448f7f1f663e5c0c980d10e4e13b407188210ffa21841318309062207c47b2529fa53a3e9c0ca81a5051e09dc14882890bb617dc30c8f1b1efe3ecc7cb8faf01a213b40c987270f821d1448487fd10c2098c184831103e63d9294ec1950082187c0d2529b91de4a664888844a52f1814014819ea52b19e40fa4ce590aa248447546b78b2e15142e546b58d6a176c35b4cc7902a02e64988836816f02dc00780b8997b339465e8cc10942331a65ec4b7095632f252fc2e705e2297a672c4bd096212946725293a4521de48ec529186ba068407d82a2a51f023c2c3528d8e5a183c3b0528b8c6a19b43695289872e4a1e48b891911014a0e9418b250c822c8a44ec90311394a167aa8f6f042a3d92941c6430c8a2d3a330c7110cbf19842ec865ea5031c5c12b527f8b6213842a2852ca4fb070c0db8f46a4f716c42618449092149662d99258a4f3109c20b852ca4ef19ec0fa5275870a3852939d26d0d9149c6197843f8f721edc2fa4439887e145421c526f878a13d430d83eea4db19dc33a8586a4d7112c2c38675092d49a62aa8146a4cf055c0ac801ea4cb15540a4526391aa498649488baa4bf110c22d48b5889a125a407c80f116949762d983f708921304248525b8b62131c92cc3f70929495e2d884cd0b32172292ac7b50fad494e2248470a4a33d3c7b481c71ee11b4633c81f88d9f1b442f186cea49f16bc2a1810505de05fc926c129249720dc498882aa4930bf42ab814886531dcc2fa414b83e207d40ad867b0cfa161a0a0c14b0a320502193c3290b0a0c9a923c6690d194916310866b0d81490e34d86ab0be949062a182e90efd48fe1b79238a47b16ac298858b0b7548ee2c684b50b7948e6086817aa46f163425a845aa46b3ec47d786db1edd48ce2d584bf0a7a16fa918c58d0b5612d4917c53d0b6d020e04180870b0d) (ReplayFast.packedGroup 6 0x4e1e2848410834b03ec0d2538581e205129c1c76f0f494e062cc84d10b914d961a29364a6ff142c091537d80c6048a9bdc3cd216d4de629c84bb0b714dde2d084faa68321f4442893111ba20dc46d934102f54dd6984810511be05ec420c889108121ae48c886aa6e704949b8c8d726df2464417536d8d1248b29b5c76d0ed617d29b4c59d26bd03b6076801ea6cf16a43da834f0fa53ebe7d7817aa6434c841c953658f6a1f4a9b1c87d110a24c446e883711b605ec2ae85ba8e831d0443a890b9222242a9b0c10706ea4d82996c5ab02a616e44698931020a0ddc996532fa65e20da9b0c53d0b56054c9a4817a907f20fc9908394a6bf138427d44f787b213da9aec10d25f94d6e2c785ab10fa234c49283950b7a1b9c3e45359910a4af40be5357a11a0e44839535581b204929a9c4e109ed4d4646e88daa69f03cc27d534d85ee1e929a5c3610fa54d269258124a68f041497e407787f614b203ac075000e01da9a2c2e1072d4d0e35c86eea683140c2dd533f8c7a0b743d4533d80c6103299dc74b0eae17d299cc243072d4cde1328326a66b1ebc19987c6a667099419553318aae0512997c93111a54cb641b817aa657155c97a5329830a16740ba52f78a6e137c97b52afa55e0a62993d23d264b0e4c991c8db2643237444252958b62061494a531f8aa619543d4531d821e4c6e088801e8fd716c42a787eaa633195439153178b4a1a8c3ea531584ca0bdc16a531381b205d2988c8d324794c3e0788174a61b0ef43c983b6a61703cc0ba47eb830e1faa984c53d0b754c1e498887d072503be126907281cf03bc073801ea60b16c494a53038b6216742e6530187ee10f297fc929124d4bf62d7836b02a605ea3f5c59d0fd6173297dc413117722ec4948898a5f3498c91e52f789e6049445d892910594a562a79294a5eb044c0a252f384ca0b5296ac7490ea217d295ec8dd107d4a562cd87dd0b9949e646d88dd12393ebe1c98f55906e24c443e46b78b621ada78dc5470b4613e2789c59f07b213e26b5c2ef0a8604a25b8c085252918de31c86370a591eae0cb86390f55243e2f785e3009e06c2430c91d10672374419485591ea210a422c60d0cb10eb63078658852b183435941739e363e240108f4502e6072c7b74281852a3e5a0b9c1731e363e240108f450372074c7aa88551f5907ce4308844833f154c296417382e63c6c7c4819b00423d140dc81d325aa3d520b9c2651f4205cc7cb890f03e505ce78d8f8900423d140dc8f5503a63eb43178b71033e05cc7d78f130e12183432d855305021e941d6825896e3066c39782cd1ad5243e79783b51f6907ce78d8f890716067c0cd8b71061a3d940108f45037207cc7aa85e3121d3ec629581469e271c24306862f0cb105ce0108f45033e3c6c7c4819b031a06e47aa862f04163c4c4878f650cd201e411681e910b22444422929702e5243e0f8800f036121560cd82c50c5e06ba0d9c66b046201e40f4419fa5e63d540cf80550365082e31792da83673c6c7c4819b00423d140e992bd0361067e9798f5503fa3d94789819f045a08c40d98fa0833f07f47b28079033d06ce7d8863524f1067e78d8f8900423d141058f9725e63d540cf81fd1eca066c0c681d31f5a18bc93c8fa107160c340f2885910aa2444490884510e606cc19b802d041a3e9c7d783c50c221f0448785f4a5e73c6c7c4802103723d12978c0b125bb014c296487791f621da0cfcf1b1f1200847a2819f03723d52331c079045207a22ffc701074a095a0cfcf1b1f1200847a2820b1f2e08347d786050cc6178c0fe8f65031a17fc0cf800124f23e841c5830d256a07aa93cc19b058a06ba2ffc20b1f2e198c0108f45031a210c490885524f207ac18485fea4f3178c0cd92dc8bff198c0108f45031a07ac1868fa1058a49e20d9cf1b1f1200847a2818d033e17fc0dc8fad03663d52977d2ad108522464688890a5db06340cf52eb908a244443a833aa5d306f47aa446788ce161a973c6690d214b8e31585f4a5bf0e7412b4fb383fa07da6b3c6d71acd3c6e96f82791e3609d47cb827b1f6600847a2818d0c1200a40cf8845122223bc7da92e70daa1c0438692e2a5cf4b7c7da83b104ad243636b890ca5cb0fec00f52e39f623ebc3e08d66a5c30f0427683d4a5bf3dbc0108f45036e3d5415a819b039e4b5293cc19b0bc617ac6b5c1b5002209ca0b9c1731e35359e332868c8bef1b5435742cb8a8e14b20d9c62f032e00847a2818d1ace35ac0cf85f70c0a18243058faf1f663e9c39683c50bea1a6432c865b0f0e49e4165805903654b3e302868ca4df06342ff819e8f57016c0d9403f807e49ba3d1c7a30a2e1eaa0afc15f02ba007a95fc6290cda1bcc36547fd90aa1ff4439833ca56b4b3c42a52858bd61b2a3fdc7fb000948d631486f90d9535a60c782a904bd243e3968fb290c3244443a43ef8cf6161a1ebc90b06ff2444477429582da3cba13ec3c508de0fba070c3c10c0e13b41eb4021852a3ecc0708f8906fe09f401e8f1b052a3ecc0208fa709da4afc7cb8021001203847c481a104ee3dfc0c980d101c620843fe886104c60c449428f649213208447ac92110c120d61c6830d0669204e0948811902220d213ecfb5052a3ecc0708f8904fa0dfe393837e84fb03847c4827d06ff09dc7bf427da57e3e5c4098f1b01c2)) (q (ReplayFast.packedGroup 6 0x23b60cc8fb28cc7063c33148e585da297a471c1c124f923860c992c891bb06449694889831a4a5a0bec5af02f916fe2d585be84c3064c130425f8326097a131c19304c509760c9825c8353063c0d441e9832207a20f2c19103c907ae0c881ea83cf06440f343d387820f4a1eac3c107a911de2d6847689e7137c27944ef89be13ba2dec5ab0b7906062d7818082f316bc0bc417f8b5e05fa23dc5ad08f511e62d6847890a72224429480b91ba202a40ec8dd10391ffe48887fe9047244441148c79246231a467c92311d9229e48188a69037240c40d48519206214244ac9191129213e48c884e918b246448b489f9252227a451c929114521ee49888c490df24c4437444790f6111a1fac87b07e9233643d88fc912721ec449482591f620922ebc9210bad1fee49087fa9197248447b45d791c2175a464c8e50bad231e47185d68ad3233c2b448c5919615a244fc8cd0ad1143e464850e912b2314287480b918e143a223c89f088d0fd644a83f4800b202c0024803900600123ffc7ff000916de2d585b6a8af04340bdc5af02f516e62d585b889ef151c2cf84f6a4831da4920523f8b5e48faa0ac55728294f0e0c293c2a6570bf49954f1b89c23c6a9cbc5b1272d038601580e0836706440d952db832e4b6a5b8c19916e149de0cc9276916b16cc45a46d183321b421f3c3c507cd0fb61e283ec8e67139439940d789ce035a0dac197036907c60cc81f08b9f16c42e745cd8b6217322e5c5b10b9517262d885c88363065c0d841af832e06ba0d6c197035913f627084fc89f3138427c444f8792113a1f4c3c507d10fae1e283ea892316cc24845d18b6217420fcc19903f107de0cc81f683eb06640fa44938b66124a247c5b3091d12562d98494892f16cc24b4f4580423d127bfc1731efd09ce0cd8272a493044c924543d8a9a50f2105c19704154a9e0fd92a6a4af153492b5455803e039c0878142a81b12c4a0644fb8a92168c27080ff09f5514e1fc852ca8a30f34206544f89661a2490f544d82f2159423b44fb8eb213eaa25c107245f14f42d5812926e248baa24c53d247a204e40988dea22b1f6c2d4875506c244543e987d92841511e017806ca88b183c3b085e50cb14f1e2d184e101fe4f1a3ecc69d0eb61f62a21c5b307ee14b2a20c41f0a5950fe2768e90a87b16c42cc84cd0b9550ee12586ee911b1a3c1bfc37f111922a649688dd115150e645f892ca70316c49c054378c26196aa1ac24b01994c26089814691b7069c897482f8b564c2446d88d711ba246448e882f28151e069db8780a817150c17880670c8a502a2ddc5ab0b7550ce17387690efd50c62a182f100ce1914a17c12910c21e0aa16c2f5279950ae2d7810502f550a63aa87a4a84f03649af542581b20512a11c503106d50863d987b10be9507e2b9941d8b0a1f5a44dc9191135506e9b88120a7db166c9f6540ba81604a2a0cc5b10b361f842e648639222218aa0bd2790f054d363b78755269950563b782fd0f51504e3aa83030f454f9603293e4a8230b9ca07c7690f0550363228065079a104a9a7c54b269d225e456889689e3137c27853bf8b5e4efa41bc5af072e21f44408931123220dc48b817b281714343c153e5a7ca032c44d8919103150263788917123223fa9bbc54926ed501e0ca829a834b0a6c0d2829c91a320ec43582b0900f00144688806a6eb16bc9ba534f8eba4d3aa02c1050249500e0db906ea8030dc45b153ff80c204a29fec1dd1e994fee26f80d909e548e62d7837924714fe62948142a7ef227441848bf91ba22fa9fac0cd103f222440f53f3a6de2062456c93111594fc63da83490eaa1f4a9f7c7b506924cca965c06100ca28fa095c19925950486095850302414fb63f093a6a7d721a443e53e9a6de22029bbc4e126ed4f9e2818501056113de27084f69e27138478953e58c8a14fc03283f3094a10429f1c887073124064818900a243146429587a4a22b1db432487a09fbb44547ee823122414f863208782a6ef1d4c9bb534f89c216849a75251a23e077492853df8fb64c5a92cc1a705613ebe2649258924f16bc7d742d385a6249a9eec36b020a0e4c7aa92fca6b316bc12080a726b20e529edd2ff10fd4f3e2a193ce82034edc3bf40ed820203b29ecc5290a4e0b529ebc4490b0d4f5615182b505414f4e3da9332a75313842d193a8a7a302dc6c452afa55e0a7430e8298a79f0494430877e85a724a448a42d185a214ac1695387a70e1dea9e6c0f30226152c0a253cb8ae215cc19553c989be1cf427953c78eba13ea9e2c33307254f0e2a893c182260bd49c253bf82f64ef67aa8396a777121405b53b984ca0bd414e53b7a4c22452952c4e1254921c64948870a76b137c1e684eea76700bc04d4869926221a29d8c9150efd4c2e2d1930aa75f03c49aec15b273d230e49888c30a1d4c1e1b7930726b94eb69918396a7570d3c19552a389c24a8a9d4c0f30a9613ea9d3c5b109a615342e453a582b60e02983c83706664c1a443c889110d4c4e43e882b072604941989312a643236c1999320a74703c49cf53a184820e5a9cfc5a906c205d2459c90311654e7639e92f6a737018c094539985fe05029cbc7e50b3617329cac53f0c7e1e0a9c9c37b06860eda2dbc539097216da9c8c4e50b0d4e3e317865aa71b020c00f538b8d9e37e29c4c7b10fa5) (q (ReplayFast.packedGroup 6 0x7d25c0cb81173951ce0279446a5971c243d14b818fbe0d6c3aa83010f461f4432a87070d4601d4965945d096a12ec5c0540d8b524fc24bcc0351009111e5219473281a29245cc8ad917262e842c584df020a16ac91e88d311aa498497f8b9f0e7a522427980d901ba036cabd83c1017225e42238b7caaf72dfc1a1815b06f60bcc132832b053a55a614c87b72ab318743b0540d94922e64a398b93174248f446b8b9f118a50345b7444782a61ebc0bc887b0f8a027c05480a30cce114c2235553a81a49e491e5473a8e62922a43c065019551ce56c8b9316fe5504a4394732aa62e62aaac075047e3ddaaa9c58b173a554c2c58b8716fa12ecaac55538fd20bec1a1837b077208ec0308b8716c612ec47e80a72a7f237c40f80caa8e72b645c98b99020a2dfc2c58b9d170e1fa425d806311fa54fc46988df0172207ca39810516fe0d0cab495532aaa0ee2aa9c23b2aa6032aa43cb7f2a8255eca43531f8fd24c7aabdc76f05f655ec98f8b9caaf71fa45ce54879726290c5cc85532a822dfc2c58b9d0fd21954abd849906024c7c3d185270e6a10d41e59486aaf719545bf87e90b16154ca9f9579263e1e8c46a85270e6a498427783cb0876017c9648b6eaaf3162c2dc5577a65e48f2aa0cb7f030e5502abac5a92ae71f7c9f855718e7a52b2ab7c245014e032aab6d4f716b955ae031863f296151ce5b780b916fa054ca395569820a2d8cab3c3792acb029c0bf553f85ba54faab1c3752ac3054c46980b928ad557e1788641049601840ef52f38a32145c1bd92f2aabb0ddc0be4b6b95ae2dac5bd815306ea50aaaadc5db03e955664888b62a7a7056c9e9555782b60dec9f743f587ea0012aaac36502fe554e0538b5aaaa309ec195554f8cda17d2aa0d5411725553603082f1245d552e168829b2a934a9c1935541949255045cc554780c2550c178891d2a8b20cc0945541a47a237c40f84bf2a81550e17886410f0955061258061019954fe030922f25920414567553d8aca117aa9dc0a9018d54e60548b8caa6f02a40bc4b8fa5420f4a521ca43148214f45c74a438a6e14c452154f1817a53c422f553580c25122a99c061259154c69768893109554be8c384ed203d54b630b83eaaa5724943e255298152526aa3ec59124be51f427755278f5e21ea405c80b123953e6a7c8178aa4b186c1f35523814e3fb2420c841123d54860888070aa3f149c21e551d82260522a8dc3f7091d5466462889b27c9535e34494d708b1545e49693510b795456221887aaa27145c2958142aa2300ec1f4550f8a560512a86cdc91b9a06f46f7547b8b1614c425683cd28f551fea3f84f2aa1716a4a0ed39f06c25072a84c6452821541e2d39505a4ce05d2a64c3f32991522e3da948aa4a71314929538780ca19149c35503800a1d9c3b288e6aa034cbc2dc54ff80be0b740a04447888e00129a1c09d017a4d0c24b549791362314a4b54fd8c3e2012a7dd0c120a206f481c528d85324a3415154f98a1611daa77c0f129dd53de1ba815328ad53d60889454a9e711ec23c850b29e315940bc54ef8606050297dc3cd0b224bec27854ed820213caa75c03b07d553a6a1c87c4a9cf04140548123295f4dbca5754e58a1a48baa53c4c9294d538e269859d29c315342e554df87e602a4a5794dd91361042a6dc89b08194dfe209841109da4dfaa6cc45f29af158c3e254d585260a340ba54d38796036427c54ab8a821cd427e83cb082652ac20654d18a1604a2a62c15b069e1ed4a6254cf8eaa1e8aa66c04b00dd532e08294c9815224c2a63c8b3107901de0298076a98b1f543e985870c2a19c435953fb8e6a4feaa61c63d082153062a380ff1e2552fe286877ea97b1dc41348732a977020c04d54b98a8a4f1a7d9c5451f6552de2fa94b588961b1424754b3a9324842a58d49d10c2503a45dc5e50ec1099e20988bb09dd045608a8266a95f20ec4588930a95b52744309240a957142c3bc8128a953142c20654278e6a509a245d26d0916113aa07c2e9281d529e1fb8490a94b151c9e354a386c21f5aa50c093003d527e1e69488a93b041c1748128a9370fcc23b5499806a0fa2a4bc73d292b18fc9c34d67822e359aa49c54f0fce1722a48c54f0fba1722a47c8050c2e186c3eb548d8172234c2dd548b869e1f5aa44c58b0e7a521e91e9263a4c613baa42c8d3290702e40bc548189e251fe93088d50b7551f645388bca8f713c493088d50b71203e4078904a8f303fc3b054778d121bb2a3ac53d0b7d51ce1ba817aa8e318f43d3426784ce035aa37c61b07d54ec6224848ea5ef14dc39e859309e64bdc930850d276151b62a7946b8b3a172aa34c44308ed519e2b28476a8cb162c39e94638b72498c27954618c6a06d2a2fc4fd25760a8aa2ec17300420a6aa2dc85504c1516630883eaa7cb4f943bd544d8c7e104aa25c7fb1041503639e9240a75704a49b793aaa7cb142420553ab91ae16fa9bcc0b911a616fa9b1c7b527554d0613282d0a65b18441f352d78ede1e9a969c3f708694b26172944aa52f1cd43e2527d806200d427c526b822e48ee028852c9f67165c2e44d67822a007a52fc8ad114124c62d6944c925316ac91d4923894a4f92490c5ab26c524662d59340829706640a549178a665032488c53d2659240e2d9926a91fb16ac9bc48fb83324b5a47bc5f91acd) (ReplayFast.packedGroup 6 0x18bc0d855b3ab663b5ab5eced71d2a06fcad982911d855aeeb5d82132ce659d471c56bb8b6659fc9458e39ad765af470281cf1c715af60e181b71c315aee7068e89037a389ab5cc5770ad65732b5bce0504423872b5ac39f0742380a1c7c38f1cf20e2c73a56b3863a0e0ab50d6b3046b5a841128234ad435a8473e56b39b463b841118e8ead631fcc71056af8b625ab6078818aad5737846ea83911bb95aa60d880150be95a9e0d582d6ad4b0a1416b56a386ea313211ac239046a3624b298e26ad43089c1108d952ca638cab4fc7a70fe55a761bb8b1cad37013cb4cc63503615a5e116807903d15a561b8836916215a4e2bb85b10ad61fd43fb87550fad59762d9965cad2316c46f38d611d625a3e09c818a871f0e341c78eaead1b16c43f783010fe95a2e36787011dc959f6b3e8384ad13013c00f5687809e0b5ab42c3a71ba95a0e1ba8bbead03093c3f7567f8b661bcc367567dacce0e0ab3dc5b315da59e60548be2acef062c6e54bb58b662b740548bb4acb303c40c19658aceb16ccb31c6792cc559ce2d986790c521b4ab38c2f305b159be37f86ceacdb022c368566b8b664f42b33c5790aee599ab34c05f2a7555e62989578accf09941975665895216fab31c6350da5598614282d4acbf16cc05b565d809602cab2dc201040e3922b2cc5790ad60d740ba56578daa1b3ab2ac63525b5594e2d9808b00aa02eab25d64b1d6e39d40e78e10aca315442e6564f86ee054cb1f564d8aae1ea2b25d64b1d12074c706564b8396076470c5649839e07547b45647853613d414c564580b601542485643a5361a3ab20c425257558fe05484a926f205f2b1ec3f3094611da23cc6bb094e11e20c4c55103120512b1dc66d0d5d16862a485a10ea64d4ab1cc6c707fa123a1f1c59f0892131434f83e308e158de1f886b9092d58d62158611006a0fb2b19c18529c554ee250953aac6314e4af5562f8a7216fa486c5f9121958b627f850b0b724cbc0bd55198a7e18fca8c562b810a07e26b4c7271ad158a601a861108560faab13c6730c32080c3595625a1a241f437290caac47093c365562184e60a82b0fc0f309f15876b0e90fb21ce07147a3561dac3a06e40e88f56ac3b3e2c0dd9126ac37240446c56058c2e186c3e84f4f9e9e073c0e181db1e753d3eb0281d5037a3d3ab02d6051e7d58667989053037640ea818d031209206f484356178546034c13950ef837a070c87756158de62112044c0890161584e4fe863f139104ce099806cac231864961560f837a070c878560d90ea4a64976515186224542a31c53128c5582e40f88deac1306249cb5607a4f21e0ab02c1c921b9580e29d8641282e16eab00c377175957fe2cb85450b9957f63158774abf712d425f8aa4abf3156c2dc55f78b1a16e2afac58d096616e2af9c0bd1fb557c629e84bb00c616fc9b8949cabdf235c918559d8e46121438d544b91a648ca2b0c5a326a50f0e011942b02fe15840a8814f008a225407183c32895509e462936f284d3c4e2a384f71e261cd406c959c8327063c0c982aeabdb168cae255eb8b1e16e22afc83d116620ec2d7855ea7ef150c31f806302524fdc209455f81520fcc44a855f08ed567e2a18124aad7150cab554278a864904a138124ab3b1da4ace43a98752567aaf4d2430fa9579e2b885730659579631b81b4abc7113400f55e18a8e3c4aaefc671089d577606b801eabb7087c82b55d9806e00ec27c47c78f5e1f1aaebc0810169575629e85baaaef41b4838831120b9515e28c85290875188eabb945687eb188c1fa55d38fc64c5aa3fc58b28fd574624284d8ab9f110c23c55cd8d4a1f52ad3c1072b4d572e29a853f1529202e405878282031cf4080559b8b32566a3c0c5350f0213caae4c6890f5e1f222e8c54d09a61742080c10109dd571e95e886c88f711ec0c055c582b60d0c0ba54e787e6539aae1c76929d956fe29d95bea69304149a4942aa9cf018ca7355c1821a041c51a55bf8a6a150c55955bd8b2213ca20dc42d083614b2addc62d0c5614b2adcc58b09e54b2e55b853d1a290cf630792ca83e707cc19e5373a6e648c2adbc107024956d69b885baab673c0c3e08f0689e30f3427855b18ed230d2ad7c77f24f349e42dc55ad8ed229c2ad5c769187956a62a188c526de1e0c2868124a4ef0cac93b8326ab4f041457e547d879a51f2ad2c07904320792ad1c4cb0b9d04ae102812aaab70214aad55a183de17d2acfc3ab0b9953b629a873d0b2653b2acec107279d566e26885ce91cf239c42555998a9a1732acbc3f7099210f2acac4bf0b79564e1b7810d2b2324841c940fd87c203f478d558f8a2a1722ac6c9790869562e3ad87d0ab131a8c929558785f61dbc98f55858b4a1a8c23855838e7a1dfaac0c5530caa10d2aa0c00900dd4e0e17d9382800b224c00252cb8c1a1f425c0c2450195175e2eb888a888f2dfc0c3844688f7531c23d46958ade1722223d54116fe1a542234b6b8fc60d543aa83b925961f4234ac695173229245c9955715b255dc5be8a4382a650ac1bb8b628d2b290c5cc8a4917262e0456c8695247a041446988d701724dbc5b5957d85e24ffa34ac69515ae2b3c56a87e3247a4d9c46b8735118a490234ac7b506b616a45ce87e30faa1a5491e88d3017255f41b281052aff05fc0538b62aafb056c196957b810a)))) (q (q (ReplayFast.packedGroup 6 0x1b3c1c4819d0352213469c8d7303a62ed472f4d739c9e1ff63fe81b29a7316cc12786cf109a18bc0d8804f1a7207445da8e4e9a73352c5dac2312cf5213675e81d303a23bdc155d6c11ae506a66c78d7f03a607446cf96c11a71011eb2f80470b66093c36781a92cf6363c6c081b9040e35fa0d4c1a90556368c71e82291ccd0aae155823704563612155cd81046238920d4c1fb03520aac6c082391c660e9472242ab846e363c0dc8d7e835338f475e81b91c39011eb2f8d891cea389c0e38e89008e08dc1148e8f2ce63922023ce751c4e071c74482170b6616c40238e8f0d9e5b2c37d96b91d0a2f842548bf2808f597c6c48e27008e39d47168389042e189c0d481b3040239220d4c85910b6213443b81a9066e0a941558309070e39f2111cdcf037e377210ec5230a4a59c210bcda1176a088c6c98e791abe394c7358ec5043a085c7814d5f9cf2357cb628eae9ca72ed473c82231b260bcc10e96bd1c2638c602a81ac843b15e42bb8ec5042e4a2c195832d03da09dcb29965d1a8d085e10e82171c62594c7294da1976a088c2bc85771b424f44b35965f1b0206fc0db8d8f1afe0bcc13b96bd1b2a0cac10e928aad7b09dc17985790aee0e841c396bd065d5a862bb8523297a1ccc1368386acd72ed4111966aa7a316cc9e8965f2d42367c31781af03620bcc0278d8f03ae34e2b50c1d903b6363c69c82f32d8d3ade75b96df1add5a566b081db1db95a2e1c6821d17953ade0ed81d71d6d5a1673e85790aee3924196830d1d9b3134731d6951cc539ae5da87bd0a4616c42928385070659f4b5981ed2ca6597416b82f70fe65af46d3cd471c4e353c0dd8e0c9a8f351c0db81c11a85351e6a381cd1c0936865da82230b6602dc6d083852cfa5acc11185b3016e1ef42d88dab0fe635f417b96849b4336246ca838d1b422f2c10e96a12cea36026d0cd951b0a085c5e54bb584461ef42d985230b6214945da824f016e364c1068da10f82369c6d587f30e261e4c6cf8d8f03ba074c0e38d391afe360402781fb050a06b4b3e82d4976b088c12b85b3016e35f41da8daa84473b341118e6b176a3b941da8de6976b5a2c7668e6b1d8a088c2bc857703fa0cb42d98bb506662b7c5e0c0a917815a2e7668e6b044616cc0fe8e5704625a2c770568d8cca1a3a735c2231d9a16ccb3d82392cc2093c3678e6aacc3598458e969506da4ccc58056618b660dc40578ca69db72bb45d8836f179539ae78283b51bf1398e5df836b15d9088e76685790aee5b8419682231cc639f473c8e4925160c3403c8f0303ca0e3c95a4e639d9a5b8411185790aee0cb429185251db64a2c7818e2d05aa0b646af8285176a0c3473587c10422398a781c7bd0b620bcc17b87f31e054a2e576968317613b6e76687bd1d8a3b6c71981bf036e070c7588e151dba0a4477187c11dca3b7c382968c9db73b34b708e571d8a088c3de928b1dc206cc42c885f10c62334b308ee30f823b9476f8edb2d1a08447164edb8daa1c143858edd1db6491623a9244acc359847168e15052609ec0e781cd1b7a3a74b6480d106220a9412e56618a461494148828505aa5b72945cec50b66148c29296bb251618d476f81af0f823b8c148966084475b8c11182191cad5b8e73e822d1c915b86766809d2cf65a84b3a96e11c66088c71356e18466087c73e56df83b2076c6ad56dd9cfa3ac40df81d703b25b56b648e32ab6716c40c54f0385e64ccc7818bbea66715e42bb93329e072f2c1998ed69d9b1ef42d88ecd070a59f4b6a82f705761fccb5e8f031c8a3a540db8e209c27384c73c81b71c613c0e766967d070a5b543de85b105ee1fccb5e838304ca0c2415281ff2b6638841498eab1e06371c444885511c15b5e7228e21037a3bf2b6acecd2cfa0e0c1c282650f7a16c4b6a96852dae0a6414e96bd03f61fcc6ea879103b237c2b6bc38507060994292852305ae59f40f796d72db707f471656d9adb207740e88e18adb335bc0e98d42adaf06643de85770a4616c428981a32d7a0a5c3f994bd2da21e9ab6acecd070a0e0c132967d1bba5a16b57964b84020a62766cecd0742592c1d38ddcac97592c0ec81d7037e3b341d396851b9d5b4631796a8ad9716cc37c86cead0b34fcb608df0ac973b341d296849c5b592cb658e2d1cea06e40e896d8ad97592cb6a8e0c9d9b3b34b6896cb0476592c71696d59c2206fc0eb8e052d82350a716c1b70396073471696c11ab55b2eb688ecd0f7a5b2cb6b96db2daa38341d18dcaadb739d41d18ddcadab06e40e896d90746373c29182c505320a6c30a8d3f009e00c40d896d500d95b66b258e272d82353ab6bcec31c4256cc3de85230372074472282c5053235e40278031036201b42ec96d58bca18bcb2680f90ec15b4e02781b0ad975b4c1d18ddd1b96074c0dc81d12d955b4eb258e0d1cea18f40dc81d12d92389ab68cecd073a0bccb67c39f2d9b37546e581b7039e0734b65cdcf2d9306bc0d6862f009e35bab63c04f03593b362bc85772d7a3b341798277065e0e1ab62c1bf1c613b3676682092d873a5476181d703b206fc6bc8efd2d823912766d6bd0af215dc29185252b660a14197838705ae3b0c7668e950746380ab5ec20303f65af472295b305223a547618ecd83ae07646bc804f036218bc77e4d5f9cf23abc0eb81d91abe3b34b60c04f2d7f) (q (ReplayFast.packedGroup 6 0x38ce39382629c4f0e141954e258c5e0aec0d74e1d851609d41468dc71d563c1c06887270c124bb442188f504c60d9c1304e1b836e07340e78e451af23bf415d82249c33054ca154e1187120e0a707c6131c11148e2bb85230b6215ac28987d72d3d382601992c29c0b09941c24d7f9afe3b926dbce15071638426bfcec307163b5a6b7cd7f1ade073470c4d7f839e35fa6d8cdcb036e073c6e782251be1368e71081b7039e39141128efc9a9f1c144224d439b46350c70681d11a9d350e0eb81cb1a85368e73a8e11039a356a6d0c43100e1367e43a886304bd364e77187c11dbd3616b3f86f92d25088e1118dd49b0338346a781d51d1135f631781b49abf357c2d887f31d29357e7018e21027207346bc4d4b812a0cde048801e855702a46be4269a5de4bb211acd6504c10896317821d809e06d210bc66903d1011e1ae8046819f398c58e83771899011e023823f019e0aac1c28217008e089411a821d04d10aae10b8047044a033c11a823b0af215dc2b596dd25162ffc195832d050a080c3eb4235843a15e42bb856b0a2609dc148828f26be08d4195928b1c663b8c6de8e9d0382070c39380d11ac23b74b1a8ed9005613b43038856843b06bc0d6862f009e3adc13b821d046b5ad41c2421d8af215dc195928b2d29033e1128201008e033c179821d042e08d46c282ab0476357c9e88d81071208940d08d531a96075c727866b00f207a442d8877066e0c341888eb1058a3a626a9c04f00d9352e6a5866b00f207a442d8877066e0c341888d61058a354a6c2c2f3047618d40d8804f1d6e5b2cb614d81844e086415596750c6a393c0d881d7009e352a155cebd1b02075c155421d808e033c179821d04d3088c11d82689b033bdc0ec8ebc84d30e9cb614235acb2033e11281a3032a011c11a80cf05ea09a4100967c819f011c067823b0b6236046af839103163772067c0cf05ea3602067c235054a08940d181a1032a011c11d82171abe09a41c1967d2d660c240f681ef066e21d443180cf03565aa4b50874d1975033e0d885e70c5e007c067825d1d32076475242698a46149499982d50ffa09a475881d903ae3b746b0890f2da1360611a82250af215dc13b82bb065656cc6c042359b0a0bdc17a82349b0b148c29282d905ae5accb3e4235844a15dc29185b10a4a15ac13b829105b656ccb3e82030fae1fcc7014225808e08ec2d88e2d044a0bcc17a8235036e59da47bc105285d08d6023823b1c5a089417a82f3046a16c40c58dce844b011c11d82351c265aec71682171b0a06dc71e88f7070a38cc1c6822491ef011c11a8d85036e08ecb5d8e3d1c2638b410b838911ee08962bc85771c660894945830906560cdc13d827910ea39046d892990c1200a49764d85808e08d411d8e132d7638b410b85790aee15acb5b8e051b0a23dc70a928b17fe0cac13d87d307665b326c2d68b24e923de11d96cf1c5908d611a81af035a18bc02788f71c3235fe0ed8d4291ef073c0e696c8846b08ec71682f305764ccc3fe8e15039e07346c94047808e08d46c2967d11ee07f473a48f7808e3614b3e82011b3e011c6c2967d1afe149429182352d660b5cb3a8199070607bc0f68309054a085c71682990536383c70e81ff1c3636846d185e70c5e06acb6c8e19006223dc00f88eb019e23d412e4da383625aa4027860f2db136862d8874d0e965ac26cfc235008e3614b3e819d2db536166bf8235008e148c29293331b0a0b643fe8eb11c2a074c0e88d939dba5b046b04d7f846a011c2bc8577070a35fc6c28d930ffa36560fe832c9b273ac470a81b903a60744b6a4d85840e35fe11a80471cf238b41009684846b011c2bc85771afe39e46c283851cfa5a143fe832b04ee5aec74782351db536160238d7f042e15dc2d8856b05ee36143fb87f30daa1a943eb8e8d05220a4cb5d8e0d1b6e3a3c30288890cca3626425880d0d1936160238e951aff085c2d985770ad6361436786f70dfa1c043ea8d7f070a59f415d81fb2dad35fe2d88d7f05ea4ccc0c58d818ffa379a6bfc5b3016e0b742bc8577109a364c3fe8d890656367c6c08277037a35fa6c9cedd1c660724b484d89acc22ffa6c2c5b3016e36146d18d891dc25984b3d4d899b0a095c6c487131dee0e14b3e82bb03f638f40de8e1c9b133c146c2c5790aee36140fe967d065a1ff47724d858b66095c05b86d5042e1c3438981fd0af215dcb3e832d0ffa3b7c72b8edd1b2a17e49238d7399ca06ca5dad2c506751ff67318ecd03535a745e540478b66011c3fe81a9049e0ebc9c541a98ffa011c0d482170b6615e42bb8e8f0d9e5aec13b8e711d2a0e843f18e7d06560c2c647484d8c6a06ba3fec0470ffa37541d98e948ffb16cc1ce83af016e35f4b3d82391bcd06a673c83b11dad011e0238e791dae0ed46f04047acbe0e2410b8047035236247168e750ffa3a3c5da8e8903ba353c02781ad109a39241018e8d1a731a4c47b4bb583521ff47478e2d2cbe36240238389042e18bc0d7965b109b06cc42d8877066e0c341888e7d058a39c23fec1a91cea597c6c48047042e16cc36796750c6a39240d781b12cce013c6a781dd1d125b2cb5c83b9058a39c41888c71177a02bc58741a9808e597c2d9824f0d9e21340d482071c3906a6b2f8047109a085c0fe8389040e38243fe81a8909b085c0fe85b3049e) (ReplayFast.packedGroup 6 0xff493f56a18d0e1a0c463569fa0e25a768bb85c722e15a568fb85c723d55a4e8b285c722d95a461b581051c32492c6b5568ba3ae171c8e5528b8b3a151494556858a860bbc3c148f78a8623da8d7d1af0b8e46dab3fd08d21160c34830567daa722b62169c2d30f89451e8d9914706224682b3dc769183559de1e384e30a5959d6744854b28de5842a7ac51929e959ce135966aace3176c2f1865cacd7043c06b56678a22147c0a2550f8a2e543ab30c11100b9482e7d2920b03aa44229fcc19b032e0b5a3e5c5a90b0a1f2c0ba51c78a2a4fe2811d1db204613b48e3557d86d655f2b2fc43d086e59763088804acb7012c0178070ac2b3a242d1854b2c2959660ab819b04e617c49334d8f9b1e363429656538b9a172c26987f0aca3137c2c8889e8efb1df42808784ac9312bc31f92faaa4f054ca934e278a6a389ab1ec2a305321cb4139494f929a253c00f562b92ca259c00f561f822201a40a15615ac22186caec83eaac27056c1a3930eac2303cc95156098b2a14ec2dc88d51def4bfc451873d1ded578e2d1815b068e572e07f8174ab93153426385caab6716541e68100ab0b1cd4ac0c59d2b0150e62ca873d079a4cd4a1c84eeab03151407f935e89e31644278557d86ce2c02ab3c1972d51556e0cb96d0aa871654ae454e98a8655f2a56c5432959527e29c949ea963150caa1549d8a8652c2245c56f09154bee29992faa6b30dc49ac4133806204caa48c1d32c91518e2c59462a59756fc9654b6b86022daaa44c10d2acd51de2989488a81f150ca0754658a8652729e9c36127a53d3e1aa8f4ea85f18a4b0a541d8a86572a979c2f325e54f4605c942a9c2b151470a4e11830a38429c5c5512c114e162cd9490a6af0be40898188a66720fc0be52ef892a124c1ff95e28597138416552d3817216bc3d792fd02a6141c43d448b811a122a967c2a305321cb43b04b8180c62e02962c3c5255f168c945c0ff09f149d6221963ca4330cccae45217a6ae0e2c1c6906ea3931f94aff4f4f8fbe3c1e3aa87d09e0b1fa41df4f038a2e0b5a77bc59529b13b9617f83b69dc703c49954ee1a5fe1f12744c5a31d113b7e2a2859726a50d461a883be9dbb47248c481bf22693b6e1e28e889db31eec2c34e278e7a389a762c5a901fe1d74a0e4ec38b663a7275ed21723121b6c90c4eb78d96125a758c5850fa93abe50986bb130539e6b0989fa91c73d3c73c88e321ce07347ab4eab80c248ba190c3210b0d3a96b1582129d3b16a41e484e31d33056c3da85869d1f1314746c3c507925612744c54b2c3d3a16352835f0fa139e67a78f7121ea06ec88f4e75878a0f1cac04e718aae4d32735c5a309f1399e2ab84e3078e1dbc089852c9c9f04ac1974e4984121f42722c9e313aa0f344fb48ed810a23b271cc2ef2b3d38b621f832a9c4f164ca7484f29c3b12dca3b4e1b89924b4a70ac59709f1384e3a993669c231674b284da38a7651926a7cd4f11a5357e9bc817e9a9f02e4054817e9a87368c2b58d4f0a46350c1d98d5e9b4715ac6a78da29abf372c6af8dd49b4738846bc81cd1d29353e2918e1105e615ac6a783b31b463a52708c56b1c5909f601d861704f9383617f93849b7b017c0664db18e021b3a6bfc0a917b915ae2b58d7f1b6215ac7724db18ad6148c1da8de71aff011c5b1804715b2011c1bb837916fa4ccc5b74d4786ee2b622b5c0470ad60e8c12847fd81562ce22b5ce03071e011c1d28b7e8a470e3c0238b7e871f0e246d8856b071e351cb55438f8a4636c46de856b071235fc1c78e050ff9371e0fa832e9b7b15e42bb8db783360664197412b810a04aa6d8c3470a45369e33f85f490af1c9c42b4d818b621e6c3fb485590aa098a2b5c56b1aff0e246a3c04704a115ae6a38d7f1b0215ac17b96c71ade1e6c74a4d818ad60c0c6a38d7f071216c4b3b81cd28e635bc3cd8d789abf073469f456b9afe148c1c485b10ad60d2414587f31d2a38846e38e1b00523874772456b9a8e35fc29183891b0a09ec13283070ad604e46a7cdb11ba915ae1c485770ad635bc3178d4f0fa6357a6a7c5770b6215ac3f98d4f0fad35be6b78d809b0b15e42bb8e49065535fe29180470af215dc144803904ee4b0caad832e9a8f351c01780391b4d351e0238d7f1a8e0bdc29183890af215dc3cd8e39051209dc7134d6192420e5a6a3c5230712011c2d88d4706921fcc6bf4d47808e148c18483890af215dc2ba85b10ad636dc3fb87f30f7a358471c8e130e0a1c4419d87d710f209ec3ae880d065e36140428d472c6a11c404d4d6184ee0a3c1488d609b0b1b5471c8e0d1b0a1c147478e8d0cca4b3a6dbc0471aff391474a81b70382070c7108d791c1e3bf2291c3890706148a6b0c0470aee15ac3eb82a10d3a4b0a3fec0472d5e4aba291ce110712393c6b087fd071e35fc1c480470a4a144c7588de72b665abc12c81470e261c3401785231dba074c6db8d938c3a4b0a6b0ce4f1c220e240238e631bce56cc09c81351ac236f46c98e15039a075473e8edd071209643898ee49b27011c2bb856b0a2600e494e829125864d4c76c8ee30c3213b43eb8d931721397e01c96109caf176c9614e4f9c22011c7278ec4871f0e3c72b4e119cc638440b68de69caf3b1473e83911d61394e1a393329c9f2b641b58b7c9c930aec1c24e418cd6079a71ec62f035d))) (q (ReplayFast.packedGroup 6 0x2fd2062c81b01895c7e052971eae4b4a9468c571fae3e5c8e0828c8329d220ac05c8e192e430ddc5fa571f88a20fd461e571d8bba09cab8dc8a308b55c662d184fcae0750c466740a5814a5c64b818a38ae335c0c29d97178b1a12d42dc88d301725c32b8ac53b0b1a16ec46980b92e275224a7b8a4aae1b522452d5703a462582646b936f00c25192a2fc3771c3122560318c02823b093c1dc40a5823a28e44af811d2c1202942d1835308a22c04179889528bd582605292a5112b1cd429d923111ae23149b79716823b257c08e88952c115bce2dc96f191a602e434556a58d3217d2b04c53b0b1a12d42dc88df103e30745388063018e24460538bb0823b225408e48c983ba032a44ac45107ea1f6629d858d0b76234c05c96ed0d172a0cb78837714b505560ab8114823b029478d92a50ebe151c96285a309c2163429d85bb11aa0f2c08e858d14e2304c25a8911176104760ad88a30b1a263c25a923724be2dbc2208c2b008e161c2649639087d02960aa8b45014a0554594811d1471055605281550b1a114461a83f5199e12b43ec4155814a0554052868b06a6225425a96a4912b1a2c29d858d0b76235c9b788950fc6344c2238a9f1d0a1cd49314895912a5c4c08e8ce0912b527cb798c5c82ab0bcc0aa468b88a20fd40aacc1d14e204760319702814b5c3422883f5023a029425a8894814b100425a835305e611441fa96a50a7616342dc88df103e235c46a84df0b562c444b68a3912d625a44b78aed15b2093c04a8091077e1f8c5ac873d1b4658243d796ef0d161a1406e80db029a055405281150ece1d9400f88c90086201ab52c53b0b1a16e446980b92d4a054cb8a836528565bc2b8ac3bb0fc614ec2c685b911ae4dbc6899712ad4b235c9b78d131505047608e84b508a20fd444acb450b1a1f6655d8c7d12222fb208ec4b502390fd6179835306f6592c179835306f65c3a08ed715088e28e4127858d0a7616ec46b936f118a0bcc1a9896b12de5c6c1bd83a716222bb408e8b590b521f643528e850faa508432587730122025438d86d11ace18d4b528212823b25a44b684df0b1a14ec2dd88df103e235c9b788d5080216ac39e8da30f5e037406d96ef02aa5c64052c8c50a7616ac3bf877b023e04740638895014a02ac1fa571b849e0bcc1a983b90fc62d6439e9717ae2e5c6628694e8ae2f0bc43bf57158b1a14ec2dd88d301725bb4223971506ca0decb78ca832de2296ab8ac24f05e60d4cb2583b90fc65c4e54196f315995c4670c9710addb0414b76571182fe029c5df564b84ca592c193553daa7a50aab87c265064e0a64042803901355c3625a858d14e22c0429d85b92e17235c9b78d12ae131f8c9b35707820a5592b82c55500e15b761b096dcae0714ec2c684ad0b72235c9b7889b24c60f349bf840d0ef2142c91756e18b1a12d4a9953f583164d729bdc58d095a5b824afccb712be4fd49bd57018aaa4f029ccc18301e24e62b7ec5552df95bfe1e69210adfb00bc16c96fb809e01c29fac35303060bfc3de87770fde0efc11d8d2901e2050402f85950a7616ec46f84b527e95be607896f8addf4bfc93085950a6a1cf427796ef2ca1498e25683cd24c616e2b7cc54b2c2a4c2cb0f9266a6f72d4c9bd8d28adef124c24b83f709b952ae03194aaadcb0f2c27e537ba6f6257c29d85950b76235493096e52deb036407f93c91a3d5b96b728ac6ade7165429d85bb09be51dc39e96f2adcb165429d85bb11a602e41a987bd0eee1fbcaa496e4986f30dc9af554985e60dec13283b905a2552414c56f391aa4bfc46985af0b2a054c3d7887b2ddf114c3e2537ba6f6257ab6fc2e928094dee25a85950a7616ec46b936f14d654cc5634a6b94d6344e08294e8986f151ca2f49038b4613842a38f1b01fa0fdc9af861b24ce1d3c48185f492bf257c69a4b23a57613f24afc95f2ddd27e6b2c8961832a0a624afc95f03060be49e6845127821554a8884dd12c2344c66884b126f5258666d8d1f095a4dea4afc9f9168e163429d85bb11ae226c4b0895f03064d3c07893a305fe2cfc0a0815702b200bc00f8069122e2c8a4fcd6df186e27e44fd81830b524d3c078961327460bfc689814118fe055c0ac802f29ee007c41d80691136245c66856df8b1a14ec2dd88d301725b7ab78c1532dc55b7e0c185a92c265b7ab77cb53158e041469496eda4625bae46b96e9a6de53a2b73c11f018d5b966448e1906ee2fe2b71c0a702f95b862038462adbf3224a7b8c3eadbb16a407f875d28bd5b6e4888bf8adb35014b6bd3712ba9541604a835d2a095b561b7836b182555f6abe8b10ada3054c1999358ad9f0ccc9ee56cd8e6a1cf4ac08a66ad97029c25b824306e20e5c441881b01915b263bc8396901f1aecb61880f0dd901de263854d0b62496ca8d857b089a01dc05856c5896e1aecb61880f1c395b0e35d95cead7b4f6c1ca56bb800e002405856b98a9a131c98051dda13a171c8ee56b7814e0dc49de817ead6b42342e391b8a847054c1b594232d5d5a2e22180a902f2531c23b5409a8121e0aad4c5432d665a2c378820911fe2314ad4878501b21cd415156abad564662b59d69320dd46be8d7908aad630dbc08282ef295a4904489891f0172221c0bf80bd072d5abe0a9836b277d5aae83d85c723155a2eb459094ad2b5a5485156a98ee6) (q (ReplayFast.packedGroup 6 0x17642ed86cb106a190488881cb232121ee0c387770f7a0d4c2ce8175029a11444508895065257141fa93d10b2a425456385af020a53a48478dd91056114c43d43f585e22b1a1d5c2c907121f641d5904107ea0ecc1d79019049646721fad04107121f6434482c9112a16543de8451295a0d4c1fa82a3217a082435a43f586a60ee415183f5217b48b48eb873d05e22aca1fac7bd0eee1ad410186190d5e58ec2f1884523b2492c1fa952b0e7a1de49498be5232a086c8ad504187560e243ec8689059222543de84510eee0ca482083b3288a41a63209226a0831ddc16487bd08a2225419483890fb21a24a5691d720820fd492550418eee11443de83290e6a5b3241ad16923a21b7c8ea43ab87121f6434482c9112a1144b41927f2032436c80c927f21a60eac1d083b1203249fc3de86b504fa08141088834a0331cf455982f30c820184a4e8c2c906b42948599041203242f483f90690052182cb068834a8c7579cae2527f8f7a1ddc194946321a946ae0178a6b83fa5c82450c61b075300ec402432994c25ce2164c59508a2168c8d581870a8a57fc35b93691c2a57b424c87350796186c16483a9076205d4aec94eb029a0564ae484250846026c194868908c622a445087af01722a0c63986cf820a54da194c735112a11449e888a90d020bccb91821311f6238a164c54526d2385430d83cb0e6a061c35b84990f7a4b14af685b10b46138444a859508a20b241a981752bb253ac0a685830b0a055c0ac95c9082a026c3a786cf06521a2423188a9114a1ebc46294b115051b3e1db820703fa1b3c14c867f03364a7c139432988a2026c1b28329158e04140bd883b26de5cdc53543298a8a4da43a78e150c3616c427086cf058e0a640ca82011ace19fc194927e9153165423188a90f894f463d78c888593186c35a8a610d5e0d5c2f781752a0a559410894eb02ae0edc14c83fb04e60b1e16482c70a5946ae2d18895071211443ec8689295a5bb4b8f91ab2b8a0ebc1259198a3570e243ec8689295a0d4c22888952dda5c7c8fb877721aa0e7c90682f323564a94320865f244d46ae39a827b27a246aab8fc7bd0b46482c357866f0ce2178cb1d86b509c21ddc02388450b0e058cab2971eae47168c1488b22ae3f436484086df219d5bb6a56835307121f6434485a3112a16542288c370e6a1d7cb7691d72d9a55249255709a3ae4664b8482e9048a2eaab84c24514a95b3634485952a5650c4906552b86ca5b32555c7af155654aab66d6cd02a6320ab76c5a309c21ef435a86af008e19c43378587029a056ca1896cdad9a24943e287af19055b3605c942b158147668b691d90dbe474ab41c45106a652b41c487d90d1222543de83bf21aa559610686b4aa4f144c2c354ad912a518e3de87770fdd4f461858a7d18160184a56524b85e20b9c534520b8c2a185c27e4a618bba17ac3574a41848a41ba44ac3890daa02940c3859d0fda538cad195ff283a0d4c0ba814d24960b7403a88952416290412783bd06ca2984549c73d157529860868769283a16543bf8913122a02e4930818101522a4a520c3890daa02940c394e30fda57fc1a9924b05ba2254a0e807524165074530873d1481482e0c387ed2bfe16741a98175029a538c905824f077a0d949e889132482503c39e8645199d482e0c3835308a216740ba8159013600e400387ed2bfe0bcc16e81572b8a538c3bb8a610e6a0a8413985dd0bca19740da88e3073a482c1bc968294c31da43bf891b113a2e1c48b8b92912b0e2436a80a5030e1fb4a71859d0b9e57fc1a9924b05e6507424c95a3112a5b345338a6128fa299244ac3890daa02943f68353030e1674ae2817502b2538caff814d2496518c12783bd06ca01d417981050b5e3ce40bd889510721ebcb778c34a8c70e2436a80a50b3a061c3f684512b46026c00380b3279f54e47ed524b877e093c5248da385e2426a555c5af2a4d2a4e55593b5152502964af80a50fb22d346d180d901fe2d145ac87e3096a518c39a8e8515b1368e06c80ff1b462d123ecc0a501b2257c3ec924b279e5594b7680ff159a2aec25a97092e2b1cd4a3156ed814a1f6492580d9279e5c52ab8c49d2bed559606c93cf2ae1368e25a8da2a79f043491882e926e2567a925cac112be02943ec9565021a1da406c82e924964f3c697524b8fb2029406c82e9021a320ca7b924b2b3d5596560810d0ed2036417494ed01fe567c41580b929122f923ecd5652dda29c405295652dda1f64b8f955715990b4e169877eae43021404d571f81b255c625a8da301fe2aeaab2cac112be0294b91815b068604142a180d901fe55c4b8f8c3b185a5c243da85910e6a0a1c279832b11722eac1b280b92ac95c7eaab8d2eaae3029407f80d905e255c29e7d3cf0e6a5c22b74c1052dd23862ab8d2f71a3150c6b908c82814b02945a6971f014a257cb998ac1286234bcb8487352e792f765f28bdd0e7a02a4808827b1fe52c8e9528b22a86304342a1876900c250c4a56957119ae1cd4b92573da4822fd4489973b81725222b9cc6150ec15cde1748769118a21ac92082ad0e6a096c14e5733ae662b02b9ac3ff092d5cce641810d2e6353dcb74d6e910755cbe1cf90a6ae3f0294b8f8b4cae5b168c2c3571f814a5c7c5604b9786ae0d6c5cb572b8b660fdc165572989620fccb455727814e) (ReplayFast.packedGroup 6 0xecc1cf955126c9029605283890fb2190416e806105e656ac47b4a4182b60d0c2d4935d04f2451a0b0c3ff003d029656082f1020a475413183532b7e02945fa9557187a2e5c1bc883b26de4d54b9b40a5948202941da83a32041029652080a502c1290656082f123b629041c487d9187a49fc5fa837922da0e9c8b151dba3aa555c17883890fb2476c8b6927f848a2fd28edca4107121f641d391daa497018447b52098862197a8edd43117ea09148b14a4187121f641788a4117e947660ab8272a3ab001c69751d1ac2e0a6a8d0c0810161098e8d087352b02098a8e6c5db0bba1eea8e5c5a309fa4a9490594eaa38b10c479151b58b460d4c07f8c36a343001c8d08262a35306b40d780590c6d46862a281872bfe4e5c3f68d3507ea2b328b4c0ff22b715149b4946f1c294566212927d07d5098e07f8262a28f1ed4197832b02560e843ea50fd8db64732047c08f03f142f61fd82ca972f2fd4a448c3c88bb11742ad846284c7098c0038b97217a34bc3ae8ec507661f42869cc8306ea30f285ec0070b4611449058d2f0eba5294a7584fca1334904834c84129ed098e2d1800708a22e5c1318d2ea04350c48dd48a78c7e486a131c75d186d0586a18908c814b0e9484d4007800e058413180a5114d37660308f3088c30c7410940a5814a376481086890e7a11840c390949bb302946ec902185e61cf455d873d186a389e03086412939376605286d508a21ef435a83570e7a376411d8abb08c21a2425b86412b51376639e8461049612dcb5948a782c21cf41318d1887570eac30b85870f721aba2b1c42328b105a6378890110610586003826302d205821fac543020a551a0b4c16907ea061c05290db0762092c83f416987ea061c052868921a6114405286d50d120fd41a9859d030e03643de83890d6a158c184827d2aca08449c98169236a471487e8335005a182cb064563830e1a2484c84611c4e1ebc1788a8288c30bc455d43f5830e029436a87bd08a21ddc19494450d1237620b4c59502d214d49e48e27117a49842b188a7122a118422f83cd093253841fa492b8a6a4f220b4cabb05d230d20b0c263000e029434480d90b2a40840b4816112561eb43d79069217a0e7c13c832aa17b165406c868912561ebc83487ad02c205a436a87bd08a242f43bb87ef15820bc48ed50bd8daa1ddc194828706560e9c1d1837b2e1141a6adf8c7514fa4f249db94b09257389c3e28ab312562314a585021a042001c05286d50f7a1ddc3f790daa043098c00380a50d121b543de84510eee0ca4a2290198daa1ef43bb87ef20d129868b491d50dc2472a338c0a7048a03221facc1d24822a7a1d5c6170ce21aba131c0ff000d08be2f186ae814b08bc07f80a505ba03641798262818f3ce4af99080814b0e2405281870fda538c07f822f018e436c179873d157656c40829702845f03fc1c480a5030e0eac1ab8a3d20320e24052818707560d5c51e80c707ea08ba51ec7ed10f7093c1df43ab87562e7241ac37b27260994aa543ab818e0e24052859d030e1fb4ad185cf06a60efc3878715075620d43bc91f10f82489a41ac0b72a724042117c389014a061c84c40c78eee1ef407f8293052e0a1c1a985eb0e6a0e24052859d030e0364228822f06522e7404880c7106a098c56382e9187d20d61bd939303fa0c9a131c26329da347a063c3f5106a21ec44a8a3d0932031c5634a3d8b9e172c1d288ed8a2e146416a489583f2084a43dc26310f653b40a98c76845f1ddc3de80ff052603ec1a985eb071202942ce81870fda568c2e683bf0a22093c11792f307560bc41738a3c875702dca9c8ff2845f11443de822f05931cac3dd422f8b3a16c4a5d4127815211da063c10517f2029c030812727e6031a003c2c9075608bc81084510f7a22540c3859d2b8a0d4c0ba815711da0bcc344800714c2061c86a83b1049641ea530ca6104225882003c7bd0d6a0bcc2ce818702ea05640ab95c50eee026c0038039005e0a8413985dd0bca19640da90d50762238a847c04b00d923b60c383530d120a8c22887bd112a23b4869873d15760bc484a504195760f3454f50218756061c2ce95c50592408416e835302ea05341798895203221ea810c22f07560b240c3889507ea426480cc73d1a3d23b610886b4845f0eac0c3859d2b8a0b2444a87bd08a21ddc39a832906a605d40a6822f05e651144768689030e376632090c88bd7176c2f5876091db0b7443dc8350b5e4f44131877f122a5bbc68f48358a6a150c55a42638ed230fa117c3ab030e1ddc16487bd06a6114444a832904c6511496092cf106a17642ed8689045e0e9486a422f830e0d4c2ce95c511da1a240ba815908a221ec6ec962305e219048f7920922b24894186822f1495376604d802f0c8244440e88fb690f719048e8483584c6061c44a8835074a368c5634835830e1ddc3de83530b3a571413192cf0bb623b42ec8895173a588c56382f120c2425cb3f908d045e2ee2131c59d030e1ddc3de835302ea05642c1857f08a2225419495c507120efc43d8689288a20d40ca82850c3a00e49618761040217942f585f10e4a1ca493382631bb2190417882e7235247bc8ac831114b937662d88d670d960b5c96d805b0a5a125c2a685c1197a487475e86df2315098e81091b32342451c06892d104c520d63de8777259e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f12282c44301521284b4581790a0a3b8644f8838915f3134082815329d220ac05c942b06ee2f2a169c595020a150c05488af0a120b4c3bf85672906244a457c0a908861654b4584770ace3b8445750b98d4a522a80cd28f02950126024814f02a2200e401882501bd3fc63b482e30efd345e12693be98ab29a4171930714f909261248641284502b60568ac090d70bbc462936f10d6503c6b581c9056122661b58898815b3fc405687bd1d6e0bbc08280071a2e315418493f501b2567c415936f102202e44348881123e50ac1c9814f067621d443190190ed20ab47199240a03333545d54ff1815a16a475b82ef020a150c0038ff102b64f4c1b2818b262602e4b93817e9fe33adc0038c5497df08f41248bee98ab17a417781050706036cb57823b18aa2fd27f5c0ff0ebd3f7639e96b09dbb0bbc342c10519a903761518615259d02b675b800703160374af180ac81bb3adc17781051dba036e66a8bb6815b34bc2ca8c4705de04142a18bf5140e280c6978d19047a1cf497b80db01ba4efc1cb856702a221f443f88810172498497f88c502fe13bc3e2877f0efa02b42fe86852a053b7608296cf2d5e08f45f94e05865e38141964ed98316578a3afc75f25453ade0038cb4843f0dbc415936f017221a4440817f0562087c1cb4d1786e20dbc5d54cd584825ada62ac18b048241ca623c37117e92f7624f80af0302531cb614b5f8e6a4a924fcc8b3117922661b78c0a8bd317a41b8836b176d17a662383771789005e17796ce800f1ddc0038183002e4e2c2ce85510b964f0c078835305fe4e64b098145265200bc08880712cb2109414e82991d12065430e92670be21d822bcc57b092d08be2ec822e8ad717c42f683c91db10c762ef85e70cad098e2f383c70bda0f2475b4017800e060c1c48451002e16a41ad80f105fe4e649d1961304c6599c01785790b0a1f8c4af831d21a62824a5d856b0aaa587c4fc95048ad7114407882ff04c61f8c9cc802f0eee1374320865f0ad60e9425b8071009e3b722b5c4b724050c7622880f105fe098c3f181830eee4f042aa84dd096e190432f90c084c70d6c0c183bf0b5205040ba9667005e15e42c294bb041a1f52052c5e10bd2196200bc00703060e2422880a506a6005c17f83bf04c628044ff8d170ad6257c25b831d2a22335426e96fe863b03c49cc818305fe0c7401785552c3e007c04882528ad74e6401782ff0306093c04d8bf3001e020405380711fe6155417393c11875098e228800703060bfc0788353002e0efc052838904c6257cab286890ad6475c39a877905464acc913456b8d1203c40c182ff077e1ddc91692c1251a4062131c45106a6001c078801703060bfc1df9399005e29ac2b59667014a1ddc127809b001e0564040808700e205d4a5385550ae24f048d48263065e2da417391491fe62f741149128802f005c6974895892e1bfc248446181022aba00bc00705fe1ddc00b87ee84c700bc18e8263040e4b04961971d05390c760178011021e5c140a24263a59e5c7414c401786a6001c0789399014a060c22880172c2615bc13183a506f6118414e82a3063a22540488aaf1a321cf45fa8c3d014e0b9c7f84895805e114404d800f01024b0c03881ad0bb2176c44a446188a203c413181832c2615c40ad8777113211841428201065d118696782990d42118244cc7770bd61144078826306f6060cb0985710ade056c9cc802f01365c840078081065e09b43b085d9036a01c444ad4a70da62d7c5b4823f034e3f7200bc00727320d4c078802f0306543c0528451112a0a741518017074a226439e8d1891331144003818306a603c4a879399005e225414e82a3002e02945cc8091070e001c9cc859503064f042978555155e3fac44c9261252613bc1e68c549133226448b8cd69fd72f9411f80a71fd5005e1db824f01364b0c00780170bb217740d882731557044c16c4895800e03c41a980a5030611443bb873521720edc5cc809115561a0444a8386a52716bc0a987af2ddd225607881830bd64e64017950f02264f049fc88950aaa0054038489581e202449cc802f0306543c0898155112a007c14296869557165468c8c8309be14d43d78aab0f8a1104221892d1a1222fc27783cd19ae1554b0f80b1294d42e69cc80f1005e060c12792c101364b3c14c800f002e1774038970104e52abe02580b084c7060c1db81412356518a052c007030603ccaf685a31db6152c7448451014a1144b0a8006814b03f4b0f835326160bfca1696f92cb20654b234007800e098c0528aaf2526001c13180a521722b329aac0651f5142e655790b925271b540c393970a9a1f9494950b9955e16740c390b92b321b54949c777238b197c32090cea1734714557859d030e0ec485c854d0b9619041788061212610c479351c5955e16740c390b90a9a172c125864100c2471483c50b98daa11443bb865f2a22349485c8ce0a3ab0104a7e50b98c7e0f3485c4aaf830e4754557835b272e1f942a68451204201d48208a9f00ca3eaa557c59d030e2b1455c87ed29c6568c2e78a9d155e126422180a907e611dc458889b122d47560c391d5272e1f942a69162a4ff018479c51db80c63ce28eac1871a6a1fb4a71916380c2451e03a8f38a04358141f34b97830e0d6c3f283be814b02945604a4182b60d0c2d487b51482) (q (ReplayFast.packedGroup 6 0x1e1280cc15306d64ef40be4d4b9a9605f2807ca6f021a335452c4fef8a9a131c2e44d4b814e296203bc077022a2b32549d35914b1210627788bd24c2227448a93e48f0b0d1c80c4077822a01dc54983f5022a21046a587849b3319043be47858b2a2ac456384430152128412686890f0a117a6a5c841251e15342ce8777098e1fc42e4487fa5121dfa420c07707ea4a3c08a84d310fe0bb455d8ab1128a25245248535015212849358d4b14e256b4086877f108205fa6a5c0b70a9a16c46cc8ffb200e3fbc15e82bf052614b40aa83fb1a9521fe947807707ea045493582ed0b2a153455d8535201e0e5c43f888124c2231427794ad0ef9403e1208a5a91570ccc1b5933527b60e4a416c24d073101de03b859507ea045494583cb156202a4250925f1156207c52d875f8482032203bd28f098e3ecc3bb87f107ea0454807928f0a9a4b141fa8115128a2a0c03b8a71021a0b8c66a8a5a80ef03fc2ce815b2b021d3c2a6875f09c216c403b852b0ee620b4a7ec43f0b0d52b61e5863d1c354a3e08a928f295a2a7aa78c0a30ff5538655d8ab1208211644fc84eea95b2a4c2ca941d1576410427788bd113a245a283ca8306962922282c0a9088616542d7815306d61ebc0be85051072141c44f5313918a52fa947c45129c149ae1b88a5aa01f5b4452d45c387964a2a231c4a108ed116625884432a510fd608a8a90856f0adc29641698a8a4da208ac46308b204142ce8115069e1ed42e184b7049a0fd439a87d70d0205a2457c54d07ee131c21b48a5ae36205a416c44b2d5217d22e1c5c3022a4fb423182ef05a70414a5641158b86118c22c81150b3a15343bb86d50fe21724263849905de041466a88a5105a04141778cd5098e12645ff868905a62f8a452c24d05de041466a928f0a9a16c4962958101fe1d7c39a874f114a310c9898c2a822b118c177810508b2170c66a900f022a20b64578bfe822b116423185c3201e0bbc0828cd50a86045406c8e39105a4984ade8bec822b118c22c85c32d62403c177810519aa11445d8815b068e1534132811524d60a840ca803913062fe45b184d3012208040d190bd24e220143258434a4d715342d8877711422d8c0488095130626045fc801f217a134cb2f9503086a1d8c328926b09ca1d82972cc430e7a30d285ec3c725c9403e17781050a9a33542d892c52b0203fc3af87350e9e5ac45d888a581fe0d1c07e815b13022d8c0488265022a359c00f90bd0ee617d40f792708b87118c177810508a2229466a94e117a2170c5f648a588c60bbc0828cd508b222943da834f0b3a403ca6cc2ef28b3041466a8b62a01f231c5fc48f789620332463c7e12b99229623182ef020a114466a94e117fe0bbc0828cd5114a22be39e8bec914b16542a188a5105a49845e893b517d922964e08d6a901f228c97f94d88f0b032440f88aa88c70bc4231473fa01e40142e38fd688c753f43c28463115e11642ce8caf28b20fd439a948b0d021cfc65380a9179612dc122880e8e7f1674657945907ea1cd4a458681096e16442a681050a8611441fb84c7118e26f431e88c12cf61cfc47b940910762294a78552b8a86551aa2cc4b70daa15343bb87f11976172439e9458aa0704142a1877f123a20cc094805f2cbe00ec21b54fd8f0a1b54231854d0b3a1ddca5295810fe21cd42e4849928b3131c65d9313194d240e1bc8bca8f0b0bc4231890328b232bc2a68591020a150c65b8cbb09a61cf4a74882d10622044930881b123e13bc3c283cb0c7a386c21c9669194d240e23194592b021cd448185432cf61dfc489933d81724a3660d8a5fa9122f2a481c54d258a32ec2ca8cb72b021cd408285431796029c481877f123a20cca744903937e4a2c1e587630a1201dc6538443094211dc52f925e80ef03fc07e84e10a9a510c03b81171ace1b1c040890288bb1a0422e48c18f6a056c1328e4e88c70bc422c845129c2041499e8caf192e16442a1859d079a230439a948b0d0212c40318463251a04a2460c54309de2304408939aa67b1144a708cbb195e325c39e85950a860f34ad984ef0a1222f444e84b12679538607f93f6a033056c2ce85b1203238129fbc59d27ed532e1f994caa7ef1514aec915a915f0d1c22cc459115e0bbc8eb48af88b20bbc08296af049a041422c82ef115e4fdc9f694ad99aa2fe29fbc45905de0414b488cd51383018c5e849bd898e0fdc2a6958d2d71116622c8c4c918f185c30684348e7f150c462936f0f0604a431e805f2d71170e25b93f688b30bc40a988af020a150c2ce83612972170c65784b70b221cfc22180a92d1605e42848839107620f445188c526de22cc3c1877f2b3e573c27686d708b11cfe65789c1137a190425b81050a8653a4aa3824b00c205a441588310e7e1ce447b8683017224043b388c71c321bbc47c83770d854fde1e693f68b87170ca2cd3ed196d170e0a9810508a232dc3f09021195e325ca2c83cd096242fc2e19210a8b34fb43f08c970b925ca42658ca6a51f0bbc0829458915f4a3c457948385de518e0828cd517fd4a3e94788ae82d353a43208168a8b31da41b7886b285b22041cb53d180c602a41f994af1ad521863c288611ad54ede1b88bbea6cb02446b353138d120b4a947c2ef2d9e475a946c8111155475e0828cd5177d44a666380c88a0b16bc28250d38d12) (ReplayFast.packedGroup 6 0x46c2da866700924f0c45f8737181a50f42cc8c030b96130c1268c070152248a45fc73d0b264cd44558925125a0b7405c88bf25fa4da44954667820201ec2a893c304b216642e584c31226054c19993070cce230c617491384b201ec2a885990b96130c24c943d02024f0c4898c5318da157c604491384b2199e03d85510b32172c07c83e188d2385212cc07b0aa251ac03d93c30b6a0f840a9836b06664c1c12c8007184109662a8859701f238549af861b22b2050c0a0810304b10f8608085b50cce16d4080807b0aa2165c07c8edb1c2a4d7c30d915902820a34b0a83e1000e265cb7c473784923012333c24918c109863d7933525a64bf418d817d072a0c643e487370cce042403c8219147e0982461cc091d6e30a226fc88707290406430807a80931cf42c9853509be16bc3b482e306de04347f8810129da244c1e0802b017221a4461923f02fe064c024490981a2097448480de94070bd497a48618b3a584a1e7c1ed065d01ee501943d22c6134435b941d29b601ec17781052d9e31f462e873d10c101eea0e894712862aec54f8a830b261cf40a9836b266a249449680b925a622fc97e817d00f624ac277810902160f3c40154db940616648b184d10d6e54a417794db020a0bbc66a8becaa530264524486185de019c3228860a2c7280c2cc943d07121ddc3f885cf0986458c55880a9016e3f6aa81ca67260e29eaa70c60b25d9536e97b94ad81b252fa999c0a9049a054c1b5833326653ade12680a906d64cca501c3890eee280c55482ef2d9e31aca5687f11d6e33b497b80d90b3a52fe1a3815b02e93ade35b84990996134c75b54adabfe426c676873d21b616740ad94d4907f0154058417b907e05eaa34c53b237d50e62c9892aa84b0f647445423a46634d275bccc51d6e339a9f6c51b0b0d202e29f863f07e6137c40553e38b264cd29edc6410c8a33029e8c2ef27b94c1e1719306a78b09340549332a6d3040ca1253138986172a8e1c88526a2470625d962e97b3536c46b4bcf979e2f6427b8bea93730e4c44089b912412d865ec809916c146fe2c785baa37b163c811c53b2b5d157e054853f0ed20dbc086855f02fd3ade08293d09acb4f8c48f4d178a0652fa51fcd6503d1281e1b88bbc940716d412449f9a1023ce40e690429373140c98949b586e22ffa4c9c371274121062578840921b0b8c1778a6e91530dac9e2473985da0cde123839682b31274a3440778a760b8cac9400780ee05649a78077066e05642288249000e58542a880f3030a1144744859d0b964da430d9159028604440a0873507960f1424c94e301fa584ca6a9267132626d44dc87af0d1222a20acc24902b2001c657425985ba249a0acc00704920cdc03b93c3030a1674b0981591c2215442e5825908a213a43bb95110cc20e0460d8c97196e31341ba83cd0c7e47fa12cc7e119761cf439c4159800e092419b8077278606142ce961301e215443bb94e32ca65724b0f939f02b202cc1c08c1b137e270c65b8c4d194e0dd4a82824b015209647f2473989a6132c64b8ca7079a11644fc873884930bb419b8077278606142ce96132daa001c1c080f10aa2172c7088777121a1fc49cf814d04912436b6a8717048e41ca124c90d0492043468b42498492304a486cc3f29c2322245cc3cd0e7121062c883cd0c7e210243fc59d030a584a361c6832d4223e436147398a6a164427745e98bd2140cb5745e986d621fa19bceb727da320c19b8c3d05c6538219bc33700ee114408985e905ea4f6a2f4c33719ae14fc25893ed1906001c2f48eb700ee114468c8a3f0b220f34a1c88b90e6a1ce407882f506c20a8c95d82ed1406281ca569023237a34a4388870b0dfe46fc8e0890d238522e60a9853f09de22e405c972702f94f6e07993daa7db3adca948eb700ee540c176833719ae3adc03b845127da585468c53ed8a7e16441e684ef24c224543bf850d27d936367598e730182363219bceb7066e508c1768c83187a538608682472d5d508e03b855529c21cd4b0883371d6e044c5048a051906346439e8d2f01e2055417a836124d20a8c0358069048e0bb400f901928460244054863d0c824a746848e1b1a51538619b8eb729c2320c697859505da22aaa70c007066e17a475b80771906538429a824705da21feb57850d10fd0cde75b83372a5330f4171810d27d9540e39a93b981e20d1c9dc433780ee044c0ad8a09140a03c4b3982f524d22e640358069066d514e3b99452a9c34d3c68c53ed99aa2fd29f2c2012e414f6e2d1854b2cea49f40a352898c2e0f9a420c53f10812dc65b8832c94a3499c9d14a3f8a7e34bca1c8d188f0b03cc056c11305ea051a03bc00700ee02b21fac0a714a101de1fa81152512167408a807707ea1e149ed93ed14ea0d843da88c7147d4f6e9ed82ed158e093480c80a714b54f6e9f68a9e8f0b0fd408a878525130bb49ed4785a7ca12c429f928900ee04543f0878509962a0c9b3873529c11e163f0859d1de21e14a8154e188022aec2c894e0aa0710042288a7b079a0d848109210a7cb0fd408a93e505da2b1ca56c24d0c7e508a9f2c3f506d60c24200928900ee045422887e106c240849f2838324014f96200904094a302a45284463888602a423153db958e5b2c52d53bd86c21f52947c63d0e6a1dea944d4b900ed1e161a787b5118e))) (q (ReplayFast.packedGroup 6 0x13da9b4c5a90d46112426292532c7205b498b9605284122ce41e80b91166234cafc8476a6a716ccb1c9258a6732f6c983d73b11a54bd61ad85a90f6a1f54352931717154b4e97a87b30b020d6c9698499096a12ec67389e313c23314b1c951b28422e2c34e833d2c461c8a969d2d3014e4ce452d52d382a614ec9698aa90b1a5bca969c53b020a4b4c0bc52f586b616a498b87d50d4a4bd425a8b8aa5eb4bd405393070d160d6c98b9339820a2f6c2c6954ca60f0d6c98b853b0172234c2dc858d17b54bd60a992f502f2041434552f586b64c5c29d92d38172234c2dc95790b1a4b4a96ec53b02a649fc05484a9155204140bc80b911a655e4969cfdd19d949fe254858d0b72234c05c88ad23850f8e1f194fc87b7131422496390b660fdca5a92590d3e0f6c92952598bea10fc9c852398aba16e28e1c443015253e28b1c4bb19c244a60b395e0a033029caae500f898a4ec27eec3610eba03fc8e587d09d8b3eb488681bb22693ade28f81112719395e1fe852c9a9756ec32c4ceb85ea03c40a046eb8c7a1baa674c641282131d630b880498e3056c6db4c69ad46306a630d043036e416a614cc292135315602f841097cb0dbc5f24c53910a4d44b174c2f92320e52616c4b90b7d30a68408391214d30869a494050aba5b5a478c33b10ee23c2609c4f928de4d7a606c36b276d302e3889080980f4cbc70c4c039e72410c0dd905a81b703a406d4be586e22ec25f0c10d06de05fa5e7d61b0ddd2e460cd8199064d2ddeb02880496d30dc499c4ab381fe1d748e58ec4953b017c06c814095270fcc24d840c948f04341bc9258947f185c30a935291a304341bc9239034e2342503d5e1052613da4dcc3751245265e2c7853b0fb21a2425985b9101e2352495c105249a05e2493c05725b924963a794bc9247163c9ba49138b1e5b62486c04b003d242629a958291571cf442048a98b2a535a44cc53f2a11218629a821f8e7a50ca0aec105021a29ba06dc15d2ce50126024821f02a6036c62182e3048e157a06dc0db00924f0ca418acc843f036c024821f05c6226448688611821226610f82ef01b601249e18acc8abf0dbc08693be843f036c10f889910c215442da80491822167400385cb18d2126426684c318b6157c63848998b6a0124003900f0092041466a8b60843f036c02493c328c62b3206dc0491a5e01241c4877701b61fcc621836f070a42d20fac039010a080472b81f481b70e243bb821f01b521ae1c190b484b3331c065424981522f8206dc04901b62b3417781052bc654d469240db81b6012412482ef15022ae40a9836b247a234c05c8d4a8493036c024824906d6054c12c8ab910cf162c48c833684b30dac70c80b911a648f49188b91013233aa124c53b0092096206dc0ff0092036c12482ef07160e445408153148e02645538a59014e12d439bd12902f909665408105140e24849d08bbc8493036c1988049049213a4024825914b208f4053901884b30dac02481051c325a44b57883b01722314469923103b6019c11e877d0e6a2f3a124ca81020a168c0ba814d140e4efc11e8bbc81b7012406d82ef1502054c54940db8a76012406d853b00920dac9ee89b907261cd495291c31539036e5408105140e564203dc5930e7a4cd2024c2590e6e036c08d807b049221ac0248867000e0f0c674486b800e0f0c611486780f6036c39b82592bc6092612482e3000e308c04c8b688493046c12488670b261cf402488ab1815219e616930718e9092644c824902a60ccc454892711024ea446287351a2d09261248c6301322dda10fc2f5043d1cde06d825904c20ac46098991131e03c4af1815b078630d4b398c27293e2dbc60e809501221554b0f801e856314ec8df88df110e235c46288d310d21da417182b08787169cb0942b186de0434158878303860e5a130d30704c1096606d82f500f60e243bb821f8fe60bb484d41938482032a06dc3c300f6036c0c9821f14d20124af18ab2843f041417795e3000e09643b4873701b24bdcacf821f17c91cde00395e3297e169c7ee8ce884b3578c6168c2325ee169ca56419381b60f0c0c98a71009209620c9c53b237e235c9b788d310d202e406d83c300f60e243bb82ef280a03640c987f321360d1caf194bf25ca436c13d83852795064e29d810526de0bbc09494050b5e1da41b795530325036e1e1807b0e6e036c62a47378e6e219c1308a5c90cf14ec8df88d3017201dc024923f0662540c0a685a32b951cde29d8105237e235c17796cf19aa2e8c082876906de21aa1e1c07b07121ddc39b82ef020a150c1e191bf11ae4dbc094805f0fe649fa1e1c3c301b70bbcb67810500f6036a1e1c2ef2d9e150c08282a504ca24248df88d7118a4dbca02812900460f0c84d908901a22384433880901c61cf486d877d05220754821490980f6001c45fccf501322e6239bc737054a01ec45f853b237e237c44382611496230e1b8824105da0e5a130c53b237e237c44388d525fe234c43780b90b1e054c1b5833304c122fe53e96d114a91cde152807b061209941e19089158214ec2c791bf11aa498412c9477125600ac48443c380f60e243bb87f28327064c1e14667add646fa12cd5e3157504063448b9c80f701ec2a8811b0202096402488bf2786304a12cc66700f61544a3584d104b1199e080807b0aa2) (q (ReplayFast.packedGroup 6 0x4f2c46980b90b16046c2d384f309de0f041e5802b24a6458c0a992fd2c7e05f4085810913ca027c40153cb86d6458a9c3c09917254dd617a80f106c24ee41328099012e1d6c6e3d2c3053136f61768d98994748f42df84bf1a3921e61f292f5128a290443c8735277214ec61688d30172328ca56487990f20f9429d8c2d11ae226c46284bb270d21e629d83e510f230b2651c2610e7a31f2616d1bf247a349243cca41128a4bd41f288df110e21e439c446785ea03c423393b9068e0994ab449a5aab20a6243cc2f501e20e3c0aa81130eee0d941b58879134e31744d293cb24d121e62d38467068e09942be80930132052c193446782b64ee41a382650bd6024c04c8dc687cb290497a894507ca4d3c29d846710f246fc6168d3490f34ea439a8e890796235c6518d3504c221e46444ca38972546243cc2f526ea3a22233d4250a76338466d91bf049a12fc46f881f01e6152c08982f51b7a051a1f2d2f5269e14ec1f291bf10f10f96a4a88d71136251497a942527523a241e28a4119460f9429d8163012611a4a3794ab0b66119c0aa874f0f7617bc0b094b4a95731cc1308d10a92b056c46b889b25ea03cca128e89078a290465185a70a7605b404c946f171a0f8c0cd819505ea0a62a37ce89079603cc2a5811309460fcc20682f50fb1328e04c8b868d9b12a465146338c661b325b8c15b02da02645b853d7a0322f2a4b0c19b12c14f2e034806b29414f260349268a75701a400f5375868e099404c929d2c8d4c5e25f85bea5eb087c947c5b5031538e60828e38911f209444744ef8b1613ba520c53b14824a3c96ec09916dd290696e8a41043e16d40c5934f14bf32bc91e88d30172297a96ec21f18354a3e08682e306de248419b4a41a51e2902233c5a709c2119c744528f813225141588b6e932f0e440664945843e02645bf47d980be051a333d64b2e1d0ce63ae87d0843f16d40c1838906721b543ec853b0cce087c1ad87e3155225244a2931726d21ed45588a832c9e296a10fc6670b6a060c1c483390daa1f64554866703060ce429d85a71292251456691bf11a6235c05c88ad118a265cad68a71021a5c4c0ad821f15760f8c55884a9015253244988a9f07e2133c27b83d90a8e4a3c21a43e389c216cc22484c52c720f8a10fc53b237e235c462821e932f14ec3338183159a46fc46a92610b1e265c96e52e58b664f5a4cbc37b0686060c17989971b270994b258299053a025c6c952dd8a765bc48df52d387ca13e2333c5b503060e2419c86d50fb2199c3f192e525ea1f8c63592dd25a54b96333833906b61f8c35194db0fa11a5e2d98449098a58e4929869f0d2e4962520c53b2a1221e2333c1050b6a060c1c483390daa1f6429d8a410cce33fa520c1050a76199c520516381322df2520c53b2dd621e691e85bf22c6349219cc18306722b1c2da818307120ce43ec887919f230fcaf882e919b63c4c68f923d11a602e4a448bf890f30ce443c853b237e235493088d301721ddc2da87bd0fde163c1a98bf920323224b7a954890f30ce443c8d34921712ec03193aa90f316d40c1838906721f6467c81052aae32240a993751a16525468f858b247a234c05c8179013a497466d84bb2db50ce60c1853b0eee16d4a55833910f21ef42c791bf0fde234c46a80b924c2242c1a99549132f036407f93c9157521e63bb94ab03060ce443c853b097e16fc46980b912175c34538487986a616d41bd955704ca0bcc3f7832705a255241dc84bf254e036407f829b2e2a2ae219cc35303060e2429d85b529da0ce452091bf11ae231443c80ff121649044cb8c2692171ddc2da87bd0fde1cd48e592a509ba12fc48548798a7646fc46b88c510f252c2520d4ed148212fc91988d711be231440f924116db19c45d84a41867253b408294ab02b60d4c29d8735097e48cc46988d511ae236405c88a326de2404a8485a90f6a29049b3948b074e1a04196962705460364a02812305d21de43788245017a05e42ae856508be2e9a19cd4ed06a614ec3bb85b50b4e0ce43de91bf0fde235c462889b279603fcaf084bf16da4904a198c1c96db1cd427e846f08d2242e8f687c1243d21e629d91bf0f7a1cf446980b925ca52245f64339a9da52ac1a98389279612fc43c853b0eee16d42df833911ae23149208b6c90f31ed43ae93c70a2651ba19cc0ff0b4e13a422883090e6a13f4237846929161fbc8f6921f0672180443a8879121620343a285d50d21542646980b9188653f6a448bfea9db52ac1a987770b6a555c3f781672a9152ae0c194ab29fa57eca765503879622a2a7ed70b246553e65ed901918d552b6a568c8ea9e740645e854aba95612fc0c194ed8a765bc42df54ab8a760414a559546a9b71d749e554d7820a5c42a56d01917fd52563ae9494a957169c39a94ad097e48cc46988d70172226c9b793cb01fe13dca558c5d29ee3072a56c735279652562d380ff09fa0bcc1a982a301324a72a41cbed203231f2a3bc0a929e52db604c8b6ca8df169c0ad84e101fe119c27e546385e2580a0aac0eb02a946d617991b4a867018ca4a541d814e1aeca7953ddadce048a9e5c18307124efe04c8446a74303fca5553918e7a1dea80cc15320314e3622484c12a352e8e0bf80a717454dd605484a9020a14ec93f817919f202e445988d307e655e466d8d1f0eba) (ReplayFast.packedGroup 6 0x23240c185b50fe61b340b049f18b661124262948f2c724964327869f13e21e9a366c0f10d99263e25485bd28ce234a366c2fd01320d1c9dc82650eae025c6e341619192060c2da87f314ca16043dc84fb0d9a297c4c7810d06de4e1c91e88d3017205fc04c809d068e036c078830312c2024c04b967d112a0f1c0b0498f82b6169c4c8898f18561314b1c9353068e03c4181933b0d3e0a8c30f925294bf297c60d46cd9192060c2da87f309f61b3496e809906de04345c98d4f24791b362c786cc94cb23240c185b50fe613ec1c294f3016e540c7fd8c2b1a0a29949884ffb870a163c7fd923d2993234c2548be528cd3fee61a94c9015212a41b784cf1ff5540e2c786cd194d53ce0ad85a716e221e2366c90308e61b3446994ed8952519a481c90318351b3691e86cd0b79532661a94c9199d536e2d3846909f153260868931895202a429c88fd07e6234c45988ad126153060858acaa963522499785bc9c271f7c70954ad915a02e405781790aca11e2a55c7b52ba5512e16f83969193512c4645495a6a246faa37c53d05c2564aa25c5b50712062a686c82b26de02e446b8d0ca60f4c1cabc53dd879613ba9dfc4492e694af62c7858b1a4124ee030893a9ca712fca994d93a6a24af4686d5d50aba50aa464c8c9069e1ed42d3810b0b6a062caab95d32ae631045658d3327da512a5d4c53d122523264648d0d0b6a062c1bd834302b60994195857d05e64f641688e5325e6042c5d488d311be02e4456881f1b262b2c3b7852d022e296c56380a7097e0914a0e80cb03622ac40328635271a2a7a6c9c8d726de16d40c581050a7a0dec1a182f31b2603640308122a593019c9644d0d821623245d488d328de13ec9df4ccd97f2522461f4ba9a47a2ea465184fb199a12fc55a4ca398aa12fc5614ba98a7a48cc8df8ca309f634c249dc2e50251232649d88c893e3186c23849cd8a7a041446f881f11ae4dbc03093dd1d5524ee2da818b06860dec17981671b25232608585b50316056c2d388c9247a27343f4830109f6333424c84a91a0a1124a479483175227c497a893a999b48f42df85bd0a7a163c55c49cda47a056c2d38c55093212a425d8d0d0892520c1ed89ed298227321edc3db07c63332464c5b503160d0c0ad85a70216234ca3787e9060213ec4648449098a520ca478ba902ce2582a47c7b90d8a21e2a41c01500360f1c0588490975358e49a9933b0c9e1e8a464c5b5031602dc46484a91856299605c948917c523263f488ad01722324086948917c602a4a649009099e2f42464ca6506ca2324127844694cb02e4a338ba92e0e2992a33c8ad017202a40bf817d0a16519aa37d3ed1881515e082817ea7db02e49e5d48917f934366868aad25eb14f48df4c558b7e16f429e858f159123263f48301077121e62d98449098a4fb49d84867897e4c8c2df477b99aa2f6a205c63f18a9042e43c877b04c2042c29d88c925ea03c49a7811305ea102c934805f10ce16342dd88df103e303612384b50199219e9478c6b19da054c433440ba69e14ec9e5858d0b76234c46f80b9110e515c606946f02a64bf40be850b29e60f34205546f8a7616342dd88d71136245c62e54578a7616342dd88d30172520a9e5cced247a234c05c94f8881748f446b889b11aa498425d853b09de103420580bd2d914a3e1b58c6a919321e43bd82610216087c464928e948318c43ba48c9adaa14ec9a78a4128dd21e63bd821f04c2042c43c92f48ebf029c3af487981e21ed40ad83612796232429d946f0b1a16eca2b853b0b1a16ec46f888710f151be676923d184e515e46f888706de1ce2464c5a901fe1d748e5948a8ef71dec10f810b1942163429d85bb1192234aa26c03b291d200e3288802a7af0f34a26477b84c24bd407887b502b60d84085821f0ef64f2e13282f51c0a0a649d5c03927c91dee13092f501e24d3c06d815b06c21ed46db821f0a463a742d4810b0a7659ec6508caf247a235446b9261118a38141c2812b010a0cac3eb827b0e6a228445c877b192e18f49e5806b27554f2e2aa9457028d4a3605c88a32a79098610f82610b6a5ab26dec51905b513ce1bb8c0084c3042c10f85b5031613cc1308dbd17fd458e2c685bb11a602e480c8c8e9b7b0dc429d8cff14831634507c5bb13cb237c443873891871634a46901884c313cc4f2853b237e237c44388c304c22efa4f2c4f313ca14ec8df88df110e0d1c17a866706ca1ce24f2c4f30a7646fc46f8887056221e64618bb089e714ec27988df103e235c462887911a5251611f80ca90f302e443c88c981724f5c6264879a51a0bd429d83472772199c39a836519422f2c25a80a702fe143468b877b047e2322433c2ed10cd200e32585f48ff71cd4a8146a985c60dbc1cb44f3a37e16ec2c68c9e87cb041417796ae821721e41f292f5128a290410f87770b6a4dd440187f705ea03c41b08451270e303408587350fa2026415186a9012e4b0a085d23d11ae231446a926111a602e42c5811b0a7613cc27783c1005627940a992fd02fa14340858109013e1dec06f85fd104220a43fd8893141e18fc1e949e5a47a235c4628dbd1911200e43c86a314824bd44a2937505ea03c41b085a70a764f2c401873501320a8c94e925322c6054cb1f8b8c900714ec520894510f24bd49ba83e50d464e1c91e88d524c2)))) (q (q (ReplayFast.packedGroup 6 0x3132093c12709523152639c2fd27f1049e0938c5581322e325b8c5572229049e04b818316e23154abc8c73024e0dac27d8cae98e73154abc8b7102c213ec63e4c6d82fe05f4281923898ab025c0c188d30172519c62a901906d62f2a62ac161012e060c4698c5528cd315e45680b928ed31569db8c4c97bf091ca434bd98b1e16f25b8c09702c2042c6468bd909522dc25ecc10b1a1d2dc6085818316e22f645ef4c51895230b6a338bdf91a6049a5ecd46716e30dac65c4a7b8236025a00cc013003202c253cd3791c3129d624f96c294cb056cb2c4a5fadaa55f2245c58309150d161a294aa943b14c4adc44ef8a6213ba278c53309e128662aa961e811f19f404749f585d2509a4f8c54126fd270605f9342936b14cca4b49038b5253123a9c2e91e25099e29982668c9f165490c43dd814e2eea19cc64d0f4105e629c84bb0152193a04bc161012e05e427d8abb2de248f20bcc09706720f744818153020a13ec3a9923311a602e40bc80a9013a497480c8be28ea7347c91e88d3017205e404e80a924ba342a27bc75309ed240e0b08903153e5bc48e0490386720f744da89c10a7a16fc46980b911be207c4819434939b1f047ba49c18a7a26d42df88d3017240645fc49b5897e12ec66d4903a03227021f8c54907e10f7619c816107ba2a0c6449233097e44a463e858b120631cc92e809d1399240e4698105295a2efa1eec33902c20f7448188df103e2a0c6448c5d00c650d2464c09f29e10fc63ef875327050f7625f84bb18ad0ce604b85b503161fa419c88d3247a0f742678e75136a0fc429e8aba87e348f42df84a913ea30b49b48d0487bb0ce446991c1247a025c27d8cce8673025c2da818b02c202e44f88339203253dc1ee958717610f761ee923d2382333a1eed4f72032054c3f488d711361a2c082853d07ba05e422484c5013a12445e88bb10a2a149c1f884bb00c60beca6187a887bb40640a981052cf205e219cc9f1012e058419c86550aa6232492e8e1b2b2e0f7484748c9919248f453d8c6d0a7a5992464c4cf0b6a062c3f488c914f202a425480b72011232605c8105119252245df48c98a7a235c9b788d524c2232416e93fe9193154c32a87e9263e1e8c293876f0e6a10d49ee8c088673058454181610b6a062c04b8339098a1fa462e84bb00c601d47da4339867223224f8c4fb012d26d62a484cf0caa0f64af08439086a01440994903a38216fc29e8a74919322b405c8a8318ba532c6394339895212ec62840978216025c46488d3247a348a04bc10b012e232446991c1225233649198a9a812f16d40c5809706b61a8c3f18338812f042c04b8903257a232446995d51945240e0858097225223244698ca3238248cc66c48c9821605843ec409782c2042c04b92bd0fb2234c91e95d5156d1f6605c8c8d0d9b40645fe409782da042c0b086cd22521f642da818b119216cc27085a70b0a15ac26282f302aa03fc4b08093012e007c1ff94b505921eec398829c919313842d3816325c91f6664687d90172234c8e08cde8fb353dc62046cd82c2042c68784a918aa234c05c8c8d0152054c0bc810515950f8e05480a717bd05860b088c926ea0f8c0b087b51192060c1c28b708d3f11243da8db70d461314a4786970fae137e30d935287c70584464818309be0f8c3668467069e1ed49ef855702b6169c34f87d9247a240c0938d0492070dbc61a47d9869e1ed446f8887103e53244818d0b13ce12fc126839705ba056c6db85a701b6148c0788097019a3adc3ec490386de30aa1f1c4df02c223240c1810b26ea0d3c3da815b0b4e16d41f1890325ca21e428d87f7276211b43ea49039206234c91e91c1024e3324a128d02824f02a4254898f0b7e15742ad84ff02fa531c0934903a9da343a26fc1610f6a23240c1815b0b4e042c65c84df0d3f4b9428d869f276122ce045883e8d3f0d3c3da85a70eaa11b43eb44df88ce0d3c3da93df09be234c91e8cae89bf329c45680b9095232dca0e8bca88cf03cc9bb43e386de0dc45d641619192042c1f1816108ce1b34621446789f629946924161821605841f188c90306119c27d858f0d3e237c2ab834701b603c418189610132024c04b84de8d3f48f4aca8d1e89bf207c5ce897b097e093400f80cd02221f62233ccb70d9a163c25f85bd267a234a1f1c099173d0f6e26f88de82c323240c1810b02c20f6c50e8a1f1a6e0f8c2338d108c9f0fcc45944679a6e155c65d8d4f05fa26d21f1c15b0b4e1124262948f26a6193c34f8723013209421edc8c90306042c1ed890314be056c2d38a1b1432343c1f184669207044c2c789030b1e32e44c7837117f9240e3b782fd04ca0b541b2898e87b723240c1815b0b4e042c48183db09f627c404c89ee93e348f49c349ef91a602e44f6cb6f29122d8a1edca1b1432310468783e307b64fb446949038b1e11cc4f6890309f602dc7fd49038b1e240c4c749ed997231041b7898e87b748f48df89ef13da340c29c83da82c323240c1815b0b4e16d43f9855702c2353c089876f05fa4fe450f8cbb136a27c468849b5822612a45ec8d250b1626d44c74bd99d1203cca1283cb028e338402f853907e62f64b174d4f89f634946218a65a47a234c05c94fc94bf0bf43b7811327f2155c0ad85a701322e3422484c5291e520c9a9864f0d3e1e9c30d925282c3) (q (ReplayFast.packedGroup 6 0x5a0e81581cf20a559fe0e6902aa1c7073c871534982a64d22b3ec2bb1099571e29e893a948f291cae39488aceb4d741c356738992546ab2cc60f0ec2594e2f2865c9f530f347d442678b22099a495c06102a624aa3ddd371292d143e1f9850e853f0b243dd8731053d593e90c80b68ac711a42b146d389221b4aa96c61129d5512e29682c32bc94b8601592e09eab0134098806c9c6703447194ab380760fac9528804852b1c2414a4a51806a54b23d0c5270f411de686d90cf0ef2426a447c88f01c91ace200806e81071ad435985a90f66020a42bc4ed005620de06888568bd3091ca25436397160bb4b2c8c6b2c9e2ccc1f28aa901e23d544f1809513c2594c67f8a51143233149d18585156633b429a815306d60d8c2d485e9106e1cd431f87d70d4a33e2b2ccf551666594c67f93af2cb13d5659996590216061467a47d58d4a1f525b4d5f31eaa2da28eed1dd23bd4c7e98f939a84c31ef413056538f7a594c67a82611665594eb298aa90f7a0614b39565385de594c599567380922ccab34c50d2dd524ee083893aaccb0d745c5565995520bbcb29c1050ef527d608389f4ac9f09045ed5519830a5462b25c54d098e1a54a8d56478a8e01d2ae6c7e306b25732b1dc0f30a96051ab17c2410729314e6298396ac4739dc3e08e909fbb1ec4a5e44fd8b521d7407f84fd06c23f7423787d0a8ff1cf4a3f53e9a7d20482b10c7e50b9d587e12380ca9e0f490c78356178aae0c0c0a3561188020f342589511216d470e25091c2a8fb14fc39e947cac1f56ec32d560da22a16f2b05d5f3198e1d7ab03c1031a2e0b740a255f9879a2a4aaf9c3712dc557b60c293a28cef03fc951444f8cee113aa16d36f2859576e3f88e10aba7054c49155cfa6fe1242ae5c55328850526a7a81489a97184c6a54d038336065c16845fd8bfa340a0cec19d21ca0724762419d833a07547624f65a2a6101c7b255bd8216001aadcc60d0d5d56de2cf83d908e156ce8fc914d045644ba998c10f01d24cc2a0dd41b0b75562e95383b6a8771904a1d49778306562a407c5910d12242439e880f1229252e4bb8049129556c61238b7e95bb0d9c1b68adcab5f583c88d55ab822248eaad4c469084a58541f4559397662b7c1ba8ba48c6749b4319559182260df275bc10f1d6d5636936847d089d492e32082f12495067e32d86590ede067aac5c11305fe4f049cc85172df954f6a9e935cab0746dc88281b9225d55f60878272a49b018429b924d1c3155ce07892c1053155a6a9883d284cf12c41e682668d3b1a74ac5555d8d8a546a23dc3f3094a02a423d5559827a04bc296554d826e00c4847554b84421b02989c599262555260f6801e9c5b0dec18093410ede0994979833f27061ea43ab815b0c5e38b2aa3c4b30b7954f63ef87b51ff64d9c14392e4a92b525449645d18fda1742a9cc7ed2b3504761ac811caa671a943ed8f06aa53061402453f18fba166c9f853158ede4c52a90c05b03614c760c1935f012a024498e416182c20f0aa8cc55128d54d7e078933186064cc2130c261009149f63ed93f0a4cb153c3ee934c8f4b1f4c3d187a50c56508242ec11100d24992092c10705d204923eac7b5069a1f52403c80710b9456eb5e864e9e27165c93e915a90ab1d5c30687a28ba71274afb8f1311a507960f281e70002000c2e985d510aa4bb2905d20b09fa4d7c237854729d5369e27184e50af615f46d344eb8c0e13aa54ac06100ca2a52a8ac6692d2d540e22a840507a51d1e95688dc89d713b497084eb0e8d379e15a81ae88371c5420d865e8f57146416087aa9bcb379c6f2852ca0c753f484e830b062e418aa80c11b01bd0ea630883a8a9fb0c2c1889064a9e719a40f554f1886651023d5c7ab036a0164296529ba5364bb2a3bc42b28ed089e113907d2bb63f5a113d4f1044e08dc82354f19f8e08847e14009801e002403854cb801e002403654c98db65a32a63c6d92d195316394872f0541530e1618224a95b04fc2198074a9571e7c216865ea92f0b84adb54778c221972a1ac54d0b914e6e2a0939aa17b155485e801f00d210da8a3c063228d509e3f695a29c1b14a428a8e0ca83b012caeb4f2d88a213a41e695111e594ffe3f095a2a7db0514a908140a7bf4ea4744861b01e6168c2a581850282456435b53dd81e6060caf640df81a2037a9dbc1bb039a448a9d8c01b001a026a9c3c61b29d54dfe2a9854f09b94de62258496978f091c1258bc6a6ef1b7c372922a908b08bc42253758a76581a9b4c929222b582c0645041a08244529a1c13900d94cf604581f8a63f140c2858410a62301942588020a5cb0d6c727c15b1c9d4b7629d85bea4ef150c177877ea4b3060c17c93cca4a7153c924c59d0b9148e6339866f06594866247849307fe02c2894d0ed21f6070c86f5115a05e40cc0ec903aa08341040e781cb2125410683c81d320dd3fee2d48f758f6a0d3c3ea4f0786be3c1a789c5ad0b1a54526e3d04115512e0625e8b809a9f12d4a8094889a17234c6364d058b3a061c2e64d03880e0f4a66cc3050aae044c924932b0ede50549c182872d820b5a4d2c9a505393326b698148823b1f8c08e4ca382b6024c04c927698ab054c1b5817c812f315404b8183238248f464b9425195d31ce089876f18e5315646980b918aa406404b8183179531560b080970306) (ReplayFast.packedGroup 6 0x11ec4e189e712de284c054815306d612ac1268736939f09341cb494b85c60e5a23dc94b1386279c23d853b095216fc46f88870e720dac4b7447b939e11ec4e38a08939f11ecb198a08938f0f1400683c7002a153426989c692c7001c4ed447b93aa11ec4f5494b84fe286a23dc94b142609fc50d896f1386252c13f831d13ce275429f847b13ce006c00a80b3129218fc0c280a91fa5256612683e488f74d1c41e881b020a054c1b584a500c602a423d969129be032c36f8a0a9297270c93189cf13ce0fcc13f800d003a006c00a89590fc2252c4b1930d1d1a0ccc4ef92752c55258e4ee8a170a0a258a986c96f0b6a001c02481851271252e2ce830909c616c42b5809902c6252a746d3d112dd25662ce85b10612003427180151c2201bc4ac8e8d2b36058c2b5495992b238444a4495984fe279c98682ef2656126c4ac532b9702255a4acc3f3078a018c49f8fab079a4a2c4ac530d87e627744b19275893624fa4e7d263138609fc4e785b512aa001c4e28e8d09a22744a8c8017126d498e4ea89eb93d6498c93a89e693130f146a18988a4eb14e4ab888d3115a49d494ac0ab1305498e4e1827f12f60d8c4ee497b813225ea842c7170e1a5b6a6a1c0ff2e3127ae4f5897593b602644ba49eb84fe279c228849b09aa27f400685e70bbe005432e80710c8a01947d649c780da10da495c54305e224aa4a7c547258925162a292c4927f054c082968a8d9f02ac4a243d78d5a3d3a1a8c53124c509fe4f383d704fe0d421c7d09d29fa42121a8c949141212a427d89f72af2234c05c896f060b054c367427f871e0d4c1c7827f127e03c40c18305061200742f882a504e6050414c829d1c1e4b043c88350927f0e3c0c18305061200742f8827f054a09cc2ab893f0a561e9c1a99573070e4c3249fc38f03064d7a1c7c38f138509fe1c7827f13850e6e4bb899084ff09fc4c887e9060a155c00685e7002a044c3b79587270601c40d896ad028d09fe1eb8a0904fe264418285ed0be2179c2ef81130ede559c16c427f860a155c4f385e7002a0d9413f839b074e24fc0898e670ede4e0c0d882d7050a350a49fc00d003a006c00a893e84ff0d944f3800d003a006c00a827f127f30fc2558c2d129d09fe18285e7002a044c733876f265606c416b827f0506350a438c3c5001a007400d801512b21684b15474383ae071489143d7871e1fac4e1438f87ae0e3cb718949252a287a1ebc38f12de5b8c4f383d70666054c1b5850512724e049e2893e87af0e3c4b789e71c224ccc3f38a12871f28244b789e7138e0f5c0a9836b0b6a0f1450f85a1071e5b9a1ebc77712de0f5c086838f13210f5e2c783330f5e0dac0a992fd107202e443892ff11a64d6c18c831b0f924cd491e85bd0e4e19a4300849d0e860f5c34749c7adc625220bcc4d31ce9049e4f3801b002a12a40548179024e02ccabc8fd1138e133c4f556e3adda5b8a9c0c54f0fce4e02b76c96f2d9f0bacb6756eb849a284ab71c96f268e02e446984fb2dc6282491e89f6adcf28244fb862313215b8e1b589e707120c2400d80150a9e287c3ee80b3269a02a41c08ffcadb70f141e485a708e13a362688e8ca7c7242439e891525fe4f8a1c7c38f1ccd5b662d88e9cadab14eca3f56cd8afa15dc2965115a22a16e2758c5731d615b261a18326ad870dac64456a5820a5b22b43c6a12d4952762cd85c8a80f233442f53ff8ede1fda9e7c5fb080e4b829cac1fb1c112b5e9c888d686ab1f7c1aa8ad6a7232314674531f8a6618fc9c852878b3a173a51ecf211e4a0c44794489786ae28f223bc3f3079a110c549889708ed2936030806514990696a0381a49c030bfcb434ad786020efa569d12f109a47e2567c2e726e92046083881094771da45cf450f8a1e061c56c850f263e06145bf8b6f14760b84a2c4a3b85be043466a8a3a9023018c2a082e10d5350b4094450f97424c7c2878b6f15b21544a0c938b16fe4c1441a8b9f173a1da4171824d272a4a1c354450f97424c7c524883508024c142cd854100c64f3c56b8acf020e5194a4e876910225b0c3f093ff1c0237f42878ad2a79f5b54b66859b27fe02dc9e756cd906a4c14b6656d5a60a20d43f096cd973e2dbc524956b17394c7e5d0931f0b6a2d8cb668b7f2716061c5248ad9106a555c0038b7d1716054c1bb953903022e72b66d31f15b252be5b194af1dba2922a57c5b5000e2e2c1c48b632a32061470884d109860904a578b8ca63f49945cf483380c618fc25e93951236247444e8833263d5b2e0dc91669fbb161c23294ba8e9b1d347ee551d8b8e45ea17cc2f92a3933262a887ed1a090b56132934105aa1dcc66453038a9e4c0ab37d6332bb520d65c396cb0a9a20d42ce95992b92172c5c68b7f049a1b54a57cb632cde0954a57907cad97538c5ce4835970e2b64a1e8b8b0b6a1fac0038b9e867f0bcc19f8834a95f1aec5ce537d8a824df25c0c0a9094a0fcc08294af2735060608280a717020602b64c54100c6537ab61cad515ae18fc56849798c3625e2b5bc76f0a595ac621884dcad5f020490c55898b4a5622b56c113050e0b5a685d05303a640aa0bcc0a902f253b468556a98eda19243d456a39ed23d440db8f409703331c5c056a186f60eea6a7c58d1a9d17f601385fcacef005400e81192ced5a5e89381cf222d5a1e078835312c1))) (q (ReplayFast.packedGroup 6 0x230629a93d68d3f3a3c34f48858a7a4dca438c0ab2d89219e29e8c208d930d2446046b1a90602ba2e9c53d2809167e07f97228b33420484d81bf20b5133e26787e92631157e25a936889a3205440d80b911b231b21cac24d02f60e542818866899b054c2c78333185d129e126855f072e157444293512b2912762d385a3100911ee25884bd0d1d086610c8079042d0f0e47588ef255a4a6410b800125d90e6e87d81c921bd0d6e2cf92d2868b54bc8ce434386860d1487981c322190d160de81b723110d0e89a911d039e439219fc33f068649440ec81d71ead0d0e19f8f51222e076c893433f867e0d0c0e081c31f150d0e19f8f690392459a19fc1bf038e07147b8431d867e0c7489481bf038e43d219fc33f2d2e072c0e9911e867f437c86e81d921cd0c760db81bd2d950aaeafd8abd096e2a8a10fd625043e1b6c36f90c8843f41ec36b90788437436486386d921a9079e58d8b150e7a2c620dac21b0cd60c440f3412786b62802057c0af036902ee39e877c815f02ec253896f015e279c00d801505560d1409380b31412169c29d821f2b8a036418e947f067e578c49e433fa8d2235c9b785a7043e571406c853b28fe1ddc2f885df28f20d0c489812505ba26249c9837b077642143f7431d8a761ddc4a080a909520c747e88fdb13a2133c3f74127894e25bc05783c3043e578c05d85f1015e1ddc2ef876112de0f0c10f89e700360054059839b12de0d1400a801b016602ec2f880af0eee177c3b083c3043e14ec25389e7078a0cfc093957111ae4dbc23d89f31282263405496df09da3f3a23dc0af068a02ec155896f0786129c2f887770bbe1d8410f833f093a279a1e1c2ab12de258c0574345868a129c15580bb12de02bc4f387770bbe4f740c18343001a006cb0980f105fe162404d92cf0402579c1b2898f12c50d16253818307850aae253887f12de02bc2da800712de02bc3bb84a70be2179c05d85df128a1d840c3859d067e1dd42d896770a9a14bcae280d913ce0aac49c89c5063b1294a7342ab8eee17c42f385df128a1d840c3859d067e1dd42d89677078a0f242f6953901321ac423885c1063a436a0dac0bb12de02bc3bb89e70be2006c2ef8015036a0aac4dd89b3128a1d844d7873d000e02cc4d680a920221fc42689519200e271c25289a8855706d44b780af0556001c4ba42ab817625bc057952912de02bc1768949020a33544c141b5815e1ddc05d85b512de279c00d8015021602cc05487f31fb502ee253896f015e279c00d8015017611ec0da834513663a7408580b305550d163f18345099a25ccade8e031d3913363f186a51ff50d362cd87b5069a231a23dc38908f6129a05dc5ed0bce1b2405d84a713ce3a747578df8836b5b6425340bb836a1ef42538a090b6202ea0dac96f021602ba0bcc54d1a0905de70a82931dbd049e4ef89871272554c4eb40af92de02bc4e18a1b0fd605da057c127134e286c0bb85b1015e399c4f385ed0036177c00a81790daa02ccb6c80a90956287c0da89e30d5e1a24801900d0b8e3f520dac949001a00542cc81b5099a275403780631e12171c78b41b5878a0f242f685df08e2026435841798b62399c4a48a1302f227541758b80815f02bc4c840bb9d3a287a057c98313ce02bc1b78389002a179c0da801b01760e140d38fde82ef05dc504453983b2074c79f417792f6286c4f38a0b0ba6287c4b7858f0952278c4c18871185a0de44c8958713aa14e4498817724fd21c625489c306e230b22e9ca0b002a006c05985b5024e279c1e283c710e213542a986550876017c94a85d312ae254a2e9c7db078a16842e989578fb636ac74e45d38952266cabc88d311be315c40f86b9019608ec2e9897090e30f142d084a91cea21c40548fff1b363a744cc899b079a2652438c7bd078a255c4a9887112aa0f347738e9c941716d426c8015003602cc4f385ed0bce1b2494a84a91d5e401249fc553087524de03195f8925709041b693448ad74cbc5ec44a7824e269a23dc5231d3909fe030961e824f09fc0938a1a86b71cf44f441f79f863f141158fd6824f11ec13f830913ce17c427185e70bbe25bc09384a703ee0d6c2d8859d138e061c4a287ed2a72173c3b084990ad605949d8824f112e0ef416e865d06ca24ac49f893713d70414926493f87e619144f58941127e277a4f5c73d219924ae49e80a9125507de0fb84a7024e25bc23d87e3000e0d6c0068015138e061ca9c806f138a476c49c45d38d4a1c6a1adca0903ef129c4b7847b13ce27ac3f185a9021614ec0a98dfd03ee573404c87ad0ba6278a0fbc35b214e054c18485ed003607dc835830d2c7d27ae4b7812713ce287ca3488d314162522253ca1313ce27ac4b781271292129c96e88d3141702e418249eb941209fc4a285f10bbe282c3b089eb13ef27dc39e8a1e863b25140c3859d078a003400a90bf2b320c7486780731e722a54203873d13a1282e23d87e508f6061c13f859d2b320c748678a130c7e27524f5c47b030e279c2f685e70d923abc86b4127824e25bc23d89e70bda006c2f3801501661b2405481831d5e3f5a1cdc0a91fb1049e23d8cc9141225bc36a83c51d12054c23d89e70a7649fc093836506ea0e6a093c9e7095253b44699579024e275a24ec991141225244f189f70ed20ba424e873d23792776003836288f7) (q (ReplayFast.packedGroup 6 0x6542be84e10a3e15b428887d71572051c4868b431b06029c5f5484b807a391c27081d903ae271c72e428d9c9a047c6a4811b04ea381c01c803d1c8e01b4027828c871b39a413a8e071ca21f0449c8e60854f39446d9838910123934725838d054e0c2c96888e0901309d4703857d0ada09dc1488e4b1cd224e43eb8e5104ea381c49c8e610f822e84238c4e110ae396404c91d4871b374465f8e54851b06fc711403d84ea381c10382751c0e4b041468e69071a09d4703803d1a920a3c9618e4d0c26077472e438d84ea381c1c692b11cb90e366d982751c0e4a7472c84ed051a3524270851b0a2218f4203843b17050a3613a8e07040e0a3472682751c0e382470785d91cba071cb698e22851b09d470382911cd20a3c6d9828d1c124a7430c828904ee39647308e511c961f0442b428d84ea081c70342759ba209d472e828d071a06f4711438d871a30b4726813900ea0ebc13a851b0a22354c01a843504ae134c0c5428d84ea39740e78e46851700d463a4275871a30b472684e12c6a3964016860b142636cc13a828d1cd213b49768849112220244a9840100ea046c0724275871a30b472682751cb610c4145807484eb09d472384710182360a238c38d005e30b4726828b211d09d613a838d09c258d472c802d0c164bb4425880d1092224406c8c2d1c9a11c4025857f0ada00bc9a1817488e3126472c857b0a3615b4248820d1cc211c422a83d3298e100473286fd10f133062008074871b35241c68e5b198202fc6c14cc19a92341410581bb1c450e366608e47185a39341c68d051982391c38a82569a0b39740ea8d48998307346a444e38c52138a13accc104a209d2663c2bb2d8d330613a8c2d1c9a0e361d78dd0851704e46e84275985a3934723838d04ea0a3473442759c8e18241c68c2d1c9a09d414581cf036e07347258db31cba388c6a487270052034411292ed054a516a1c6c38d039e39721c6c38d036e388a1c6ce51185a39340e68d49044a0aec72a838d05e62dfa271c4e509c61834aa74cbf874e39b2636c0bd0182352472d8c2f805e013c6d04c2d985a07446a44c2d8372388cb69862f03a63972610c717091d2a5637e82569427059c6e849c7ac6a3522486c02f09c6139c040890c90f3135c65e8e5a8bff36d408f8d4c88ff1444a93417183460a6a0b5cc571941015e23f8057016e0e8c0b5817107061fdc3f9815b0b4b0d3c2d24171816e112402b83a30986271c38096ae82d70e8c0b5938104ad05ae1d183830746062c4d7816b05fa044c61080570bfe0e8c0ad80b702e221e44e3c09904a911fe1d1838500ae02dc509847f0b8e271c3808a950b025aba54ac15b068e5aec1d18a94941717642ed86ca88ff015c1d1818b08fe1fcc2ab82fd18d911feb5d83a31426056c3da834f152905c602b83a30b3a16a43fa83a302e215cc2b8856f00ae02dc38b87012432022c505416b87460e1209eccc72add023625d84bf1981015e1d18385011a02dc1d180570996095a09ac4e12e59015e02b83a30316023405b84830b660afc09a92df2ab215b409e40578746023402b818b02260e0c0ad80b708fe16cc0b585870a2230ba02bc0b7011a11fc1d1857104a2095c26584c9031603c402b4a1387460e0a4f3c015003602c24d8c5311a9d137e29993b4857b4eb45ec416b84ca05aa159c2bd057e5b3209ec3a3016e0234265818b099211fc128805787460e14089838302b602dc2d9965b00ae051c28885171842161a02bc3a3070a044c1c182b3057e04f402b408d8746023458e83a309be062c2ce85c90a9a023411d8365013a2a4464b8697820a018c0bf80c51079137e1d1808d163a0e8c1c183852772061404683a3016e279c1c18385282a32e408589b10d62137cade8c9a89bf056c22485a701320954a4784df0d2d20fe25b84bf197d02361d180b707060e145098c2d031616742e485150a2e146413282d7107e0234b2a848e98430c7c6104c2d87460e141c1826507460e145098c2d18db044c617c0f1185d315e1b18cfc985f11840a34c2d8226145c610c2d715bb020441f416b82b6044c2b8817102d60cbc0458987107e3c0c0a34a1387460e141c182b3057a0afc509818b027a094402bc34b0132056cb5d808114d602c419780572d99284e2ce85c90a9a0e8c0c292531f660b74b5d823b06ca0944847809907d22b741b18a13072e56f44408a39163323149b7940a95bb2b2c67e8cdf1a46019c1e68abd89623e9a509cbd1153e1a1459449e7816e0e8c4e387150dfa279cb5d8a130b02160c1c18347152b29ac7024a13938e1c5437e96af016d282e702838293cf1124b5749d7992a0f3465649c78746095a4d7c76f07090c86191832093371dc49714249814e09224ccc0631f552656057899189961674a4948b98e7a22e24c7c01b002a02c4131498d9d8602ba4bfd6eb136e09144bf41f383e64bb24c4c7092ac913ae01584ea8f5714ac3d548c194be564a34fc4af118116962d2869e921715044854871848a21c2092c5430249261e0458aae912f061c44b48578c0e215a4bac5451e2525ce301950292e30dbc56e4963a94a5b721a8c58d06a1255e225955c92a7181c970493d83063832358c3c90d6101263de804884c7098c057448b8af6122a49cc2111cbd24c629f94329227041cb9b48c79a064a7a333c3470ccd) (ReplayFast.packedGroup 6 0x1a7e80c8b62874f3f541d344f18d3e13c28d6d68107753f567ea83a12e5d0e9e84591b7074e46b2976c34106f60eda972c0a72cf14b8e72e91de9a4f349c1228bf0a5c3190c79852df889256da7eacfd523bd4b4e1d883af214d4b46a54937c966f132459b972aa597093c3f483b8a1f702ac87d52c9a5b63fb2782c24f1e0922ae5ac8b53166622ac594529f988e2d3294dc1b722090b8e3b482e30f054a5632e871c939f0b8c4e74d65849a09045fc477f9aca1dfa266c36b099949d6313954aa48b15ec93a435f9cc24bba0b8c35f02e135b62fc8d6c9b671b7492247ab8a3e1eaa4b9c7b71b65255e013897281ef152c07b45638076158a2bac4c912ad122e2ba848a810702440414e4f868e393a942c4e92c213cb62008f2ca28f10048a34931897a24c293fc0352b513ade2928eb6a4eb15bcac652638f6a4b92922c2312489067602f819ca4a3126ca3e524d894a5a923b9c773166d459e1208bbea26b500456c49258f6e2492894ca8306d628e2893cbff06d2323a59bc5270ee252da574c3e315d202ac59b511f9a6612f466f4e578b661dcc72b4483890614b287dc44321f5445e66e95e119f53f161e383c91f8905ee1b5817aa21b018479344a786de129a87dc49b2935297e580836d15d90d6e1c08a5f23bd03de07b835a825301841758128a1eb4c9449450e78ede0bdc3d34a3f89c228fc95550d7a7d64f9a841c4ad25911a76344908288ef14cc24d84768693435c14d41ef83de07b42fa801f0ee65a9a0b8c75b02e10b6631c82d8834b1f6c3aa95330692099434e81a4983f12d42548c1e9c37195470d50e58caa154c70d46a78ede044c35350df8c720b5a65fc7b50ed609b465f50dda27e171c89e50d7a7f60a6231cc52d0c6e5482308c6110cb5057e0af811304ca036c16b801f2da607b431c96cd065d0f3e08b8d6702be0f3a84ec02d14252c961e68b24a10b04e48534479815611e2841c4b30dd92e0e121868917050d363de834d0a1d418e120854305de0db41cb888120bf4dbc49d501fa02a407c2e3901ca0231904a74850d2d09403639a9470a00f1424a6e487b86b221ea63bc64118ed4016b7b84d8865716042c1832aa00715bc2c087d285ab0bfc1bd82d49fff5aeca6643b5876a45dc1d191de876b0e9c1da49cf8a76273a7efd563262d3f6625f94b09faf0da4b1746a78aae0bf43d381472d820b621edc3db2b29133e35384ce9fab0ecc84e43b5876a45ba7e7c6130c3a1e9a7e2c497015d3f0e3ff885929e53d5ea74850d28c52dae17987df0eaa44845b54f53a2ee0ecc8384b6b85e61f7c3b7934d16d61d547a787a305b2154c42a938e9e7f060c85349cfa62e4c8c4e743db849a0f6a789c15326b13c0e2cd96209dcf06f47a84ec39a221aec5ff4eaf830e54e274ecf9d220a07548f84e8f8a7a506a746c573065d39d63b493749cdb1ca43ba4e698bba594a733c5150a2e18ea732c7b5065d39861e383c9091e02ba3d0c5150f41397e18094ce89bf164426f4e5da8622d3272dc5812c725082630cc6121011cce16782c50e66556a72cc53b0b7139565ab837717f93946add865c9177176445d4e4d82b60cb20bec37702f9342e7268d0b209539367269093037240ea726c1bd038e40ca725c145021e58f22b5c4bf0ad5391e25f953f24650b56979811305a9388e25f86f09c2f18dcb694a65853258f40ba801114c938362f292849b2b056c616c7b51b290e3e1c79063185a0c3482f4e078aaa2174073814482fb029c0a9817d265e4b726e8c20d1ff5370e08893c89b6709b43994af195e207440eb90f495e3459c0e690fa8b9f172c2e7854f0fe12a762c7864f0966545a157ce3303920aba489c8d312512306918810529091a7e54e869e824b4dbc48980d9024913ce36c86e120f50dce52f88c109e60dcc1bc8b0289e713cc5784dab85da0bac16f8a6c9b3716a4a454d838aae0c0ca14440d8a82226c9b794d1081935b636b968c9a93352406080c31e11352679180bf1f8d351e35b83b31f6535065e883711651341666580a9165132fe3a4873284df09bc39945498a9214b263ac6130cb131b696595bf0a6214dc55f4c2da0c6420a18bd1df23460c5c8a64b7596ea3d4a033c067289126e60a989b897d7002c0384b83ad7a1f225bad12b03aa4382509c60525361a3a4e3c6052c86222243ccd4716f9037615187cf01b9215e21294988bc7178c96d484b9b863bfc2768ee88cc310c433048099012073c0e68d6c901335040ed8e1688e31f0477c438d858a5182153c5c70ff10a3630492ec84eb21644318e32841f1f046ae403d84ea381c14682a7007a083c707428980664d0a01ec28d007a391c72e82751c0e0a240ec8e4c854f0a3413a8e07054e0a2472642a79a9200f40eb8e46851b284c728803d1c8e09d4703857f0afa13846d982a7051a0e441998e4d04ee0a441978e690f823984108827d16ea13b472c428d854e1ef414682751c0e394401e8e4709ca138449c8e610f822dfc7348e6d03460a443b08e4d0f2211c2153c2a7071a3932238c1d91cb90e3601e8e4704ea381c0ca81d9037e075c72e8e231a9224346368d82854f36cc15382751c0e09dc725857d052239a42b687d7174209d42388e06854f09d449c8e06851b09d470389391b6609d470382a7050a39a44048e4d071a0a344258e5909da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x262414a85a904590a26b0d95f4845b4aa40b190a680e7002401c821122ee3e7404d8081074d002688283b51f3900161168005005e01cc14482072582026c94e91fb0012532c8f38401023603c481384ed12a600ac4474289805e47dc76a8ed7220a0a248f881d3037a46dc89786bd9eaa51cc027813f05ea5792144c5b5220a0a248f686052c52479c01684550d7a1004ab446bdac52479c22a802f14d64534334808d2cb61b5437e8ff90d1e35cc8fc4289805e3b5476b828923e2074c0de86bc8bb30b0c29642898e2a5ac2039c00523ee08b42da917700e617648f6882923e2070c0ec912f236e013c14490a690531b9c01796291c1e479c100860308aa4534334868f11d623bc95692a104323fe4b2d908f080203c43d5c3d30056409a2ecc02f1daa3b5c9f2914d0bb247c40e181d90d7b44bc8db804f083b3d54038841d085e512a2ecc66908620e6426e84d52cb6013c36a86fb08e63fe489791f90432501c93a4073a2ee001476a8ed7220a072c0e781b7236e47c4897804f044a530c16094f1005e0bd40394399805e3682071c0c11ff1023625a808c804f5bec89740059f3a0e6401c80e3040e4acc8f881c903ba4b0494e92c3225e46dc8fd91e70bb24a9c13b828f0782009c96d914d2346409c7fc819100f203449e780450009038e1cc8f9d22ee076c0eb91f1236e184c14782770522409c8d191fb1566008c06891e709da038c03288291126254a1cccf9d045a44141cc83b5839a45da1ccd1f70b6a0e641da91ec884f188435e43b5a20a3e7476a8ed71d3a06ec0e88715225e46dc26c84dd0c5e52ac3d583f7076a14b21ccd1051f3a3b5476b84990732479c01d8e9d03760744a968427082e44bc8db965f0c5e1eac16583b5858646a21ccd1050c0a3e74012953112ad09a67fc826903650d6e96d8ff884c718a4a1b42518c2e53aa116c22d1c22167413193a700ea3e741ad83b5264609421adc22d1c2216741ad8263274e01d47ce8399076b45dc76a8ed7039a07040eb81db220a44bc8db91f11c7a18bc30982c1058619742a78638874f02f47fc43999c2216749d3807503fa081c7ce91051d3a06ec0e8912f236e38f4712933684c7098c1299177264656c2131c39922ee38446b2826300ea3e740ed81c103ae47c489791b70cbe0bdc71e42638b3a05e47f782628733384412b87eb02f201d432f82071d390bee06191ec84c702dc5898ff884732f9452f423388021352116c35b045a08e48bb8ed51dae08cc979826305f60e1408983b51636090446d42fb95ce090458b423384720e64119837b07720bec634423384720e648538183074e477c1198c2306f2236e5ea800717e10e9e11c8399214e060c1b283a7120608ce46d86550aa608cc7fc96bb016e423cacb490398460b945ca4399a2ee08fc57342398472098c85380571ff22d340538b4d04724bcc131839902263b5476b8bd5000e2fc41dac9af05fa155c13290de87330e1413142398476429c0c183af07460ed446d91b7172208e41cc958718d228c41788b4887330e641bc8c3c87330e64518423993062b4c52a82e5175508b61ad822d047245dc5f78cb1048a2f12131d1df253e32d211cc257045b429c0c1822d22ee4914693917711b6154c1198ff92d76423c7ce823907720bec0e08e31225d08e61b2837b074e38c43a14233a2ee08e48ef83b905f608ca11cced51dae0d941bd83a7235206fc897422da14e060c1d791b7045a5aec8478f9d038a0774897820b23e108b685383a317220ebc11d83b512063fe4131823315a608b411c914d23f207ec9864ad395ce2f540038e2d17e108ce5fa823904662b4a481ced51dae240c5c44f3f8eae201246dc8db00ea01847ce4bc1805e423a46dc07511b63e7254bcd090d762fd21adc35b152e4b442ce8e11274e01d47ce806100ea3e740328a9e945301840328a2896272c4c0538bc096272c4c0558ade98d333d40038d2c9847308c0038c389637326c0038cb2952f0d6c58d87eb1cba477c1c3958705f646dc8538183152e0ed258dd323169a429c9928d2c952f01d40eb8f9c91b7019454b439980c23e7457d8ae72d8e236a1adcb1b1e7e3f54979839906b64cd4932838118d2477a99acb1d06b749941ad43999e7e3f541cc9335268a4d646998105049a32340bdc15302f54d665659345800e315a99accb92023001c6504399963a2d4c5ab8a3905de09341cc8881168323149b79010964b2cbc5928b40950f2a1c0038a8c972b2e545514a57949e001c52b532b96662d141e68b28a64b56f467a4d27a64a001c693532599de09145ea5245968e09145734f3f9c223cfc9684b898d6a2e248fb4a2b945628bc1e68a28915722ac5a24b1b9faa429c12b9177163647dc9929245224d2c6e58d9325224f2d4cb618cb696370e0c8ef932b2666449c58d53338d122cca995d28f0d12449c65d528fa51e3282992c38323bd3f567ea9323830e429a922c6b51daa3b5c048816f02c64aac8e6860d0b0e47c436f86e923f249148f64fd5a5a2429c7ea9177049634a298cc1531dc10fbe04783eea61b46dc882958303a25a6c7ce4fd584763f525c4cb8917414bce0c590a6a5c72a8c5188b95800e2afa5c4cb950d122e22968c38325c522ae4558b569893018c2a0889b26de4b42622cc4518921cf462552ef838243aa7eace5d0769) (q (ReplayFast.packedGroup 6 0x3f1a4bac5b11c2a25d420c82ca9fc728e40038aa89833046c47282e518313c56ae480b69c5b38b465c480b9e4641e40ea902e84ab0d4c12a8e988b5b16b44054b9b85d644325bcc2fd26112b5656a8b9b27a22de212ace9d0f7a0e2478a87f106ba3c547f18255030a3fe2841c36915d909561ae825529de40461ae8a489ff329241ae8331049a3fe40bd8ad89ff30d741a38b7c9feb0934635817b1665095641a8389049a018c12a4fe39e2a3f561ae8b9c9f973164af08c7886970d2c541912922b512ae25594669f332d5c0bd8c8c84ab09547914f97849a05ea47fc8ff0de13e565a8800719ed3d0e5538007146d05ee082817a9e2b0d7476987ed16fd3b4e76987e71e230d745cf4f0d9e4641d420390789e170d745d04ed39da60d74287804915b13b5e2ca8cec9da7171ca8c835d1492536456c4e9d86ba143a74cc35d16fd2a160328a849c5b404458e4a87950e289a6d0c371249d349e69384949ae735cc78a4c93992612c464e4d739e1a06f47854d27892614542b785ca953701840328a9a99cb100432e42538412094a651c58d2105243e4878ca29963024493381672bb9176616085d8994b128425a8ca4978f08145e34ca3a3d23e5c20391e097df003caa04be58b523a625e3c08527652f1632a8070972b039ca834b89896e33d2331c613033e38f2071c0e30cc63daa0cfc62f2d7e016c0cf4b75a80e36ca331c66322e109a613490709637100426e4b13809a48ea575d4ad15a73d54add4a558f1e1e7c7aa9441074d26be0328c94833f01640cf44db89b64efc26e48db8aa601d241fc4bd107d1eae3d588db236206e4880498980aa575a487c90f23c610247ca490f880610147cc490385ee1e8a46dc7ab038e06f487c482996ea20a40de81c91e85224e1248aea911f1dbc15d87a8905344047cc81bb2255152627085488f5744ac87081d322491afe0538a288cc702fc7f14625827604b42964611847e2f1a2fec6131001175e27d91d48b4f4a844a944858c52184c32e446dacda19e404786d281c7038c7cb80c11e2109a61348fca88d7059c9fb441d8066354a1f5cd6705ad0ed6465822b0d8105e6708817900e90e9e03880750aae56aa1bfd45706b74cbc91842fb9da63b1c2768dba84d302f47944263809e00bc20e42218272428a08fc40107d5038e06180bd1fe903860b781630b0d020e08f80de801300bc7aa4005800a020c004820d0dee094a002c083001200148fb80e323e217e42288269229a06443348221220a081c960929d23f6479c1e082631f3a5a6c897862501c1098e94e91e7039207742fe912f236e222cb3e828f04ee23d481391a3062e38ca110c1d51f3a5a6c13140e381060024071912f0c521bf48fb92b3220a09a48a6866903763e742308ff90cc6216417d802d044108b6a56822c85f7479c215861084d319e40a540e3810618a400486fd1daa3b5c42681b100b60164505819e8107020c49c910501c647c4131808303aa3e7400281d3236e013c0cb846d005e51cc7309343026e541a071c0e301060024384825284434a64a7040e38106083400440e1838e46dc147827701c6409a041d1f923ee1994004800508a2020c8f886210dae35b447588ef255a232c950822104d23e7417d912f01c24534ad981b30d823fe4239941c81c34e5430e861f23f6479c0e380e1236e0a3c81342fb80663b5476b92a7009e45340d98ff925b6423c03896c70226155431b4269844247e400284511ada23bc95085fd23ce0024103929c844347e400284511ada23ac956910503aa3e74110914d03663fe402595d7271a596a110d1050442098e0de912e844344140ea8f9d0012243c0a5c1fd2af5020e00492b30105038e8d180e10e4e175a041d1f723f2002400280831f3a4414302866508a23b5476b80e3229a052c1108ff90366217cac1880d295a531c34791ed0daa08b62188399241201d43c795aa84431814025965b0732100421591ed23ce07c6a63802d06fe0f4a0a5c20b185e3fe48f681b319ca531a071ced51dae07f404285a70295020e88291f90106453407180250c0a082c13440838106038e0dd912e8107021400481fd000a07c471e81d1236e0aec15a8ca28013002449c822c8013020c8f891770012098c1109177001208b400280e30102012c0198071271a02ca110c083045a002400291f108a211a4110917704c75a6c0e1912e8443479c8fb91f122ee47e4131912f0442188433286e51ada23ac46586be84c700cc8fb9177009e01c403684010bf235b40ec88ef236e4a8409b87aa8107002411680831c1d009e2188026845b44148bb826304590a56200807084c745dc882829504c5038e07191ec852b5b040044263836e44ba004c0091f3a45dc17d846d000900267ce917705f600247ce9177000a098c0ed91f084c745dc8fb826323f21bec314846b1daa3b5c05e90a71ff212140b1927284c711a48f3860308a2532447588ef255a4a840e085fd225e47c431792b10402453410c835a81070264002407388464aea013c6fb04c50016002802712724412013ced71daa009c1068073005e026c04191f103a6532c84291b681071c243068082804f24e4039910522ee08b40178ed51dae009c20f8433039606dc8db912f29863d542964027805e06dc013422d839e47c2039c9391d3a01cc1068ed51dae) (ReplayFast.packedGroup 6 0x46c5f6923b16892ade8d78b5f030e02643f585b510fe578c55b8ced000e28ba8d7c2f3235e0d045af859d030e056c0ba80d90fd60b749268b572b862c02926c11b249a2ff4927c061247549360828593273946be17991ae9fc73f8c56551af86822d7c2ce818702b605d406c87eb05ba21fc27491af14e149162a6965ea47708fc0538f2317823f1a7aed1fb1e9a06dc7ae51fb9eee4edc87b51f98c821a2425b940896bf2d7c04c830123db31a45a651e9969633cc0038d2aa3cf530451c51e3adc233da8efcc432dc233fa8eec10523612d7e1798b5ea36316348f14b5fa3622d7c5ac90078132401a2e9d6d70ba5401e29e90070b1a33fa8d8cb5f05fe2b325afc30116bd456eb8b8aa896bf456c8d882dd23be310429e91bf11ae4dbc462858f23ba042c41794e901fe2bcc5af8d16a3c712d475551df8b1e0b74af191dd07662bf28eec58f28d2235c462936f00c253a4772850d12122be28d8d1b122b547468df91b791ae4dbcae351b181320b748d896e1166546c62c783b2a2b3163c93c9158a35f2aecae18acaa2b70bfc16e8a5b14e22b2c51c95ad148d4566674895f154945365a98a391ca62c0239dc80b039e073479843b380c23b921d7c73b07660ebc8ca473b8e76433a8a3cb01000e309a892cd4f17f9448637f96632c8a5a6288ac6132ab543e66998c411fb22ff2842d085076d42ee7ec8ac6a10b0d944914f079e523cdc3e08f329dcb14f408288132ba939c661288c3175d360e56589b918812fae1b08ee486ab00445f5401d9ce21d546c1876b1d3a1db48908bcf053a585c1398e0f003a3c1a129c7551e9e0c04151825306a940461a092ca8dd71cd43e086eb0f4d401ea8485ba882312fc125841089731da498f441180ca190c25c963708213fd612594869fbb0d84132837b05e64d045d5958b069102ee32080ba9fab1d5c1514f998c7a50527cbc4a9015608fc88a4bcf8336065414d45b78f16510225cc5b70972190c5e7487b8fc621ea6a5c65f0aaa352a724c361052e39227a9c6d72319391e030824b1c8d312625d8c489e870c1c14e4f1186c2176c0d186a11d493c2e06c96e4855f218c1574ed794fe571c6074ed3a5a63d4a74ec36123a13a661b0963c90af456442b4c3786c230da72fc0172d29392e00b91ae9c0b0d84a2e4c1985d630620d2c2f70349316e1b093d4878718141e14bbd8fbe397a5d5c361266d2e161b094c488df005c99442a186c20a8214ec36105390a8e1b082a285370d8414d429986c20a62128c46f04a125861b0896083df06640f74b838b2a2e0a532d4bf14c91cce3998e3c824b0d840924b739406392a56ac3611c092b461b096f886930d841a440dd86c203724d2c4512509095612a89a4959f046c8a34aad86c2513247bc255259d22d600b91dc90df005cb4f4853802e5a723e4c2451c451cee1d8907886c30d8412a435d881a235a035c55500d5095612a8f0a868f322c0858b0e84ab005c12a88f686370984646431982264c5212ac34704aa0d745be4255863209541ae88b486330954198835d09f62b645c9823586d613340a987af0b1e14c491e862310a6234c46a873b017221bc97f92fd18aa0c6c18c87c9021208d410c487990f22d8a542c4a91931128e5ab8b291602128c3b48645159d24b631a872089472ca42518b3a91ef0d745cc48b595b209845cf489985e24f82440c36706d22eaa429c58f10a51d2e3a594bc90a752543e3472390a6247a0efc2e711321914032891b10a2077a283c0b929122ef2282c1d9037e414a14fc007155903d60308a8480d70bd408980f500d6051a00bc29f0fd6005a1a5d525265a1e8a04dd32d25121c8a00bc361002d020e0118082802f220400b8505013638441988507159a2b1c126834b1491141e04d8e111521141604d829f24a6132c7088a91159a2ac451c85050a0d220600b809b053e494c198835d068e22045bf8b9d15b23e5c5be488196fe132c5d08b8d15b214145be4833837a3d721a9c76f184d005e00b9664853f0d4c14f8e988b9f018c47b429f853e3c42261c54100c612c4a28429f8b6a005c9a2835d15b1005e04d8e11002d05b63b7811305fa0b5a00bc35320223a6400b816d0136494c26186d506ba0d1c14f4017802e05b419885cf049a0d1c7cc45cf80c6150417785ce802f026c92b833106c20d741a3801706ba026c92b8ad0905b2e0499f924c802f20b45c2801716e520b666e93d118b505b60b693811fa905b60b6833106ba0d1c56a8cb682db026c0b6959a8d6b018c7b745cf897a20b4419863f200e2202164c5931dad026e04d825586a63a620b2d3f92d120faa080cf431591026e7698361068e0404a8c809b125a0d841a38ed30202026c05780f102c90406198825506a63b4c1b0835d068e1fc474e816d0b3a173c27d88b5053e130c26386b529320b2408090bb079a2e1a45acd1f18fa2aec7cb8b4485932aa47fa8cf8853f0cc456c8b7d02a60dac5c693c51739026e1a985b104aa16742a881850fe24c4c1ae935f01e20c0c28f85290a5600bc04d94bb010222d433a82c9053e383c3d3492d89ae10040c2892c82cb0d741a987f1030a546412a935f26620c0c28f804d02ca16742d8802f1fba52840ca85ef053d24b61ae883480f7150c177807b27c624b4286954495172a2c3f38a8c85cb0b9460a4ff9814e))) (q (ReplayFast.packedGroup 6 0xb741c48b5702ba257c596415d875e28e2080c09905fe02ec080818723924e5c78187e50a9a52ac0bc83570176408455b815d077a018466d8cf91e5a347a1decaa5156a2a6403286451f5105763208dd91b8e4d5454f410185fe081404c810118d2026416e838902ba2b2c8ee8cfc82bb0574179c95f19f1057629d8153097e092c3208851262e05f428687670eca234c46c877d017224044a38943155254dca1d86c31c45040616e83890762040464287fb14fd040608088510a1a1df454140bb860202ec69b80bb16b20bcc05d82ff013205741d9c00719fd05768ef8acc817702ec0c3818305ba02641de83b3146a2cbc5a482f302b90ece696858f0766479a1dec18703060ef45a682dd05e620ba1dec10b18d10576ad391b081770d5c05d824f01320bcc17f815d077a2d5c6c18d2d0ba21fb40bc8ab6877b0bcc17f82dd077a20bc5a685d10fda05e4aff8a292a224cac7d5482f8b1e28e40308e8f28d220bc06c88d7118a4dbcae394e915e6143468b89090e6a4a9457c43bd85e60bfc16e8857000e31a43f695ff077a33b41b289eb1fc5215e29d91bf11a602e4a7b8c2723ba29c2407c0f301fa28620aec0bb05e60bfc10282dd02ba061c641880f0a7a46fc46b936f1dae042cae38aee901f29fc0858a2482bb203c42b88a9190217443f68eaf2bfe05e4030815d18f122a6588800719061674a1385d11d5e313c5c08c5e90af29fc5128a7d000e3abc53b480f8b1e203c29e91bf11ae4dbc03095c71dca2bba407ca7f144a29743b48a4714950ec664083b1161102ee18080ba8ff704143be40bb85e602ea3bec53d00c2204c919459392be33da280cb4b000e33ca1d8c00718c50ebe919966910a104064af8c648177040462080bb075e061caff83b11a8e15142d1928b2b0202647f594eb0846215c148839c875f040417f8205075e14045a78b4916aa163c7294501840a0bfc08083af2b8202ec16e85011a56322c9b094f701b220ec05c936f11a64e6c91891168a03081417f8101075e570405d82dd0b26054ca7b883b26de26e449d850111a22fc22c9c4e919023214517853d097e03648df890b11aa3f2c62c88a325fe319c78d87fb25490ebe5648a7f146a2b0c55f856b29ed040605d85a305fe040461f83af030e1514aff8d47076229c49458feb0c82092c030809929d6108c42b8f70875f040461f82ff06ae164c1d78afb15fe48cc2c78e30875f08140808c3f075e30ec60884bf02fa2eba1d7c35705fe040461f859301760b743be8c23140e190412583ae8efb041461f858f097e3aaa2c9c2dd14de29a429d931711ae236446289010c82092c6cc8e230f823b4a080c0bb0202351c24c85930efa4a2cac0809907961cd45ac9241122a4bfc4518b5311522cca3bec2050b6a001c3b4958101321cd484c8a668b270bfc1cfc5b501323f8a080c101073e164c7138b468b270e7c0808107040a164cb988c7e873f04041cf877d11f62d423bec77d11ae48ca3bec54327210e7e102838905ba02641cf91e30b271da4925439f8ed2163c4dc960312be299a080c2ff05ba04045188a33146e12fc320839e82030bfc102838901324b8c155853b22b214ec5628fdf150102ee05d82ff0202081416e8a6d1862303c57e960113d5040605d8b57040a0bfc05d8d2315960b74080415d98b23cb4633410182ba323205dc20505ba040461f80bb15fe2bbc57c87af0c821cf42c9877d122a026497f90d315e902ee08080bb05fe001c511880e875f197c1d74a23800e288c04c8c249447001c61f8099020a33b439e952a901f0264531410181760bfc4078101144602648118b530592150c3b482dd161647e46764b0b8f5e1da416e873d1212245497f93330f89288e51c8101901e040404c80070ed233b4511924b1f29288e39e90988203001c407876905ba02640808ced20d22422407c769040a0b745118b0b161e2c1c04c8b05096e203a511c769040a001c511809914cf492c6324a23840a026453b40bb85fe081416e80bb144528be53f8c8b17522c32511d2bd0b6a31b42dd88d311ae02e49b78ed7144629b46188b3f15f9288ea7b893b146902ee17f820505ba16d463680ba82bb0dd44f540bb945e30fc05d8aff144612fc030858f29ca518a05dc0bb14de30cc0ae95348177163c8df88d7118a02ec1d98a66967f0414a9a4a2f8ed231dc5178b3f146e408e7138b50967f054c1ba8fdf0c463472517d11b145e2cfcaa98a32945f408c7138a2ea047163c3b4873d097e408a88dc9b922363f7c55a511b8b1e1da42da873d204602641554c77a23646fc46b88c5121231dc3c14a199432499a88dc851190d3f969708cde9eaf0a447524e75a2a2469a428c53b0c82505c98b483190a220c2718d3711ead23eeae3937128d1202e29e873bab6a571a1d0d11b11f62134718913b230208c47f2439f8b1e39d21cec80b0e763c740ed903a840b0e7410291fb06f60e841cf96751ff60a1c93151fb840a0e743da815b06825542102c15b073a1ed41a08d9b26ce0e84102832ca35f0a3c5914f5da026070c80b4b5f9eba47ec9db92ee87f30fe41fe84d6956f2a6c79c439d96be2adc0c383410b3a056c0ba839d03fa09e4b644ab796be061c04c8ab705fe46bc5ff924f16b146be3f585b502012ade5af91af24762ada8fcc24b23f148ee0c395e300c2) (q (ReplayFast.packedGroup 6 0x1ddc8f6413d8132008c29d91bf11ae23149b7813d040246d41a0c73505e5080609e80fd0216080429d91bf0627235c180d36f118a0bce1788d1729d1080639e8b44827b03f40c1810b147103f601180bb071204f404c80fd0a0214ec2c9824f27262d640c4ccff22c62ffa07ec0990eee03f48f6417f92be33ba07ec0fd0132008c1ab80bb0eee14ec156836506f605fc9e68189147246fc46b8b19165105fe0bf8200855712d425d8b1e84032d14594949f166505fe29d91bf11a6235405c926129f212d40bf817d25262fb20bfcc5d117231f207ec0990eee47b41c48023027a02641ab8777055a0dec17980bb049e0efc3f683650a76163c0bf81890402138407e8547012246fc46a8b3312d6228c25a8d67008e3c4407f94531e362cdc1e5925f167508060c4858f0a7616ac3bb8a39237e23545998b11168a4bfc3d7873d2daa5bbc3e38f1101b20c4c47b820105e241820c4c53b237e234c05c94d70d1504f63bb80bb0daa026409e85010fde19046d18acd02fe1374046865f243505feb808022827b026436a8777027a13743f786410cbe20fc90d413d81321b5401180bb0eee1fbc1a097011b461ddc97182ab0a7657ac46980b9024b1a2c51c4023804604943f58c41004604942da8099228d049609e80230fd634dc092813d0176008c44b85b502fe02647ca8b59000e55ac661417f830e16d4a1e83b316b1049609e8023030e024405d88970fd605fc50a8a171a622b2404a85512a3202640a4849927be33ec02f8d21024a21740888cdd0312190c06c92fa824b039c092417f827a008c0c380910176225c1808b5112ca259c51b80950aa202640a48b3127be017c5a1817f164e592406c93ec8603008c2da8007027a026467f413d80460d6c26783010176225c3f58cdf1a662d5c88f806317fa04f4a4444cf8046026405d88970b3a1fac0c395c9060211be67e8d0f1a6621c45fe430186b60ba401180990b6a133c23781870b3a0d5c05d817502ae0c02267c35b05d2008c04c859d030e16d4ae2846f81b2570c07f8ced000e2d121adc02301321fac2da835b1fc50c0674c820706010d6e07880bb0046061c04a817f0aa24fb20bfc0bb012a061c2ce95c910ba02bc078812588de25849334023824a30f4092802316022ec4053835514e205fc7238c3e82ff04141ab80bb07124b2c7828365012e05fc1ad8c26824b008c267812509f62d345fa8d19291214dc82f883a899f049401183ef95822824502931c824b0fbc0928b5887df008c092896b12de4c7451c858f07de093c26a923111fa2ccc2678b2889ab46dc51c43ef92d625bc98e858f22990ce6407930a824b0ce480381248673163c405812580460d5427d833902490d561ab80bb030602549af8e0126623c140488111131e007a19cc0230132163c27d835701760ce412787e91e0a060c8ad852f0a625aa43a18a528673263c19c8183012a4d7c700933101224c6a19cd0bb14b5049604c8ab9154e28dc4d88a588047008c6968355004634dc5658c410a7a16e48df4023804630f40118b4d024a008c05d873b17e9049601183551581008e0118b0100460fbc09242ad81760ce2092c35514e1008e09285a309d2135401188fb2be22c9c2a3875313ea57bc5984023820e0ba43b483570176042c84d87ef049e0edc1b28d0d1b26219ca32891d10da0364011940f24820ab40ba85fb029a248c41b44d58a760d5426a43ef8a7604942d183570176042c07f95e3012a02640ba8a6507de05341039084824b04946968125187a02ec092835515821fec5a645d19c3217440bf47fb800e02645ea873b86f21feca444125824a31041aa8c6d024a4af439d8aca8b73234c05c93cb16ad16268928cfc824b0d546368589024a042c580810705d216e4a9a8b428b7358248df41258b120d5463683570176049425187ef049e0edc6218365237e234c05c8b011222515a251c0bb1b45049605d84a306ca049441d88d728d216ec91e855d28562d0a2c4c35514e20d5463684d5959a163c2dd88d301721352251c0bb09465a041db44d5ae1a28e2251c0bb05ce426a1aac183012a380404c83550b463b6c5684355812202649cc8e0101e202540c183570176128c127820706aa1fbcb638a65054623dc06d856f1142177c50584612dee401485e8cbd221e473c0dc91368947060c5f58387030602ec1ab83bf0fde2fac1b2939901e2543cb3380910132380449e8047012a036cb0984610fda007c2b7858910ba56ac44a852f23da13542518ae91fa212d467e44a38946307c2dc88d7113630d461389171839128e25182e70ed231445238be286ab02ec1038b731d3215541aa43ef95fe39c460841f987de07e2417c5af263238623fdc12510751fb61e383c9015e279c44a40d38546034c14d477d944228ac514823f1ed91d0e11f80a7259208fc053916d22463fb43a181c72d763ddc8ca804b17891b0e88991d303a23eea1a0c0bb06825a822e8cbb7014e2c222dbc4bd1fe90ebe2db960e867346b41db4301802e0e1c1db42ffa0b6410c0dc909a840b071c8234101a2c20c4489f40bb86ae02ec2d481012b9a1f8c3d9824f040a1a947ab87d082f316342c58cec82030c04080415d8d36490c9b5833882030bfc05d810102ba061c9cb8f030fca1534a558179250628a47dd415d82022d3404c810105fe) (ReplayFast.packedGroup 6 0x1f7c05d887b06b20efc0b28e031bfe3d3c1298bbd1c921aac0cf82fe82cb02ec011835901fa1f7c1dd953d070d03f605d8023031216a407e81651a5a16c45cb93971e061f94acc85110a2e146420d807515363e4c7dd81d3040e3d320b2d38b1a5903f601185a9031202ec43d80fd02fe16c45cb93971e064e2c3f291c92b32144428b85190836026403a951102ca0ef20bfc389013205fa07ec0230b52062407e80bb03be09642d88b97272e3c0c3f295990a22145c28c841b00ea190410386c284b303f40c48b4c849f150c44c41dfa7162d320c4c0fd16ae008c07e80bb10f62d4c25f8189131e2bb40ef8a39046f48cc46c890111ae213c25f943b1c8e08dcaaf41df92d602ec43d8b530122044c92c8b45013255e459988d511ae498444d84f11c0e2ca20c4c0fd03122c047138a388313008c0c493af070d062604a84bf00460d6404880fd017621ec1db898f12d62bb4580823b0c82069c173876903be4dd4594858d10ba2e54599412589824b7a07ec0bb00460d6407e93050fbe0eec09280992a7a0e1c66c836503122fd456080a700c23f6c5e08f38831305e42d58189180e5752092ce1307e20e1a07ec02301fa0d2c09285a917fa32341278d2d27161f94acc8acb159e337a127c2ab203104960928007004603f41a580bb10f6099c1aa824f04b10d56a188ac12dd2320a133d38b013233d2092c53b004603f41a580bb10f60e24133931706aa234c46b80b926de344c09242678b6a099a1aac02306b202ec07e8355130214ec98b88d9120212fc2da85a9012221ec4c7824b0c8250ec37886b90d0225dc9e080f127464e64a828eb1074a155455784db20ed0d5629d931711be207c25f956f00be4e621a5c35901760dec0ad8c2d2725093e05d887b0b361f94acc91c481fb008c1ac80bb01fa2e5c3f283bb1ba20e1a07ec24f01fa34b2155c0990172244c67e424f81fa02ec011887b013233f42c690f881fb008c2d480bb10f60d6407e85b5172e4e2c3f29599000e02641dd865f00ea4f6cb3a8e490d8503f6127853b0176008c43d80fd187e12fc2df88df103e02ec43d8b6d187d03f601180bb10f60e2407e826792be096604c8cf881fb03f4127c09918d103f625f853b15ae4b72046c08d0695008e0118b59004603f43f585b501320ecc69b416585e2443208bc25928ad008e05d80fd112e061c3f5809502ca008c2ce8b5315da2ccc4388b3b2b9245a44554023804603f40c387eb0176225c9e18165147250f408b4165849e059407e818700461fac05d889727860264030859d1a6611bcae4865f00ea3f92127c16501fa061c127802301764f0c04c8061020a02542da800705e253a42518f2710560e94036804f01724d04a7c424f82ca03f40c380230176225c1ab859d0fd64bb41db809906ca093c5fe8c8d1a6611bc0a995c90302337a127c59d0b6a001c67c8c6b17b6054c053824503023f1c78a8cc482cb03f401193c30fd60e7a08bd2830cbe01d46ec40fd82ca2d64133802302ca045c07e8b4915ce1fa44ae895b263a28c4ac38b2100c6093caaa42678132163c05d802306ae045c127816506aa561c9658f050fd20dec0c184fb1e220f9c03a837f0a7a16ec46b889b26de0aac0308f771f2608fc0ec8ae315c22b944f8826686ff01d43be4117822e05945a6411786fe0d540b283ef16a62bb429e858f0b76236448088d525fe045c2c780230ede02ec5998b110d121ebc3e487c50c7a1cd43d385530c862ca21f7c16516a605941bf8aed097e14f42c785bb11be207c46b889b00c2391c367809d16764974224841116510dfe0b283550046263c51c8c7326390d560b280fd16ad06265df8c6b014e0dfa0b2c165031234ba1a5c83f19a212c467743058b4602540b38c12855b02549b2418980460ab40b2818901760c14ac387e909f6046c66b8bf51a32018c053809919ea0d2c1e690011ffe3eaa182c2ad022e13ec011876f031204140b280bb01320b245fa8d291cba320c67a82450ba21ebc0a984b70d1220e441e818125fe240466b87c50de2154c80642ad82ca03f4696418982ca0fbc0b280fd00460d5c55f818324b234545f880a7055a026467880f12732280c230855519a6544411f83cd1fce0e948004165860a05941aa8117191e14f41ab80bb17fe062480c8a7b01723c14469942286ab03f40b28d36860b03f40b280231a6e045c566925901323494298818882cb0d540b2811709f6008c3b7858f2baa234c05c809906ae02ec2b5858f2baa234c05c94f9096a236448088d525fe16bc27487af02a6517c18288c117da2fe45f1809d2ca21a24aa1844109aa1f12274c4b50b1e575446f881f177e19c4644435582ca045c27d835701760e241aa84e91e0a025c2d5ca5b15522aec54185938a62230a08bc02301760dec68181168ad74b2c1b294d689d31a2c2b58ac689ab5bdc35c86eb0a2a573a08bc02302aa02ec1bd9011262a2eac4c78117012a55220b2c58f01fa0594267802306ae02ec1bd80990cce059c15644cfabaa234c05c8c8d28be2ff20b2c0fd0046059412784cf1596060c0788a030a5e46fc3ec88d282cb03f4011815506ae02ec3f7898f027a0ab404a83bf1596044c07893990122081ca878165058a0bfa267c02301764e4c09ec18323cd03f609e8d2f027a03f41adc10b16b104f609e80990403)))) (q (q (ReplayFast.packedGroup 6 0x1a7217cc5ed0bce1b2c011812705f225fc7e2809d1cc21264b06437f8036286a17cc17d0b16163c4f9412792f6006c0be802313d227f409389b30be2177c3b089db06fe260c12082f907021fcc05783c5242a11541e692230992272217cc01b02fa008c2f885df0ec20e1c17c919c870f006c3f94381803605f401185f10bbe1d843f9922c86ff276c00d89fd02fa049c50080230be2177c3b085ed13f61abc3fc936c82fb02bc0be898f06af132c358417d92de263400d8a1b1412269c0be84990d6105f60be89828037006c5048995131d006e1c08023131e0dfc1ab80af07920f1c4ea89c300c612ecb1888df103e006c44a809d0326260a00dc98f06fe275425d835700c6006c006801500de02bc1e28fab1f6a131427d8e448703263c1c0801b001a00541bf806f06ae0f1450f85a10fb639144cc89d4870302bc1e29589143d0dfe05783c521c90deea99812486af006c4a4434988063e8a04cc09902490be638786f71cc10a7618180f10eaa0a7216ac1790b79006e2ab80af078a00341e483c70036005418180f1131e02c43588e1b112a125c37d964d00e23ec2011c02302490aae50084b513bd094e1c0837320e504961b08124830f1d5c7e782a2824b04945248253030e48f449491c117262e2ca128b8684a72b6446980b904a61a7c5be425391a602e40928a4915b2061c0ad825327462e841558b9f04c22dfc16a89ec85570494524825311a602e456c8ee313d9094e0c38ad904a62e4c46a926111a602e40928a4902162e7c4f683030aae061c298858b061203c417c8265015a1d5c704834884a7061c1ab95e2824b061c2da811b024a094c1558ed917250aae5bf8187247a234c05c8ad9020a44d4abf4253824a0aac0c3853d02360e241bd8b93088e162c129923c86f70494af18ad906ae061a092cad916fa061c0928ba110f2574a092c1870a7a0dec91e923102490dee56c88d30172290a092cb8b172616fc91991c109522e745c3812517190d7699091be86b303647474355817a030c6af42e98f7648f2155c2ab05d22dba1a5d1d511420a8a174c18705d25b845c542e985d22e7c5bf82e1030e14f41a591d117410d2e0c3810712162e1c27b834a85d32dfc1708107030e0ba41a5d53517250ba62d181872be22e1c2a3875313ea57bc1b142ab830e0aac1ac835516de2df41748ba113722b62174c35d1726168c174818715b242649b0873501b20d2a1aec187247a234c05c94f715b10d5656c82ab16de0d741aa8b9286bb061c1ae923c86b30aac0c3853d15b20d645b28a7b16ce230c5ad4359830e29ec1ac435d91a602e4a7b948916b90d660c3853d171648c46a788d3017255b2155c2ab15b10d5e085835589f62e7a155c1870a7a0aac5d089ef237d0aae082815b0236061c2d48b6f06aa54f40ba8b9f01b20ba4acf936f01fe235c15543558712061c223810b1c262e7a1a5d20b2a150496351812485ff0d8485342f982264ee417a80f116f6155c1a5961685cf16a422e925484b312b4a28406785d6019a129c2ff11a9061e5cc835704a6143c17380d9287222f444e825906aa2dfc0c388350b3a0be45ce8cc91d5e509c5248b8b126e2e3217ccb9906ae094c28782e701b250e49308915117a227439e825906aa2dfc0c38835097a12e4498931f16de2924284855108160be2173cb9906ae094c1aa8b7f030e20d42ce850f2b8a2b645be800717163abc5ce84bd05ce292403189b510761a7a173c35516fe2e641ab818715b2001c5c58eaf173a094c41a87eb0aa24d5c9898b6f171a28ec08682e70b590d5e5cc835516fe1fac5cf425997320d545bf8187106a1fac299853f0a822e4c12c8a4486ab2b645cc835514922d8c28796d110fe2df21aacad905d651621a5c2a31c1e439a0bdc33302f50bfe9308fdc855748f45c9426780c6470425d835c84a7094c5c94259830a03cc41a825908024fda129cad9295e2dfc0c388350802094a12cc3e10d6d094e35b80ff251611a49fb41a58b52056c3da81a504ca0bdc3aa8ad52916589c14d41838476060c0c4423780b61762108c1992b4108267dd81bb2271077e7108efd03aa35e20cec19d2312464436c9192833b067437186dd232d06767a9918a83133af437086e72449060e36f86e9243905960ce8ec525d23d1207ec53b0efd02ee83781db1e4d025e10887d0808f029c6bf40238046025c3ef80fd06b202ec0c485a9008e0e8c3aa8b6b1e9e08240b2404781fa060c04b87eb00461f7c1ac80bb0772077c3b780470eaa0f5ca998f4f177a4d34948900326fe4afc28885150aa60e9c247808d1f6a02dc52686bf2011077e0c48386833f15f42bb95bb284106260119575012f03f40c38096827b0b1414d411da84257a204bc1891a5a06245ab811d0046555c07e80bb071204f404b84cf12c605e20c4c189013247b20c4c0fd0306008c085853b03121f8c74284fd0e6a02640bc85bb11ae0c0451c418981fa060c08591e716a608dc576417f875a31d4151411d823a05fc5804165a7123a7208ec17f16ae008c0bf81650b5204747138b5282cb05fc0b28a38823b1f8c08e417f831205fc07e8187187906260c4817f01fa061c696418982fe059407e80bb030e2fd439d8ac082ff03f40858c4101fa042c1c48097027a14f42c4411d817604743ea838682cb060c07ec02301fa) (q (ReplayFast.packedGroup 6 0x3d0a12ec6f911c509562a283050d6d034e265809b0116167404c85110a3617242478aaf11661c0437c93ab11c5026e0fe812b013609542ce83f7099614542e486f92a3226441fe851b0a520e242d881990aee097404a835f0b7a034a12ac4cb0a2a16742e489912a320fdc28d85270a520e242d8871d090e448403a825502b60c842c3832505b60c1c19f4255810a1b4204dc46d099649ec24884950ade023c36394930136172438086f90ba2177c2b784cb292654642da8fe30b96023c2bd80170b62066412a868516ae418c5808265055a0cac29693ab059e0afc18e4255899654642d882dd1b56099415690df0ee2059c12a45d1aa3217422f6d34515d9177eac08feb0e9e08422e8c5b50ba2177c5fe409b899612442b7949324f616d42a685450aa2026c2e285ed0ba2177c5eb8bcd134a2fa22f8c2411ff117b6265849501361bd438085c50a8a1534248856f292649eca888c570482179e83b907b08aa41d204dc4cb092215bca49927b013616d42a885d10a8a15342ef8bd7179a2fa403184b1079a52cc7da45df87122bb408a816a8ba3295c510409b8996124493d856f292615442da8fe3099649ec248856f292607f42a2854d0136174434282412656461a2e8c2ef0ba2175612095228ba32c94120918688db132c3f0949d03d61454363834d08d916fe78780c11ed103ee07d80eb003d16f60aa830684bb097410192948b73099418344f19e3e3c8c0db8f1c84bb186427841eb892a124c28a869480074ab447a825d04be000c2ea81ea8b5b020402a801e8b573bd477985868b13145c6de43398c520ce224dc49b242111f613282f505310b6608982fd0ede155c16c444f88fa113a2bbc60f1ca115ae2b586e10dce48aa2b5d21f0db6488229fcaaf016e1134b398bee8a67070c871452f83963dc2292cced096a1284680450f95e2143c0ea90ec819f033c73e45138a2614940a1450f83b62bc21abc35719d9142629e8a7889fb035c00f434f8f6a0d3c726419d8c064b9a0c4c6f12c3616fa0c1c19d03061b940c444f18c261c72277d2f909dd0cc60ad83c4853b0d8476441ed9f9e1d5c14d41a5975607b41dd415d86c216a43aa9254829b13f427d87f6803b008c65b801d16a657b443f93c3029a449c61f923f017221f42f4401d803a1fdc0ae819b053905760d2815d066200743fb85570b520a74078875506060a8c0d184f109ee1e9c23387312afa067a27bc76b0eda0edc1c387d689e31d5407883030546155c2d4811321ce067c233c9390fad0696078801d0fee057418183310b521d5427b925482bb00743fb846716a634a42d484f1034a30fc1b7815d05ba03c43aa948b09ef24e415144f1803a1fdc2338b531a52449c68f8c890b16054c48c8fd717f105769938d1e803b384400e400586c2001200ec01d1a52057469993af02162d4a0aecd3316a6449c085886a803b5034078941306060072092c15d0249025e04b812489d33654092421184220492156c2ad02490c1618281248823104409244dba17204920f7c1ef0249057e0af8124879f0f3c092417182e204921f0c3e1024913567528124877b0ef40924387870e0492267c69b024906860d08124840f081c092420d841a049204ac0950249080e101812483f707ec09241ff83fe04920fec1fd0249131634c812489831aac09244b98d4204920d1c1a3024907b60f6812489471ab4092415d8f621f340ae411d823a0492237c19b032a03c4181829882bb1aac0ae4097812e0a820d2c02316a605840d2445d86c205d2224c36d1295111e1f787a6887f166c3eb441b84ca0a6a19cc679070100360068338833f00340cf411d801a0472108c00d04210ab600682ac82bb00340ae4411801a32c21f5c00d07d5102e006877283df00340f7415f801a057a1e7c00d079d0fc60068e5a87df00349b543e7801a266a1f0c00d2d0d0526006814887af003475b43c9801a2dc21e3c00d10050f160069352877f0034a7a43bd801a54121ddc00d1acd0ee60069454876f0034a1043b3801a4cea073c00d01cd0eb600692d481db003407643a7801a231a1d2c00d24cd0e8e006843e873f00349384387801a490a1c0c00d0be9007e006801e86ff1b0c1bf81d303aa3e4a1bfd3fd21fd0d5e59e80071a290be6200865a855739fca1f8db48513350464b42138d4a04920bec95104c2267a046c34f011902be3c987f28123084c092408d8f6a31c200dc0910249005600687d110aa166c2a787a4801b05f41bf80af078a008c04c800d13be26ec74492c50b4625144a0854714020aac177923113a2242c46b850d118a226c9b793a124ed003605783c51d12003400a92c50a8e01bc4a2801b0046062c14489a9011a24d2144c023015e0f14744894506fe062c0068015258a151c037801b009224cc4aa808d8fda476a00dc0af078a3a2405789450bbe0264011837f015e006c2f387f905f24b142a38289011a195c26e89d1114e2832144c0af00360f1400685e70bbe0054297854700de023432b84dd243648447da8e611cf2101c35c89c51396093414442f98036008c3fc85df013217b435780af137626cc4d689b7289e253c26e412780461fca057c98f015e0d5c04c89e305f20dfc011817d00361fcc4fb8099003605f42f885df0ec202bc1e29215024e488c2648e44824f12d409342898512) (ReplayFast.packedGroup 6 0x18bcb698133841e35d2068c09906c2011414782970506081c041805d033a07d401e802303b2075c0d08c9f0266034474f8ea31aa211542188ea082673b1c0998d5d08aa10c476441a18722059c6ef419d9d5a39cc75f8e970f820864068c0230afe15f40f18311065e312c19d823d0e8e21ca041c045052e0d842be856d08cd0176103804505060a3c28e851f01060b5c02e803d04063a2c75c81d903ae3bccb608d7080bb147428f8045051e0a0c04182d7054a081c14b8361032a06740688ead1d7e3ae474b87270622017412f84e310ca3aec42d81b4833b24e474540d1808a0a0c1b0808301a224e4767413383b23b2a068c2a501a224e475340d187220c4400192cc8107081c0d18023008a0a0c14b828f06c206542bf857d09c2020c01e832f12723b3c77f8e8b1d723a9c1c8831103b231146258c011de619341548da7109a121a041c207008a0a3c1018e8b1d72020c0df8e3a8107146c2888e3d2d8e10ea02ec51b0a2210ec02781331bb5011602e8361033a008c02282910a3e0344934805d050a0d842bf857d03ea4b0401e832f1ce636d47378d4d0bfe0c4453982df0342020a068c93901a208660fa803c81a30d84022805d033a00cc142819509ce0644960890d1b6a39fc7378e8b1b0e034401583c1062201e4a7988590ffe010c36f41a1800620820cec2071ced01760228291050a0d84200819500ba07d401e890d1272067421881a11b763b1c6c88ecf1d9200ac301821908aa2e3c42c41a1807a0a140d083111b16030475041a186c208ec011857d0afe0a14197829103420e446c641a1847e2eca0cec939032a24340ce81a11b8207646dc41a1832a24340d082a71d46070c71442a78a36147428f8511054e36740ec8d8e854f0c44ad2885910c6238415381d9038638aa153ceb5055238da0d0c1950066139c374419d9b763b1c7658e9b1b223b3c01582190386216471788232a02107202ec1f50342011414884e700ba16b40ce81d7038238aa0cecd57037e351202ec0450a22146c21d8437032a187449c86cb0342006c02e862f18ea1e446bb80bd1b510116103819d03ea3a4449c8eff1dd60f046e2802b00720a9c6ba804504ee075c75f4045807a139c75480d1008a36942d681c11c7d01160c880790432011440342a7840e067477581f5007a3a441b089391dfe180c6e2802b080206544868da50432216495083d507a6115477784311df21b0c20e81d91d7e04e4358419d83ea00f404c840109c206741558e7f19da008c6da8953112223cc30383611cee15fc2be856d12721f5c74587c10cd21154275868d1d061ddc36a8e93054e05d20cec1f5007a00e41b08195033a3b1c49c8ee90c021f04125924711d64ab410c8d9709ce24342d68d63038238d20cec361080206746dd82fb12a6222c9568361032a146c28886bf086e3b2448680c11b211afe0fa803d06c20654270851b0a22008c49c81a31d9e1b3c10c86cb1b22243421d419d8c0e07d401e8039032a24e435f884b09da1f0433486d1121a35ec10c885f101a067434684550dca36fc2188dc08da3139c69d80bd1af616b40e08dae8d7f00e41b08099032a15ec27084e7004624e40fa81a30da2243436794a70dba10c435f86e9809e1b7e00d801e8d7f00f428d851d0d7e18ec6d346bf8daa1bfc78086bf1b511b762be857b09ca138428d856d0a2210d41e3867f0df217242928ef08da3008c270851b0a2210ec21b86cb0d9f091c1258ca88d971bec3258da68d873bac77f86031dfe1b946d286bf8cd215fc2b6821910be20343468487038611c229cc1dd0a7102ae248849307fa1c043654047808e2b9c0558b34874f1d341d346b19bd236b42768dfa8d5b2c4c036405d8a3e146c273805c8d574b9459d80ab15d91a967b080bf1fc11a8e017803702811a860ea8e1e8d3f0e2c8bd469d85c24eb234dc815251a205a1e8c3d1246d1a662c695468d2b4fa41cb468b8d92057212ac09904a90536a5c814c860b02641824447979e111a00ac7dd002919f601694e08b5b065c2d6433983320ce221fc017087d19e60cd872d0701199e1b087d082bf0bd40af465b86c22992208c0950821126e1e6849a8caf056c56a433785d60cda1e2c1a307890e2600b85eb05221352129c389030a091c12945f58ae23a32038c57f274a044c0a18145005e01c415f95aa8bdb1d3c1c045df848e01847bb45d180c63e9a2c4c8e51b5616222d5c30d062245722c4cc191519092644982490ff9017602e801e8aef18bc49642db9b56239416d44879c7638fc3e08e2e88e315f42bd85ab08e23b2a236cf9d1f7e1f047de435f994212c464b432599da12c4648431d993e12c464a42db98322a2a0b4cd4920ee3f4405e8f2e81a7325464f89d7135e2af204dc09b0116132c0cc809901a615ec33e848b091202c455796bb1166014c0fe812b27561c7c38e816905b61714a8c831c8643115484e431d89e2293411e9047037640ba16dc4cb0b62026c045859d0132034c2bd8489011e02c4029848b03fa04ac38e93ab1322172c97895bb02ce2e1410895fd0c1e099415041698b3a132c2a695c92cbe510c1e381670e5205a212ec5ed17f9034e0fe80d30b62132c04d808b0b3a02644c89519071204ac23093ab11664864b36834d02b60c842c3832504ba3ecc7f795a30b9256740b385892cb2))) (q (ReplayFast.packedGroup 6 0x2ec413093ef17fd1f56181964c88f30edc9a5437d80460df2221c44308f1022e045964e86c30d84487448786c2121a076c36101d904ce1b081328fa70d8461441e786c2079a3e8c36110511f361b08b76824b0d84092404586c20112006c36100190bee1b082fa8f970d8496347ab86c21eaa236c36108d9038e1b080e28beb0d842fa409786c2025a3e4c3611c9913de1b084f6802b0d8400a47c786c255da173c36105cd13a61b084e8823b0d8408e47bb86c23c1a3d2c361283d057e1b0815e879f0d841e7432b86c20caa3d1c3611cc90c5e1b083168eff0d84758438f86c20e3a3bec36114791dce1b092388edb0d845c8476b86c236da3a9c3611b091d1e1b0960489ab0d8426a433d86c20cf23a1c36126150e7e1b0839e8e770d84870472d86c244aa387c36123c11bde1b0910481230d8404846eb86c2409a374c3611da91b761b08de0865b0d8419646d186c24292367c36122311b2e1b091708d870d8482646bf86c241c2358c3611e511abe1b0908a8d470d847b5432f86c20cba193c361064d19ae1b08f828c4f0d848f8462586c244ba303c3611f3917fe1b091a28b4f018451b456b981e042c577451386c2427a287c19b054110768558fcd215a419428f90b0866b367c19a43bf876e1fca134c361253645da12bc36121de45cc0db910084631d84a3c8e6a84430d84134421d81ce59aa013c09906c2144c7fb825722ea143c1df80bd1f3608848f9802723de428c11891f70dfe008c7678ed109b2120410e81c32259087631a841d043a4ffc312450f86c208848f9825722ea144c7fb83bf220602f47cd823123ee1bfc04c84dd0862143a289c361044247cc11883bf23ee1bfc04c95d0846308c41dfc36104ae45d48f580c11fee030c2308f9a84af008c1b0822123e6095c38091f684430efc1038220877f0d841df8ff722ea17fc1b0822122ea0efc7fb8513083a01d489681c323de10c42b54513844207d41b08513236604fc11080391eaa45d47678ed12296169c8f781c31c2e44b22d3c3610a2646cc09b9025027e088401c8f55052247d41df8ff71d9e3b443098aeb14aa06cca3b8e5110b2479420085a68a270d848ba81d903ae06fc8f78f9b2d8244b21dfc361044211847cd8361077e081c8ba43bf86c200e40ed81c123de44b402a8d7d02aa16b2118c4991cbd08861b082310a263e6c1df836104422f021dfc3610462440c8d981d303720efa289c3612206144c1b081d523dd144e1b082312206082c0dd912c84630d847fb823122ea144c2ffc0bd1f35144e1b0823122ea3fdc289856b818247aa289c361046245d48818513036e44b2289c361046245d48818c2f0a1f073c8f7423186c2440c7678ed10a1e3e6c11891eb0a2615ac8968c2f04c647bc0e991b28ad70d847678ed1037206f48d9822d23dd144e1b0871723ed08c61b08ff703fa452c0d9885f119a08c4335850f1f3611d46d991ef08e21b5436096c10c4e44b2287c05f06c23fdc8818f9b017e47ac0fe914b0366216494c81d523de158c33e91e488e3008c12b42cba576475423882ca877f44b410591ee87370d8485042ab86c20aaa07bc09301ee1384a8991c70a26152c1df852c839307240de8d7304523cf20cec19d07350976287825c873758741cd8ee71e810e6e0ea839a8a3f2dd40d9451d8dce4202232c4e32452489c36d9194889f119422744e3a6ee466436b86e52335121e2f085ef0d5e079a238c5172a3d03b600d80ed05f50f5e1eb910686930d242388fa089070d240108471a3fa101c901434986923e7c20491fe869310141a44467a3aa50f495b443f8b66120a1ebd131036e45f21c4cca519350676b0e81d303390aa672b838084bb3e2ca488f4084a714ec0c2c10d06de24842f441758ad646648cd86d9231d04963e881250fa503be41881e080e33b340d4836904b9017602d80592d6e46a200bc0f100ba06142ce801702ea4f0c9d2405d84a601c402e80ef1c22061407882910f9624e421f40ef855215440c28071283200743de8e110b3a005c07893c70f96026455680ef049645bc878901b22f2182c01481f281df1544038818505525064077801c85533844940951880bb01740a0c0f112c101c61eb8e112a32005caed82a90e16079c038805d81e206142a8859d002e16c40ba96672a1e0504351805c83cf06540cc809080e3079c1eb966f030a15442ce80170b6203c4038930e83cf079c129c87f27860dca0f3c18507ae576c04c966f2c2a5464708870b055216d443f93c3071242cc1298ca103ce001c65c42538552094a1ebc1850b3a005c18180f1261e4d7c4b085850d460f5a006d3a91d1200349c3435b8e9a0e1a17dc1752bb20e9216bc06500c22a7a155c5a90fad0aa6a8c87171c210a9e1ad8d3684bf11a401d8a6a847b3d640de8fb684330724815420f8e2a1c5c3d141c7896a033440d88d91251068688990eb03923d320cec1c703ba3cea0b6d0e9222207247a440d186c245da041c57f00bb2c4c1d240458aae1dbc089961718e6099423e816d0066013c0af403d89c200f2001c4e1000600f604c91d4800715fc2be8361008a0a3c14b82830046081c041805d033a034473b8e6f2c4607d401e832f0622312c19d82df000621ca068c361008a0a3c14b8283040e020c02e819d0d0215fc2b680d103b2075c0df8471090e) (q (ReplayFast.packedGroup 6 0x132c38e86c70d8a524c04c80392576008c08b84cb00df02642da801700ea038201cc19507ee153421a91d50c3e17b433b40038996524c00180390c261974242862d092900e601c84cb2926000c24240398046132ca4980030c26006404c85b100724eac95980810e3e005c29f80b12c9e014c2bd85810b0601bc2e28e5080df008c00b81950996524c0018289013216d436a85cb08ba145c56a828f05060e0c03882d707d60b6c7c24003a74e1be426583f7091e524c0018575032a0f1c2a695c9092a113401185b102ce4bc43b8872f0e52005c7a140198426008c06e806f0996006438286f303d60e141c1964b1f661834384826501ea52d424785810b060cbc4c382032cb21ccc5af40f589960064382851524910376011806f09960e0ca49856f0ae215cc3b58ad500321bcc265848f0a4e58e438281eb0c1a19cc1d980dc80df167403740dd8ce64cf44b9821080df132c00c87050de6592c2e4855100ea04ac01180190de6132c38285c90a2a123c2c087c90aa2524cb25811700de018c06e91291521037626580190e0a1bccb25811701323ecc9448089a4021014903406f804602642da80711f49006600c85830b02132c0449253013201bcb5c8fb32512045c2da80e10ed603743e4832b03fe1c84363826d07c1037601185b50132132c03796b9022e02247d9928924a6038418480190b06160400b8361070a0a9408c872501ba09c404d833501ea3df47c084031efd046600c85810b0616d404c84cb00de5ae408b80891f664a2492980e10ed616742e480fb07c207fc36385771ccd03ee0118ad481c3008c1c1807106910376011832f065a09c41c24019899602242ce85c90a2a52d4288928724a6026403796b91f664a2408b85b52c72124400c80dd0c320cc4011838300e2120a06ec5b102ce038439583e08117022c249408980de1bd438684cb12720374040826f0112123c2b785830232171422e80fb00aa238a08cc023099601bcb5c80170dea0224247857b0ade1c343f0893904de037425c82510fce16c42e5816704620c145c2852d00a6046406a87eb05310c16156840b0a5908c6011893909720f8411882a3060e0ab472b408980de1c3449c826f01ba0ffc1fe83e10112122428d8515099616c42ce85870b96059c39540dd9272132c03796b90dea1c3424a84931a4e0ffc1fe85810b060374137c19711c5037629385290a2a24e425c84c50fce0f8418281670fde037413782930cf2035a037c023099600bc2f886f50d3a005c037469d8be21bd42308fae8be312e42f8406f80de53341ff84948be7008c65045f1804602645e384c5041a005c26587210d8e00bc7d98099137a53340378013070217c413687e48be3008c2659253013216d41c180710996460c7fe80c1240d0866b0c81d5043103b62d180ec8bc310e408b45a588de17840ca85f30ec2143a26bc02302aa11743f7818b05ea370a224c56f0b024ef21d6c3ad26950f962e385f0879354748394323aa36045a140c2811f420c2c7bf4289ace239a4317861307010906120844882c312ec28941178046045c1f28cd6822f045c62e86c917a20a24199816119c10a2659486c9022e31747898bd082c32ca408b8c5d02c22a7c1448cdb13a60f2466f853b11860c8a0b0c11718ba2ca436493470172234c9188322822f1b240b0828919b6135c2ce85a519be524c4c8849917a23414594811b0d920dc412082d7022d169604c85b51652001c66244d78046135c36481618512336c2d2816119bd1a6634e947489bb0dc4b83428980461b2426e8cd7002e2a7c5948289183a0b843428bd089bb12fc3648289183a2ca41b789cf19be13ec667930717a10a2601186c90512338404c8cc50e96335c594869911b224041308cdf09661a2436a87f509ba09348638e231f32062a3a5c02307cb005c54f8b29020a1b245e882eb19a90a261f28c5d0d16008c59483e518ba1b543648cdf17a23b7454f801705110f9659486c907ca335c3a58ce102a612fc0d58a9f269e333c91e88d3017257cc5e843e58d9209340118b29002e2a7c3a58ce10d920f949328cde8e971ebc364833317a20da45c1832381323312013c689004d06ae1b58508806f1dbc13282f703da056c22e80eb006e006c17b82650ede056c3f7832307d606ac1cf4323834a099417b83230e960f3c0f741a5834a4c5200ac755179e00523fdc20d21011b260118c968513008c3f686c90fee3fea0b0c7fb19ae13ec0b087ed19c2333c1448a9e8fdb03c4022428985d6008c2c785310b76237c44382890fd9058627d8cd702c22a7c6678c1d05c2041c16b944882c313ec5948ccf183a05842988cc51a9e2f423fdc5a50b5249f466f45a58eee008c66f8cd71652056c085826119c24d7406c87fb18ae1694665828918a11fee1308ce1021624a446b936f1c724e8c54f47f38b020aaa3f7c0950dbd1fb61cb824117a1135e00b8a9e824b166c2a793850eaa0dec09284d68e77273435146cf84ae1b3c0e7873a8fd7008c183473185421e4c14c472b8e621cac15047e982b6476227ec3a509f91f960ad839e8713008c1c484b5150908d619982348fc70baca244355820a14f41aa8ee507221ac23efc09915651f6e011831d19261cf419247d9804632ea074c10f01d2051a3ebc37117ea0dac1b88bbf02b60dc41b7836517fa) (ReplayFast.packedGroup 6 0x423c24880d902ce172c19a82570e0207f40f6841c84af31b412b846b0a4a0d0a12bc3b12062095c18583d6856f0ae415b45338eb60a6c15194a30afa1774a458e9d21ce14cc16685390fc2062c6854539866a059c2e545338a461ab2145c28b294a2942204cf65080610247b14405a2ae45542028f668a5f32246998b532d2207aa28ed21b080e4842277c469100910e69138fbd080e484a16bc43905ad131e263811687930f248c1440da6de1034a69812089b740bc78e80bd1f8109fe09493f304fd08f62aa811682db08f40b644cb865a2aaa1ebc3d70a6656ba044c0891f49097612e853915e214bc7a344ad8c5a18a424a448da186431436d90768917431c28e90d4835f056c197413d835e0aec09e43498692178218cc3a301f507b673181a90e11019e73182f706ca13ec3b7826506322eac98a93410f964f64476929f020619ec3db81ed2ab6439c39a848b00be12345a28a3909de019c1e5848f927e045a246c06124d5122e245837124d61f8c5f6448b968a1f8c51c446b8b165202233cf172002101c805444f8d7e1ac40ed839a810f021c227443b8876045a226d2bb294a4752224cfef022d106e14891ae87ef1ac4790877d1e623cdc79986690dca023a1e3c70b07050f162a6807486c31be42fe435f8c061154446895684af095c367872c869b15c42c2845c864b10e41b08116863b1adc23343058daa11c2173d2eb0cf90b5e203811684d348f446a88a304d10b2e2d4936709b60cd2134c4ad06a20f3439a82e684ab529408b42298222007a112d6b9022d00de2a7859d006d03d61c1800481c30fdc08b40df81a21bdc37585ff0052037c412884724de09a40e686270c4a089430340d3ab96045a055c54d022d026ea1a8116811f18043e088f10d19022e2b2855b291a48fa038c5231c2d00e60aa87ee803308a410b40038072000c00c808f022e1674045809108c201c2047c401011d022e04d808b1322080a047c0f50071022e04c85b50eee1b1a037c77702d500e601c809b0116264403782030c8a045a040c30909a901be0378991002e022c01c809b099602642da81170d3a018c1af8fac80df264400b808b022e0204362806f0072026c0018019099602642da86f90dfa4cb426a834d011e1a74031965908d9023e08b83e1063a0f1c37a85d0811701bc265809907ee1534457803b2cbd02064c8859d002e01bc01c809b0032132c04c808b0b0202ac0408fef0e3254b416b965908da034a040c0190b3a132c01c808b0b0202ac047844b0b06264400b806f0136000c04c85b50d3a0204a71951108ba045c0a580d900c61c7407094d50f76034a070c63d2cb2034c702841b05920c943ed86c90b1217c43c040818032132c01c808b011e112c226857b1322066400185b10b8a07f438e8167010214a41ff87ef04d61042040c49525e218ac04085dd0c1e1dd415082b9054502065c2838080df00e40cc84cb013216c427086b70b2e15147d9949300de0fdc457930107be1be43258faf0102059c97883051cda2aca037c4cb04a900e600180190996026404880390d6e3ecc38996b908d500e626580990072544401d83f7248900e60018019012200e43f387130e0222bc08b84cb013216d400d921901c216042c180fa807322bc08b800309960264929928702ce0b2c01c82a102e612c40b540398006006404888af09960b2c943816324a6167408b80990b6a00e43de965901c203ec0378add00ae0c9c13d819c8597005c16b4039899616742e4851524a622bc08b80030032024404c85b50072038437e96590892123a01cc00300320244265928702c6494c2ce8017115e02641a680d301f634dc0378bff16b22b3404e8da0800716740ca8019099602642d885b52926000c01c82070e3a1b14245848d2342118402996b90596045c070815b0789008e0118a94877f008c1df40178046005a057c023015d0c76011831c86bf008c1af458980461622069c02301a50c9601183248b7b008c2de45b9804616e2390c02327e91c7e011968e829b008c0a640cf8046033a0d4c02303511c260118ecc85cb008c17246f58046275a364c02319251b1e0118e2c8d3b008c54346798046449a308c0230c211976011928e86e7008c1b9416b804605aa32bc0232b21045601181148be3008cb3d45238046148a2f6c0231b01161e01187528aef008c4be418b8046062a2bac023183515ce0118c988adf008c64e453f8046305228bc0231935131601189aa8927008c6534489804632ba242c0231511120e0118c168817008c65543fd80461fe21f5c02319590f860118c9e878f008c54743b380462a421c2c0230fe10e0e01187f4866b008c3fb4331804626fa196c02307050cae0118bc8860f008c5e142db80462e92144c023162d09c60118b1484df008c581426d80462b7a128c023163908c60118a268423008c1c24203804632e20ffc023196507ee0118bca83d7008c65b4119804632d206ec023189900e601180030032132c06e871d0d8e1b1401c8195013204641fb854d294e10d48ea861f0702249413683850655046601181170996524c04c80f5262205aa07ac023002e01d206ec039099601bc0fd80230cad02ae3f093bc80df16043dc84910156563a01cc099007201c495d80030046132c0388117292601ba038d3a70e02496a01cc0030032))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc07b82b1181e0f441eecc1104c22bba1e8c5b501ba01dc1588c0f269e302491e88df110e0dcc39c42b181e20ac467583d9247a235c44d83d1015a245c11e43d1856233ac1ec84b5247a237c40f80dd07a208f4123806501990f4658682b1247a237c443811301ba051c16e83d087b30264633810b16090ac667582b1269e0ba21e8c99317750db638b847085d331e40858b0685630374158822918f631e41308b0685630ac406e8ceb068e0ba4130809916090ba604c8c66856303c491e88df103e037425a80ad19d608f41a3949f161a0f745ef40f795060ac42da80f701b90ac62ab85b502c203c40564111821e04443f742afa3aa3f54402429d803a1064248426f8b52094e0c5845c8453152c3c241858aae2de20bec40708750586137807715dd040e30d83ec81d303a407bcc83013203c42ab8077015a585c60281031252234c05c8373174503ce02f87ef00d22c4c8e084bb0466237c14e8eb3103e265a074c099060611bc017801b01d21dbc0aa801f009e132a074c05f00ee320c60280df896a24a446f881f0117091c066407781e6320c152807709f603a403b8c8301160dec00e82df094d022e641807709f631ec91e850711a501de06f8c8300ee152c9e38c8b04a62c3a03bcc8300ee03dc1b7833b10e605844d0899d18f214c491e86230116234c46a814f0172228c04c8be118ce0f44464416184a6320a07ec8870bd103de64182a501d32c1c91e88df110e03a2079c099190603cc07b8c6705622c1207bc0f3190613ec6768b050a620612079cc831252237c44382a501d30dcc2f440df9506037c641806100d5037e6478c8301be10dc54140df80ee0cec43a8a8306f6320c17081070a7a242c12a8c7d247a512406f88d311ae323443488c50ed20aba06fc53105d101de58880df09a6320ca37807714fd037e269836d19064d3c07480f301be3a2409c800d24fe05841ec40f382fa268a06fc36d1d12168c2a595d901e63fac04c811f269e4ea4074829104f6148c08d84e1054a03dc0978411029a55643b180fd015e037a07ecc8301d20b741b693a90e6a134c11d80fd12e243d463340e986da152c2d182a502825764277963b01d2006c11444ef8b46152caec81410a4603cc7f58e8909c2040474c8011021e0a5418d95e50f5504062a580f327520a142778101025a1042277c5a30a965764744806909af026408f44d389f60db616f8c7d19064c9c1b68bbe8993220c251c81b019910c6175836d1256069c86b843089231084070842488d70aac9a58213066910f60708494886f007425f824d12e21a6221ac14901c2045a219c0e1092d10c6170810700c2091c35442e3822e597421142af85c60abc7f8442f81c2124217dc5210c65086602f8218843b055c10e41a58eda069207bc0f7001904062d182fa81a30404068442d8a6211aa215c03b09dd1006200855887db10041f643e988020fa2214c4010cbd045e21e8116884b10d408b4423886e045a210c4c9022d107e2118116883b109408b43d987b2045a20bc417022d105620a81168833195408b43fb8c96045a1efc3df022d0fe6328811687af193408b43b1883e045a1c8c433022d0e1e329811686c710b408b431b8856045a169c431022d09ce210811683df10bc08b41eb8852045a034c069022d05c62a38116829b0fec08b41498aa6045a094c31b01b901d60a0814880d74bd429e810705c2204a00ecb5303d601ac00b8ac7003a14dc0828129105602e426e8bf8803b07ac5a98d1f003a01ac27d85450b6a0e146998fb3000e0d8c07f94da80d707ac03a806b16a634a41308d3280eb007469a406b96a613ec68f8d29247a234c05c8ccd03d601d403541259d823a4c1c886e880d719e417b876f03d6148c00e8383065a42d4035818a80eb34a491e88d726de14c43f68ac7020a04a200ec1eb16a600745638075187e0b84169407580ea00745638b5317f21a14177868b1a65025e3a6826502e207ba03ac01d158e01d404b87dd00c214ba04bc67916a6007456381051a5214f41eb4075870e199c25184c116a616a49b3934b0f620ec469480751272025c287811d13ba34cc93292530a9e13dc13983f901aa5b3203ac387076234a45a98667094603644ee814d00ea0b7400a8d3280eb2d4c1c38667094616a400e8ac70762277469493670cf21064932812506fa3fbc08b807500c63e9220ccc851a3614dc9a44125942204921c3c387076316d400e818b158e14f45a9810507623fec33c83d79a1a04a21d8c2470ff50e1e5a983870eaa34ca1c3c777000e0d2e04c816a868714747da41a18342082610481d510650ae63eb8a5e819727e4388839c8127146c2bc408389a6045a035c0f10aae02b402f8155022613ec2378d290c22032c08b806b1b86020c00f809305720d0c68e8c870b2633da1a1cd2906e23144b688c6f2b9615b426b42b997ee13345dc40cb8c2212ec8e088df103e032c0538bf717ce08d45dc42b78a5614643d387cf0f510ace1db838729450a2e37386d922d5095e12b80f104ae16a4145813908ba16149a78aac8517095c9a7834a84af01d42d48429084a148c145844d2c5200d4a5288050f9a1d6ca51857d0a66095c3f5878d0d59095e1e580352c521134145842508521064a5288050f9a14cc3ad94a30b0215f4a45852321ce176415982b70542) (q (ReplayFast.packedGroup 6 0x92c0b4419980e2007c0e1822282d324e40dc80c1005e007c306808f1baa374c837822d20ee05a41c890810f362b4c32c4169811e12f400e40c19e461844047c02900e21b540b48f2101821ac47918f1f037e24e47938f33052209dc79b808f1e4905a60cc8029003e05a438281e7012200bc3098523036e073c0e88cc107f60efc09382ab052e0a1439081ca83a31be438284190f321e2c32486b31b4e2c4a0e7c01f00521c1429180910c2600bc0f386f9039e10643cc878b0c92369c5898294839f06dc014801f0e0a024409380f12a164ebc14281cb865a0e3a0dbc01f28d60e442a88cc082d301c463089390daa00a417f906b21aa05a4148827721b6023c84441998052007c383871101223ce41698cc102d209dc17a8211071d00a6038802903ea03062788085810a06ec0e0902e810b01c4b3f9046805301c400f81f5037200a41c880c1010a412a060c01f00520e440fa8199010b04fc660402983ea007c014808503321e6c33080c1205e06dc214831b20ea00b4305867d109222441e9812b0bcd06de00f879b205e198436a87050df241ec83e8665036e1144b1485e6836f007c50989c7005a405483a813719820c6a060c01f010a07d401481990f3619840db90390396007438286f9005e40f481f866528d60304b1490370c061154a6388eb119649d42398247071103060608fc100960a541d8900f2839072e37086e7207e50bc81e41998372500c819408583ea01c4630402983ea01c463081f5037201c4825801f0f3600a433090508053007c0fa81b900e2412c3cd904700521c14a17801d0dc2415a014c01f03ea06e4038904b0f3640ac6e78dcd208e06640179055010a1b9c00e86f920ae199401487eb077656eca3b8321209d00a66e78dcd026e04c480995bb005251dc5098455209d06e603881b9208e072c81541b9837e06e4817416980e216620a2c071003e1e642cc410f821e0512065c4190f36122c00e40bb806602ec098804d0d6502ee29180330c2656ec672878f06062c4c3594071803e5b0400f862f25b6007c0b480710c221c440634071803e02ec03881cf02d2374c6ea8c0b0cc502ee00f862f017640bc065906f03a25b4c79141dd805e044c03640cb8176374c6ea801f0c5e082c71e96d3036205a411b80cb295502ee00f862f0176073cb698168839f082c00f40bb803e02ec04881cd8e0e18420e1c5ed1c0502ee05d801f041618bcb6984db039a072c79340bb803e18bc6f38071003e3894105862f032e02ec0ad87cb26c60e8c307860d09b6091c11f832b039a1eea05dc071003e389410584db0442073410a8f2a80e35b0400fc07103ba076c1ce81c32d06087466381cf017600bc02781970122021400f84e705d25a64102421d8256087210fc02f0d7908760ed839d03ba070cb418071198e076c0ee81c32d0602ec1c741c3838606dc81d421580ee0c2c10e41db927208541de807103b6087cb3e81f5071d076e10a83bd00e2076c0fa8cc7071d076e1de81dd00e2113c0fa829107ee076c86490cd210e023c833421580e207741de893905220eb41cd828f1eba08540e1904920aa1b9404781f52089023e1888669011d08568649053210e07d48338215062209d446e43bd84ee01c21d6d059038643321cdc6c303860e6a0eec07120f2077482381bd205e24e40de902f03ea4174148907f0bf61afc83d86690f8209dc83687c70e4e023c19d86410e8107766e98dd500e202ec0ee82bb071e07d41ce804f2d3204ac102c2630305077605d86bf00e25b1c426839d20fa24e40fa829120f6087c3e3907f0cca023a05dc071056a09dcb63839c80e3081405d907920de07740388f22817702ec8204205840a141484981c32095081683c820520dd01c68208071017724e405d4071a08200cc027806d052a08f46e996c7022601c205dd041077a076405d80330386412c0278ddb1bba01b414a823d075a0ef40ec81c320965b4c05d43bda082424c0eb81bf1e62414c02781b1006618d40c1804f1bde37c4036829503de0eb631b81132d8d060e0c1871d00390e3e1c78347864e01da10ec21d0bc64cf210ec197068e013c0178085003e087403643479f9241b405e8f24839f42b481a81cf20e50ba62c386dd1bae0c2c03b4257876e0eb206ec419003901de06e807705d6475c588424d849a236c5cd424d8a460bac08d876f05ee2e6c6ed81619626511a04dc083013504a62128257022d04960b8867681ef09345a0864111fd03a601a83e880ef2a0c03b80171905022e389847080ef16d454180dd01ee01dc04580e902c1022e54180f700ee1dbc17e846f0aae037404580f38b6a01a48e088df103e12ec028804b0022017c2918b130af6033411d824d024a007404c889501e5022e54180f700ee11bc01c4077811604a403b805f01ba4f0411e91c10976237c40f9167019904a61a381291621022e04583d10b5201dc15880dd01e20bd49a782e914060ef4a87823d009e2aac25d824705da0d9462943d1a69e31e2045c07701160ac617a8140811748f446f881f00be0374078808b181a0f62045d23d11be207c2d4805f01ba117401783a500d212ec04540778b6a037403b8c0f056216a49a78c09247a235c2b5889b003603c44c2845d005e02640ab801f180a245c03442b18b6a037403b83dd181d03de2da8a8301ba) (ReplayFast.packedGroup 6 0x7347c441b58306070c7c78f690dc200740f585bf030606d410596a2836b060c0e18f8f1f1a3da437081f51ebe060c7b4866b03863e3c12381f11f220a147bc81b506224ad20f8c6010f821a4c923418383e23e242df825d067e24e4b2a818283e73e247c58f87080617820f8c25d127209747c581f11ed2091c7c686e5003a19ac7c986ff1f1e07cc69c86211f1a17e4372866b0f7a1f047c881f70eee191c47492ad040a0a147bc42058cd606d40fa8f5e83ef049c7c941f39f1a3da4372801d1f261bfc7c786650c4208fc2fc8099046611cc36088f9119e1a347c6866b0f823e44413828503ea3de40da8f5e83e3075c7c941eb8e0a3e4a0eed2351f25070e7b481c30df618420ebc5c71e4d070e0e18f8883a31f3c7c941c39ed2070c379861083873da47c686e7003a1be47c941b38e223e4a0ccc0830039065e7f980bd1f25016e7878f5f03663e3a02cc0590a2a074449c81832caa07d402d884d0c6a0b140cc85810cea1b4a02dc1d11272060c0fa8635032e070c0d181dc80b3068c49c818303a207d442681832d32016c02c8635032e075cb668199058a07763f2832c83af0b3c16681c283a3065c020803d0c3e127429189390132060c8ea811f0c6a03fc591874f02e20e0408b926d00b60e920ccc5e103a20c941a487c90331070e19381c300ed07462048404839f1c0461041c980ee06fe18b81bf068d07168af830b22f5070e2f08349064a0c3418584092281070620c84210869030606085e0837f39d4186830b228506e68dd830d229106c6530828b21fa45920b4ce83231256ec0bf409b8b361f8404d4145a7e201da087c5890fd60dcc1be91b881db02ac07082e281cf000c00e403180621aca065c5cb017612f405540058f360012007c00f0d6501160228076818312f41a140b588ca1c6c00e40558e061c040124009840e03b4389870100aa00246fc903f219637dc0e981bd03aa425c82b821f1e69015600d820d03fa081c07687170e261c0402a810f018237e481f90cb1bee087c0de905680ab02ec25485e100aa045c29485270a3614840a680e10c722f4c05a82192c32072478f4055879605240b88ced114210b406c834d0556049a004c0ed0e261c5c04a801b13b2002402a8061154608f40a283b880132764076871701761c04389820703fa025400d80c10012543407385b301c2032c025849481cf2f54671941d08ea07da004c009009e5b1ca3982b501ce13f202ac71701761c4c10381fd1e4234f47988f1d1a7e147c0e981bd1e123c9c78f819700aa032c4c4410f81da1c5c05d84a90e261b5410381fd041a03040878dcb1b9240f4816903b043e19943108d6d20560ed4475410f840e03b438980c1041a043c6fa90c91be606f410f90548183342c02780c0821f1b5430286650d1e23bc94c88eb11964ab4076871701761c4c0fe810f20ce06cc4448fd32a9a405a087c4a9084d03b610380251bfe380c8218715219e074c0de81d52136416c10f8f3881970384014809501321fbc1d280cb01da0b8c03681370262117429685a90f1a049a065c23d029216f2060c09500da0504078823d021e1fba012c025003d02fe25884bb0a2d009610690d501960bfc05d8207013202540fe904320d619a40608f39004a02fc1af80851fb642fc86d803f1142168c22e81570b5a300a060c0c108c23f6a060d0d503fa41ac33482072086181404c80cb003a02ec0b490d90e3206ccb14885f217e203423d80c082d31bf4b4d90cf037a416a065c0bb041a086c86a86e30046433a060c60508aa07c205dd0c7018241dc05d8470818302ec065816928da03041c14169819602ec1c280c1818240e40b490b70c1600b428987bd03e5032e6b280bb803e032c0b480bb1bd637b401781b9009e51cc0d681b1052a08f40ee863683730304a7d416982d201c406081b70122022c86341b7841a007a0ccc30d00ed05a6060803b02d206dc0cc8294836f03040b490c1207237ac6f681eb036e53ec0e981ad1c2e0b0484841b78182066602794fa82d3030481c90c103aa3cba0a2c14d022d032e38990c68183081c00f40bba1823cbc16b90b6810b18143e08d89051901c60fe801e8053167405585ca803f01c405d801f005207040619050805302ec04280c1051e00a4065401f81760214060828f0052007c065c0cb00ee09dc2fa94be819700a406080bb010a09dc3e3401f8176021403881c1003e24e482a401f80e2007c05d808501820a3c8098029208a1b0c14882770ac64164824904f0c021f0427683110e4e1d1496c8e32818302ec03880c10382075c82540c1817601c482381c520dd02ee014801f011e0074060819902d2024430980bb019648241cc8145049601346e983af2101032e0df80bb003e00a40b480910c26023c00e8071019620040db81b90f2242020dfc0bb02d201c482a907b037e42520dcc01f0182023c01481690122184c00e80cb0c520be418d88010eee02ec03881b70d7e411c82e906f20fe41d42f386690c021f042758691202a23ac14188f50f8e35a483641b78dce41440df9090817700a40b480910182023c00e801f01761e6c1b0920901971234279907d0dce434205dc02902d20244060808f003a007c05d85fd2412086a05dc1690182007c3cf80bb05a6032a05dc01f005205a404880c11bfe02ea0b4c08f003a))) (q (ReplayFast.packedGroup 6 0xb2c03b4037806e01da07ac6d501e90b3e3f68076834b069403b41f9861207e2166c6d5090d07b618481ec841f083c00e42c78daa0bea162c7cb00ed0b0623e8076819f0c24067415d82ba01da15ac34f00ed084e109801c811b023403b429789d201da0bfc6d502fd0a5618483a0823f1b5408f428f8daa352a146c3090cb90a2e65f807682bf057c03b42858daa28fa141c3cf00ed09f63d1807684ef0fc400e42758daa282a139c6d51c1909ae184837284cb366c03b425f8daa4aaa12ece4f00ed094e36a95b8846f0c2432b422f9eea01da116c37b003908aea06807684471dcc03b4221a91601da10fcffb00ed087636a884484371db403b4219a97e01da07dc0fb00ed085644a801c84171b5411740a58daa0292102d3b900ed07de03b86d5075507ce36a832883e31b54ab241ebac2601da06dc0db00ed079636a944483c74d7403b41e1a7a601da0efd493003907761cf807683af1ed403b41d18fce00720e6c7e10039072e389801c83931c4400e41c38e1600720dfc707003906ee197807682b7056c03b41b584ca01da0d9c6d5070906c636a8334833b0c241be419784d601da009c01300ae2c4a0cac38707dd060e07885a4827b461c7bb8407232904d65d58076823f1e641d74079897a16dc40c80650c86226c03c4103831602ea080c3fb0039014e27080530eb2249cadd83e71cd903e62a2854b031503be19381c8804f0ccc01340e3822258ea062c6d50705030e184832c817b04440c540b384fa0242050c0a1083e107400180c50142107c20a841d04e6000c0618003014209cc20e8415083e02f400180a1083a107c6b7825d082a09cc00e824b01c602ca05ec0bd0e2e09746b780b31012038e7438e0b03aa3532062c8e306da0682061c4710e2e02f61bf81df01663bec3508d76816717648d440a1810e02142d180b302b6028430d93a901fe094a059c0b3017a000c05085db09721352059c085016602f49d48cc10b46031403b8717010e030c001825f014206fc2ee80ff031611743f481ed18b6442489981bb1f49031604380850142186caf193a90315030e06185a30109030e1968087017a026411987170186160400c825f010a0284197861b275203fc27d85b9186d030e00c85b30006021405081350c361d1c8e6831f01fe0a8205ec08708d22c6a043c0870167186c050c03b09ad021eac08085807602641f440838eba040a03fc0bd1f7501ce00e849708ca171c26c404188420072001c0030132475430f803d0132475400180f90c3e010408f8171032a167c0888146807b065408040038132175c04c91d50c3e010408f8171089a00f424e807f000601ccb2084c70106105404283850b99021624c86770e9e0a142cf85230b8e02840ca8939040e058c05a80850a5a249c156808681430654103801b08220ab405980878b12065cb49400380fe02648ea861f0082047c0b88677050a167c24e844d007a065418e8003010e045c294814d0821021e2e486770e9e0a1429181951aa601b45898385010e081c49c871c810f290404282d10033056c196400380fe187c020849d0132475408f81710b9219dc2cf844d007a0c6c20b80190116000a00cc7051089000e2e48361050a148c0ca80870a5a0ab42c481b1003a065400183fb016e038c0fa82ad0fca16241b982110031021e142862b1cda05540ca81f50fca0cb403b81f505a216b40f680e3010e1a948a74087862216ac7bd80c32349006600c9144810b49b4318838080ff02648ea861f0082047c0b88677050a062caf181f5039501f6030824b05e219042a1807f0a1a01f203fc06104960bc432080ef29d101f60f087230f0501e620784ff0825016e1fe8429219d015e1f78384807f1cec7b9401983c60c9c03b8311061a467a000c183040e060c000820d1f1900060da8f5f030606cc36a866b00323e447a086090f8219a4923808511d60f0c00092ad29e60c241868f85007e3d440ce822b0dfa3e3a01fc29b058a04f42f28e9c803300640da8f5e80471c5c00e4019810e3e34011866903863d0430281cd0c36006442c885f253220344448f1909ea00fc21584511f121a3ca6386e31f1e3e4c7c587910bd6077200cc0a10386021c7c681e300fa211c02b809d00f20064a8a805b29e63d447c2838d06120b1400882871d3101f60438f8d03863d0444482871e31015e787866b030601f418680571f0901f643b80871f1a19ac0c1823b1aaa3564a79807d00fe0cec3df87c3018a15a2050c0871f1a070c7a081e30cd6060c7bc831103ca01dca79832701423c3c02bc0571e4d07360438f8d1f0e073422a8f8903063e4c38b81b2839b070c7a08f87005a021c7c6866914261b540d941c3840e060a043c18303661c347c9402383a2060c1038f8d00463e2c7a081b51ebe02647c981c30daa1b5c3718f8f1f12021c0eb87550399075e6ad8d5717ca01da0e6c1831ab619ac6ab8309061a0c447c28f791b620cd41be84810b820b1a0e1c0231f1617e43de8183003a491c38b88ef03e64a6401f88891e3106d60fe8182836711c40c1402380463e4c3c881831f261c4c19a40239f26075c0d9801d0b36060c7c484bd015617243e78f8d0db2008c7c741b383061c5404d809900063e2425884a519cd060e7b4818303863e3c0da8f89039a3e3436d81b3003907367b48183036a) (q (ReplayFast.packedGroup 6 0x237c44380df00ce0cda06fc03325ea234c05c804117fa13745ab407b85d61aba024c881072501060208777021a00cc08d87eb0611010604c804101fa0434003850102f202640198543000e14042dd88d30172046c0c580490e6a01ec9a38b310b4e037a03dc34d02b606d40dd81f50541012604c80330a86001c28085bb11ae231408d818b05de1ddc68b8b590fae0d546b0404181fa04343bb80330236001c0c5834d00921cf40ac85eb00f6056c07d81270296031c8ed8025008202da03dc07b00650566003812721b5012601980070236062c0248b4480f7018403d40fd8066056403080fc82b3026406c803305de150c08d8007031614040bc8e8f0b76174c03188d3166222b425a88850176142c0208b390492056207ec03305de036407e410d8132017c01982ef0eee001c08691e902f23b9406f8b30821b0264019805f05de043497a88d7118a4dbc6b5850d1212037c676410d8132001c10040fd81321ddc019800701e64bdc1ab40f3813200cc0bc8e8e81cf146c6bb8eed02fa3bea054c0ff014239aa037c4e70fdd00f60d0802302c900ce003806f00662d3407e803d01520b3c0738007187a03cc5fa40a981ce02a400396d117e903f604c800723d903ce08682df19a902a60038b4c807b02640038035045a47b201ac0071a5d00ce037803301ce00f405487bd006a070407980fc8383098462040fd82b603c41588205058206d430e80031d1222ec0fa81dc806b026403780a9007a00cc07384fb006a33b411a82cf184d00d603780e7006602a401a80f3848e133201ac0e7007a00cc167823918a230ac04c82cf060613ec07880f303820a7401a82ae81e724a446f881f096a2ec40538bde815300f401980e701e203cc07e822d09f602a41678c42815308b449488d71136234c45680b9096a16340a9836b25fa470cb168c431a22349428181850152017c12c40fd8132039c079892911ae231446980b9096a00f401980f1000e03f410985a903be042c0f1950b069a4e7c05d92fd18aa1cd49de85832c0e027428a823d042a08ca0efcc411252234c05c86cd02bf03c40ad81d7058206d40fa81ba81fb001c07380330fae03cc15380f1048e24a446f8887072e53fc0e340f3813205ac1168cfe807b039c019803986de00e449480fd11bd00e604c803909f605aa01cc09919da4ce491e403381322ccc01989291602237c44380390bd2039a01cc0330472039a019c033060611bc2ab80e701e21dbc0c280f3007100ce07881df0066152c7f5815f045200f40f682c082bf039c00382b88067077c1b280e7000e08c401981e1057100ce0ef83650462086c5ab80990a76039c0bc85bb11ae226c46280f116b22ccc5a284b5122e1cf443082ed047a46f458080ad0ec60b04019806902bd08c6073908303bf2d5c29d80e703be08c4176835c846302645ab8231269e2594153800c8463026429d827101cd077e04c8b570a76039c0ef823104e305e4507423182b61d0c9a782a683bf2d5c07389e528d1074604c8bda839b04449af40e9800e0462073c007023207ec12880e7032603a449440e784a2039c0c9892911a602e480c82cf0405064e04c85f281cf02642f981fb01320944085853b01ce05e42dd88d3017240640c98489040a1cd41a88199847a4f020c9c09904a214ec07381790b7603a646980b9291215d2073c099021614ec00687430aee1314461815a8153155c0208320813702642c7858d07c101be1d98007158201bc25a808680df28e40378a5a810f0264554406f86e2029c268875e800f026400b859d010e077c2da8fe30152026c2da806f000e167404381df17fa0bac34240a98b3a021c0ef85b500de026c0038202813702642ce808703be05aa037c0990b3a021c0ef809b00de2cba04dc25100c203a404d8b590b3a021c0ef8b57015212840c98b450e7a039a0c9c0a909425614073c59d010e077c5ab80e715da1aac0c98301103103a62ce808703be2d5c17780a9094202ec03180e9039a17145ac9251168a103445881d081d302647d98fb5168a03a424d40a981ce2cec2ce808703be039c68780990332039c2da8007015215ca0ccc0990b3a021c0ef801701ce16d4516829f1541021e00b80e7010e2ac404380e7167608c408281990a82126407392e504fd02a676e8bd2810f02640548b330152005c51c8199010e066403180a901ce1aac23b8b44810f03fc04341d1a1f62bb2054c19907e608c424c80a903a2118c45b881f17bd074604c816b013208c40cc801703a2153c5548b81105a0b841a94231813217cc0738493033208c422c90fb04d908c60cc8017116e207c11883b300c654ea118c8b1113606641f980170462150403184c31526170c13843218132044c07085b301ba0a7421a876f05fa4b5c01a85491e7d0c7e0618ffc810f15142ce808709f10a2614481ff813207fc28b429d82920a720ffc00703fd0c760858bfc863704e43f54319998201b40a68424862f030c45a430985d6018400042fb815610920e7d05b208606f486740138daa004a039c6d500e5015e36a805680b71b5402d401d839e007217cc6d5163507060e0801c85d31b5426c40098012007203bc31900ed025e04b807682d31b540b4410f8612043a16bc3f90039015602a801c811f023c00e409b813600720d7c1af00ed09a613480768597) (ReplayFast.packedGroup 6 0x20b6d595000105ae4e0800082cb595c00041598c8200020abc24b0001053604c8c248297026461341338d0e0002092c6830001048e372800082431a24000411d813217dc000410f8132339a086c09919e5041e04c8cec8203026459740fd81322caa079c49f000103ae257800081d312cc00040df896e000206ec4bf000103163768000817f12f4000409b8c7e0002047c099154d020635d800080f71bbc000407184860002036c245000101ae0d9800080cf0314000405d8362000202cc09913c10156378800080a302645d3404d8132293a025c09917a9010604c8b30807f02645994033813200cc0b5403d81322b8a01ac09919fd00ce04c8cff0236008405d93850315008e4ac80008043000404c84bf1712000404c84b70be6000404c8017096e2aa4599810505d61dea00ed2b90001002e19e874907ae0472002c1711cd500060058041096a000401980610a7a0014116809b0b76237c40f80cd047e07ea000c01d000200141014001808200cc0008735062648f200ec0990066010429e80010e6a001400e856f19da1d7404d83130b75007600282030066010449488d726de23141a08000800f02644bc4001800e000400281188003000400280330136007403180230b4600847478f0b04cd0086011802105ba03fc15140238042000400e80230066001429e809b0b76235c01a82dd0546036401f4035813200cc0318007000a02fc01a40218132000400e80230066018c0038005017e026c0018d43004200d69178267020e00f429f4021813200cc29e80050002026c2dd88d7003a008c0018d43006a001c05f806300424dbc44d88d524c2046c16e858905ca083c6518099000a00cc1728063000e02fc24183cd09be27c40ec8f6c807f0264019806326de14f40028c490246048408382e5007b0f342414035809a0072011c035003a002c0198063009a012c01f80230142070c1a88d4300790136019811b198100fe01f804b813200cc00e8063000e001405f8001013605cc702802105420b741ac403f813200d4000801d001600cc0318007000a02fc29e809b0b76235c9b7889b004602840e18d43007a0f344f88f6d03b2099a01ec001000a0fac183823f007d00d604c8001003a002c0198063000e001405f811b19823ed40508fab079a350c01a83eb037e11b201ac03300c6046c6608fbb000a350c481864508150076019853d000a000404d85bb11ae4dbc46287d9024a122400e8575006a080c39e82f2806b052406e90e6803b026400280332dc217ca005c099000a17ca000c03300020104030800a800303fc000400b8002036400e80f28003084c2d482210556199c3f9800b000200d401e8207054100f604c87b30f6208b410980330236079c040844d007a015402680590bc2012c017805100d9016616b81010701012e04c80050066046c00385e1005e01b402582150712043a02ac03302364454a398058809b030c168403d8132084c3d9808103ce08b42d4841b034609dc01e8041800a03a201ec099000e00cc08d8c6d000a05e40fd8f97092500d610982ab0f6616a41108667004602040e480070066046c0c581da8003026410982ab0f661ec42be86670b52088400380330236018c6608035004608cc0f38081007a0074000403d8132001c11685a90066046c3f5841b055a068c20082a8806b0264019811b1982018c0038005017e002c10982ab0f66199c2d4822100420a0414d8081033a0aec0e5803c8017002c00ec22d000a00cc1788202801700cc0308099001600cc08d82130f4a001c116896304de001400380d901e60a22005c2130f4a001c019811b001309e413740058066046c003818b000e001411685a90012056c10c82cb050e01c413e40098066002c004807a80170014109801f0016542c0fe827b0069002e019801f04760b7406c827903fa0e3c1b280610d290026004800b0186485a005c0050426542c3ad939f02ae160c1a68095003616a402a820703fa030c33f83a70cb5002600f809901d6002c00380050426008c05d804103360a1c3f787f3009a00240a684b509420074684404d8066046c6608308808307f401ac0c3071d002e00285a904264ef43bf866705fe0d3414394d521121f4c18881fd20d500160198007000a13ec0938035004a2b3c050800a806b00cc08d80070315002e0b892ae800b026400580330a7a05e42dd88d30172001401a84dd17fd00d60028b58801700d4002c00b000900460c59080801700cc0038061086201ac5fa400581320b240208033000e019c1758061000a30e47728afc800b026416480670022002c002401180660184175800713163b944a640058a4600cc175811b000e1fbc0028cc1009a01440a4818b0472084485a8de50f1a4232002c03300c20bac0008011040e0834002846d1e9a35dc3cb879523520822002c03300c2072c3ce8793000a01740998d70800b00cc030800502da1f047ad8fb9037a3d2a008c03300c2046c003818b011d002e123803300c20bac08d8011001601b400080df01fa177c3c9803e81fb00cc03082eb0022046c005806d0002081c0fe81ad000a0ccc0cb8211068d001600287d081bf0044019811b001601b4075824700c2083449c85df0d461cc4199819680cf010400380671a5a00cc08d800703160bdc019811b0499019e019800725ea)))) (q (q (ReplayFast.packedGroup 6 0xfc1a584fb020e064c01080370a6e04140e880a704fd00de00b80868067008402c802f031600cc0c98333002e03f42c7820b06d200f2019c193066600dc00b80332da2012a01bc193006e5b440264037ad9e064a017c02f03261ef41238067045a4202017c073032600dc1998049020e167401787bd048e032c0bd849902020bbc39e8e4b000e1b42039c193006e0ccca368499011e0c5a02cc193011e0ccc18b4037869616740c9821901b200bc1238049020e14dc01f8059006e052c170949706de50b2024c54501521ada017c34b010e11bc0e6402782a60ddc0c0402590aa0472002c7bd004e00940028127048e061a002c02f000a34b2017c2ed004b0464002c005015e009c3de8127009201fc09087bd02b656f404c8e032136009486a80a1017a03042d1802f00e503061788484817b1d0c0d681dd0ef101fe101804980fe01245fe407f809202bc49488d525fe234c05c8595024201fc62084dd2be62b2c2b39297040901fe2ca820e8093098405740058b2a03a403f8e5911aa4bfc02487bd02421ebc0b987c50e7a1cd40938005060d02be074807f0a760124090826d048e05640c4407f97fa0126024819b00da03a42ca81211252235446c88a31202031402a86b91a1e157c0e3845f013a4dec22084328093048407485951cb22364480806d015d009e2ca81210f7a0124013807100fe09140748e5911b22404057c15900a901fe12280490f7a009c16e8b5700e20dc403f404982421ef4093828901d201241018489013316540748e5911aa048477b40498f7a001c002c0ff000a06c490f402785ba0264199802702e607cc49788870092019c17b81dd0c4e0564696409997ea019c2ca812105ba091c0b688df11b2221c480839702f208ec1b286b9045a08e4133812b026901fe07482bc80e7158476f827d02e101ae05e852c8033038426382fa800f08b4003860f00fe148c149829104f601ac09380730e9e168c04c812b003200ba04cc091000a0ce404c4073800e01fc0be406b800e01fc0be800700fe05dc2b1806b1f65006600c80ee800b09f40508004805f18540d684e103e1001e03f806b04f60a440038157005e08b40688091035e1854337811c805f07f47bb919503aa43da003c07f052609ec0358073000e14ac03f80af06361fac0128017005e09f493f8069255e060c06040af85ea0a440398007057e03bc1618cc1015e16742e4815704ea074a057c18b039d01ce03f813f00e6591c1e281ad080207bc010921b243e048c116918e80e704fc1e280ae800f148c116825f000e04c409b8139005e09ec0398b1301830e9406b86de80e715b42bf94d4800f00bc03f8bc10d5a0a4c2b6851b09c213942bd857f035a001c3b0831908ba08b4100807280ff1d5c3ac87930f2a148c3cb80e7021a08b40dd80c1018e1674981816303e202d49dd807e821b039c29187890f2e1e4c3ca87d502c1039e3ac829105ee1e4c3ca879701ce3bec70f81bd2d8e390a073c1bb01cd031e08680c080ff039c05a80c702c605bc03f843b01c2096203fc13d0872119c091807e821b09f408641e78c2a04720f2c4cf0b52095a0e9c2d3232a43dc0e981bd2245074e169919521ee3a4c74a826303a645b2076c4c701d9002e005838707ae11e20cfc7550f41010605584c70081061e116916c829b08b47b7410fa2ca1a7c365410d84ee0284070848e80830384094403581c209da009c0111252237c44385e9054a08e2008c01300220b7c0f3803e802722fc01f80170696021c008836f048e0b844088397006a21f49c28235098e043a008c0110026021c00b88be8027052c008808700264d3c083853102260ac412380210696155c3b782fd01e21d548738187033e0102047c21d007d01062d485b526960aac02e86810aae4b5c31e8188802700440a6808f00260d2a019c15306d60792009c017021a044c01084fb01e2093cb0b804111be017c40f81d916c10046019834b00260a1408d824700ce08b4008428584fa052c0bac14905ee1d545e792d707ae0e1c1db835b0555004e1a5814b24ca00d2000c013000101e603c8000804f009c000409982ea0002039c001013201ca02bc057000101f603e800080b7016c000428181320ea207bc0f7000109f604c82f9000109de000809905d109d604c91aa84e7110c00040cb81960002094c09902510306060800082d305a4000427181320b8a137c099089903b604c80ec81eb03d4000426789c6000212fc00101320b3212cc2c70001003604c800c84a70264aef418983120002127c09905a9093604c91e88497093c000417f82fe000208fc11f0001091604c91ec84870a3c000423f81323f8a11dce23000108d62558000846702644ba423181321b1a116c305000108a654b8000843b0264146421b80020264142421596d20002109cfdf0001083e7ec800084170f6c00042099d860002100c275000107de139800083e72a7400041f18002026412f41e7894e00020f2c395000106060c0800083bf0264129800083bb000404c821c83b7026455641d9aade00020e5cce90001072633880008387000404c820a814b029400041c1908200020dfcbdd000106ee04c88a0836702640fb8000836302648e541ad813207cc00041a1813207c4000419b90e200020cbca75000105f60f2800082f3387400041738c9e) (q (ReplayFast.packedGroup 6 0x29401bc00d0022183c01680df00620184123863d013a032440f890700f61ae4191844b0036025405585b308c203b402980b0806316cc00c802d01c208f40188423084a01a400680110c7a017c00b80df048e02ec0e3803702ce04b409c895b040e184c037918f023e05a201bc00d0022005c02f80df048e02ec0e38167025a04e44ad806f0a5a56ec151878702fd00ce00680050022091c0194031801a0014008802d047a005c0708247003200c401d8281006e04a402f8033838e2d2a018c00d000a00449d48017048e006401889651696001c0e3805f01c500c612a802d805a00cc04a8031010a020c9d44031801a0044002802d01e23a2400c80330086005c06f824700622cf41e6870f2052461488581fd041a454c9078889108e21dc19d830d018647f2018c00d0022091c0184043801a004400b80df048e09bc1038e89230a0f340188b3c806700b400c800d0022001400b8247169600c603281c6805b003400880df048e3304032814c805705540ad81d7036a03ec04a8283012d006600880df0176059c019802d003208b40068011000a037c12386cb1d02462c80e8003230a0f042298457005607d489e8031176a2372018c00d032216bc0a983150062227c051809f1072085c97e885902121ffa019c939005900c600685af02a6315418a8ee0805b08b40088005001a00b406f80bb048e16cc3658e8321e600c4095800d0022185c06f82470b6602cc2d180f902ce058c3ef821b0f9e463a016c005001a004400c80df0176091c2d7822d0d96461487983c10c1606340168033025644f40b3901d0cfa210c4238849255a209443b889106760dac0a983150e6e027c46481e90212111497e8839107a594440d83d50b9e0392019c011000a003406f8247045a43cc74186cb017616cc018d18b0122006c0b3816302de4074444884710ee07e419d4019806200640198043045a0044006800501be091c365918505ce43ca021c22d0022003401980df0176091c8c283c12c16006c0b3893915ba07d40a8814f016240748c5911d227a010c015818f1f8500ce006801101be054cb054019814e0062018c3cb001a004406f960b0ebe15742b288a480330044006824701be08b47f44005801a00443de8121000a16c40398071045a037c2ce803302b60064050918b1d0606ca00cc011001a00cc0ad80050b3a01cc06f822d00e216c409087bd0062462c74191852552077c0f38edf009e00641e68b45014e0dc434b8074809f0044006822d006201cc03880df016e1aac7f44031802201cc0cd8031016e2cec006822d00e600141f285d480630044006803302b600142ce801701be08b403980710b6204843de84c70062171cb558e932552077c660813c80630044006803302b600142ce822d00e601c42d881210f7a41ec6e992a903e2077c7868201000a16740198219002e08b403984610062013c1134075802e4a2c55d40738022037c0068011000a04840398247045a5aaa039c7bd038601cc116800d000a01dc12380750c2e186442983330102210c95680871c8204ac03f4087800a466c2e3918c8103001404085c7230a19f48794081a30e19f487b407fa1ba001203bc7bd00fd01d601987bd023a056c0e185ef0ce601da019c011001a091c199817303da5af2002c0050f7a03d2012cae701022cd2002c7bd00ce00440068333000a056c03a83030066004400681210f7a084411c920d04460092019c00d00ea091c19987bd006501d6008800d048e04840c5807480ff068400f40758ff64352039c66d00390036116800c80c3004406f810280a301d40b38146801b0144061800c80b324a4008400d80220034030805900e60464074805103f601b406781a904a239ec28482d9076501ce932800c80c300440288061002e07ec1d981a904a201b40828153037e124c06f8027098e45ea030c15700c2004409087d880c3004408c80e900c2460c8bd83c722fd01860f6805080b7019c8c7405980b201440ce805102ae07ec0d4829480b307ec0d3857480a30044028811904a2037c04a8017076601643ec8595024200340fd81c90d360d941bc81a50ae90166028800d028a0462028c1fb002224a446f881f04a203a40e4400d80220944101800d046203a429d810b2bee235446f9261103e014402c85a903c6088406c802f0e6a072450e8255060d016600882310b6a00143ec4051840608c4128810b036d00be00885b5005d003611885b500ba0044101823101d214ecafb88d504a2042c2c6800d02a616bc1d9850901760bfc6fe830f061a028444f906b217e114c09590d4801b00441018251002e00340ff853b0426230c16d801104060944ade8198801b003400882030136094400b95bd00b500360088251002e07fc10195bd06620034244947b00a203641a64051802216a40e0873508d500d613e8034809b00441ba95611251012e26087510555012613e80d304ed011631d888f042100fe08b80a1087500f600880df0496055c03084a3123500be075827d017500460c9802f002100de11e8270805f00bc01f403381e2148c0898045040a0b04116800303463a4c7448761048606b40fb80b4805f00bc0788033006e01141a54037809200dc010803d00a100de01b88be809300dc45f858f041e0742017c02f006e062a01ec19317b2237c40f875e806f) (ReplayFast.packedGroup 6 0xc2c009918f22c2028470a8b4504f60d12009c0010006002c01f80210fba2d5c4b68969015201f401e8033006e22243b3876511cd003600081570042003400996b31c9600540fe81b8802b000401081ed2d690036001800102ae008415a81e3025607f410f85c70019004e00580090086003a008c00102ae00841e4400f83da2ff45ab800b000204140a9802700e2001c68740098006005400040058002166c00140018016004c0108001000a002c0098009008230f2004c00b0002004c1358157003a21f405c808100322b9a000c003002e075c0ae825d00060044046801704560a2c2d481d700961d54159800f02b6096c0048000801f004400581570042005c04583d7198209f435a40018006002c008801702ba133c04685a903ae012c3aa84f702b6025401082b7088e14440a4847f0092018c0008f7f001e094a00cc00b00da007443e80b928be2d3200bc2450016005c0108013000b001404d8b00802f00440ab805d0316005a009c0110006055c030818b04fa004c00b817500b9005e00187fb043d004e008818b02ae030c0f680188023046c005c011001628e2008c00b0006004400b934f167a007c0008b350026017c00d8047010d004e00180170022007c000801315f6256c9a78b3d01e2055c01081112c2e2d2429a81cb02b2246c480802500f5007e00b801112b604440018017006a09f411e80a1003610ec31e801100262bec9a78b3d01e2585c5a485352822247c443809f15cd006e00b801112b6004c57d81570042017c03487ef019a036c40d803b110601fa009c0170022256c0788155002609f411e80ad00d21fba009c00302be005c0088ae7003e000401440118006004c0eb808d00aa05b446988ad02ae03742d4801b00224d3c0af80db0fde076c052960d00be02740028af915ee028c1ff823d087638f4b30401b8006004c0af800515b5004e0788013005e0504016813b003500b600b8013005e00b4b1d81470aae08f404281ed018609f402e8088805f01540b688df110e055c16e801d05ea09aa016c519025e050400d401382ae004c089823704d6006611690728027005c06e80bb04fa08f40ab80f10286017c052400b8016004c00c802d006201345d88003006203c4017875501861a9a017c03100b2234c05c8077005e08f418e93c0805f09f4017800101060f8a018c00302be00c404980030aae02340ab805911be221c00e82dd003500c600185a9000a2eb408581ea8037055c04a801b0222029402f8050805b296c00cc01300b2237c40f80dd0391004e0058019002500a611481650186008413b920480332fd400c80030186054c1228091009e03c43aa86a718790066001806f005221f405c9489003100a6001807f0033057c61e40139582002e00180170b3616d403a80130156001c05b816507ea08fc3ee8019011a075c117800b0096133c0cf8ffd03ca0fbc0224019800616d400b8013000e08fc3ee83f5016e01d418f40138006005c00993850142000c2d08a5b1576029c0328078802716d400b823e800f131c00040038032000c05f800704fa000405b809700ce4022003c003017e00a4031801303b2001a009c81501720264003400380260084001808f02ca02dc04b873e8053005c0144013845a000c009815704ee016a009c0dd006200b2006c10f0019001600280130019008e011800c815303dc006401184e60042052c1c70021028e1348010813f0904006409b8356003204cc4dd0019025e0028248812708e40064091842a0032047c0050411021e23b8010810756f40084081a68e003203fc5e9001901de62a800c80eb49ac0064073822a0042038c1bf002101be623800c80d7065c0084065879a004202bc453002101562c6801080a70e2c006404f85be0032021c2ef00190106170800c807f0dac006403b86ce003201cc457002100de099801080670494008403181e60042016c0051a0d00a60028acc803f0da4006401d872e003200cc00517fd001e0028b588007000c00084c701c208b40338011001a00141239081031608f401f805f0e3e071c8b6824d05be505461d4003845a00340088005003602540008363083e0b4c31e8247098e03842d9825f00062d2c019858d02da157c46c890102d615ec22585a71d120444028801f168614b40038167032a049c1a240038c7a000c008800d000a000412384c709321ae403d890526a22074494875f17e5000e001800106c60b4c26380e10b66024c9bc8019001a004400282470abe029c01c801f175e062c0b395bd030a2fea00cc00504be09340ca806b003d000e0068011000a00041b18247098e126404e80c90abe20545a5824d13fe02e45f08c3b055a1dbc21f8067045a3a4a000c005003200b4070803100c200a40558167012a00744b28001000600dc9518bc104e1000e000802d006201842308224800300340088005003200744b2802d0062018401481670156167422480e101be091c2d9843d085e1ae42bd8441089600ec11282fb00be0f2c00180cd102e228c22d859116864a8c1ef800700ae000411987ef01aa0a6201dc011000a00340188019003a037c123863d00f6241440e85a701990076016803100c2010401d843d085e12b4225801c80770044006802d00620184020863d270a037c123809d0192207c483807b00aa1ae434083230fe6))) (q (ReplayFast.packedGroup 3 0x55c010800f003a21f426480b900c6515c00383e2801f0b741088003011a00aa006c0c3000b00040ab8021001a004c002886f0022014c18596b304f245840e285c720d900160068005001e059c85a400f83da004a002c0050006002c00087dd00260054011800e802b000c000800b00421a043ee80a916ad0016001800100161f74009800d000a02842e381fd071e0a1c13c82ab002a1eb402180171bc642a4857803900ae20bc5ab40178002000c3ee8e54800b0014000800d02ce032a009c003052e000c00881e101250036001800d0026075c15a82c5025609ec1324013800200340ab8021045a21bc80f8011007e) (q (ReplayFast.packedGroup 1 0x10c020800900562bf2000c001001600840ab800506ca00742648063000e21f4456800f16762bb4355806a801f000c000800b001a0514039800506ca) (ReplayFast.packedGroup 0 0x1800b001a0234007800105ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39244 : (runProg 6 (evenMask 217) (s39244,get4 s39244 0) p39244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h63 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,(R Z7157 u64 64),(R u1 Z4 1)⟩,⟨(R u70 Z1127 70),Z4704,(R Z7802 u64 64),(R u70 Z1127 70)⟩,⟨Z1837,Z5653,Z1837,Z1837⟩,⟨(R u49 Z2527 49),(R (R Z6291 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3616,(R (R Z7342 u16 16) u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1340 90),Z5010,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2028,Z5744,Z2028,Z2028⟩,⟨Z2734,Z6469,Z2734,Z2734⟩⟩,⟨⟨(R u90 Z505 90),Z3829,Z7456,(R u90 Z505 90)⟩,⟨(R u90 Z1452 90),(R (R (R Z5257 u63 63) u79 79) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2213 43),Z5838,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2875,(R Z6698 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z750,(R (R (R Z4418 u63 63) u87 87) u127 127),Z7664,Z750⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5473 u22 22),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 Z2325 109),Z6116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3076,Z6834,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z35,Z3412,Z7253,Z35⟩,⟨Z1155,(R (R Z4923 u79 79) u87 87),(R Z7841 u64 64),Z1155⟩,⟨Z1874,Z5681,Z1874,Z1874⟩,⟨(R u49 Z2576 49),(R Z6348 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3671,(R Z7365 u16 16),(R u8 Z303 8)⟩,⟨(R u90 Z1358 90),Z5029,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u8 Z2053 8),(R (R Z5767 u63 63) u127 127),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2773,Z6510,Z2773,Z2773⟩⟩,⟨⟨(R Z586 u16 16),Z3866,Z7509,(R Z586 u16 16)⟩,⟨Z1506,(R Z5280 u79 79),Z1506,Z1506⟩,⟨(R u107 Z2235 107),Z5860,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2891,(R Z6766 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u90 Z926 90),Z4543,Z7693,(R u90 Z926 90)⟩,⟨Z1658,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1658,Z1658⟩,⟨(R u109 Z2361 109),Z6156,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3099,Z6857,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R Z7305 u16 16),(R u65 Z71 65)⟩,⟨(R u8 Z1209 8),(R Z4960 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1890,(R (R Z5706 u63 63) u127 127),Z1890,Z1890⟩,⟨(R u20 Z2646 20),Z6396,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u8 Z363 8),Z3715,(R Z7383 u16 16),(R u8 Z363 8)⟩,⟨Z1394,(R (R Z5050 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2076,Z5792,Z2076,Z2076⟩,⟨Z2810,(R Z6566 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z612,Z4116,Z7583,Z612⟩,⟨Z1547,(R Z5300 u79 79),Z1547,Z1547⟩,⟨(R u43 Z2251 43),Z5970,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2968 u26 26),Z6783,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4587 u63 63) u127 127),Z7750,(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5544 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2478,Z6214,Z2478,Z2478⟩,⟨Z3176,(R Z7053 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3553,(R Z7322 u16 16),(R u20 (R u8 Z158 8) 20)⟩,⟨(R Z1278 u26 26),Z4993,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z1968 u6 6),Z5726,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R Z2680 u84 84),Z6434,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z483 u26 26),Z3765,Z7402,(R Z483 u26 26)⟩,⟨Z1419,(R (R Z5226 u79 79) u87 87),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5816 u63 63) u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z6620,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z698 78),(R Z4240 u79 79),(R Z7642 u64 64),(R u78 Z698 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z5429 u22 22) u87 87),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2308 45),Z6000,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2993,Z6810,Z2993,Z2993⟩⟩,⟨⟨(R u20 Z1015 20),(R (R Z4646 u63 63) u127 127),Z7776,(R u20 Z1015 20)⟩,⟨Z1772,(R Z5570 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z6260 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3304,Z7099,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R Z7162 u64 64),(R u65 Z20 65)⟩,⟨Z1134,(R (R Z4708 u63 63) u127 127),Z7808,Z1134⟩,⟨Z1856,Z5657,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6300,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,(R (R Z7352 u16 16) u64 64),(R u65 Z231 65)⟩,⟨(R u90 Z1344 90),Z5015,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2035,(R (R Z5749 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2748,Z6476,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z525 43),Z3842,(R Z7467 u64 64),(R u43 Z525 43)⟩,⟨Z1466,(R Z5263 u79 79),Z1466,Z1466⟩,⟨(R u43 Z2222 43),(R (R Z5846 u63 63) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R Z6732 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z822,Z4492,Z7673,Z822⟩,⟨Z1625,(R Z5483 u22 22),Z1625,Z1625⟩,⟨Z2329,Z6124,Z2329,Z2329⟩,⟨Z3082,Z6842,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,Z7272,(R u1 Z43 1)⟩,⟨Z1160,(R Z4928 u79 79),(R Z7847 u64 64),Z1160⟩,⟨Z1878,Z5687,Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z6358,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3677,(R Z7370 u16 16),(R u8 Z309 8)⟩,⟨Z1362,(R (R Z5035 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u8 Z2058 8),Z5775,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2777,Z6526,Z2777,Z2777⟩⟩,⟨⟨(R Z590 u16 16),Z3875,(R Z7530 u64 64),(R Z590 u16 16)⟩,⟨Z1514,(R (R (R Z5284 u63 63) u79 79) u127 127),Z1514,Z1514⟩,⟨(R u107 Z2239 107),(R (R Z5865 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R Z6770 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z962,Z4556,Z7723,Z962⟩,⟨Z1663,(R Z5525 u87 87),Z1663,Z1663⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6166 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3103,Z6864,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R Z7309 u16 16),(R u1 Z101 1)⟩,⟨(R u20 Z1219 20),(R (R (R Z4965 u22 22) u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z1918 109),Z5714,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2659,Z6404,Z2659,Z2659⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z3724,(R Z7388 u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1399,Z5054,Z1399,Z1399⟩,⟨Z2081,Z5799,Z2081,Z2081⟩,⟨(R Z2834 u127 127),Z6578,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z616,(R (R Z4120 u63 63) u127 127),(R Z7596 u64 64),Z616⟩,⟨(R u90 Z1552 90),(R Z5304 u79 79),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u107 Z2271 107),Z5978,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2973,Z6789,Z2973,Z2973⟩⟩,⟨⟨(R u20 Z999 20),Z4604,Z7754,(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5549 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,(R Z6234 u16 16),Z2482,Z2482⟩,⟨(R Z3182 u64 64),(R Z7057 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3572,(R Z7330 u16 16),Z176⟩,⟨(R u90 Z1284 90),Z4997,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u70 Z1982 70),Z5730,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2688 49),Z6442,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3793,Z7407,(R u90 Z488 90)⟩,⟨Z1423,(R (R Z5232 u79 79) u87 87),Z1423,Z1423⟩,⟨Z2155,Z5823,Z2155,Z2155⟩,⟨Z2859,Z6638,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z709 78),(R (R (R Z4249 u63 63) u79 79) u127 127),Z7648,(R u78 Z709 78)⟩,⟨Z1574,(R Z5449 u22 22),Z1574,Z1574⟩,⟨(R u45 Z2312 45),Z6007,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),Z6819,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z1065 u22 22),Z4676,Z7782,(R Z1065 u22 22)⟩,⟨Z1779,(R Z5574 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R Z6266 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3308,Z7112,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R Z7172 u64 64),(R u65 Z25 65)⟩,⟨(R u70 Z1140 70),(R (R Z4718 u63 63) u127 127),(R Z7822 u64 64),(R u70 Z1140 70)⟩,⟨Z1862,Z5661,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6312,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3639,(R Z7356 u16 16),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1348 90),(R (R Z5020 u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2044,Z5755,Z2044,Z2044⟩,⟨(R Z2759 u22 22),Z6486,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u107 Z547 107),Z3854,Z7479,(R u107 Z547 107)⟩,⟨Z1471,(R (R (R Z5267 u63 63) u79 79) u127 127),Z1471,Z1471⟩,⟨(R u107 Z2226 107),(R (R Z5852 u63 63) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2883,Z6739,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4512 u63 63) u127 127),Z7678,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1636,(R Z5497 u22 22),Z1636,Z1636⟩,⟨(R u45 Z2334 45),Z6134,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,Z6846,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,(R Z7296 u16 16),(R u65 Z63 65)⟩,⟨Z1164,(R Z4932 u79 79),Z1164,Z1164⟩,⟨Z1882,Z5695,Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6368,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3683,(R Z7374 u16 16),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1385,(R (R Z5041 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u8 Z2062 8),Z5779,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2782,Z6540,Z2782,Z2782⟩⟩,⟨⟨Z599,Z3881,Z7541,Z599⟩,⟨Z1519,(R Z5290 u79 79),Z1519,Z1519⟩,⟨(R u43 Z2243 43),Z5869,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R Z6774 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4570,Z7736,(R (R Z985 u84 84) u87 87)⟩,⟨Z1669,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6180,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3137 109),Z6871,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R Z7314 u16 16),(R u65 Z118 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z4972 u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,⟨Z2666,Z6414,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R Z7392 u16 16),(R u1 Z414 1)⟩,⟨Z1407,(R (R Z5213 u22 22) u79 79),Z1407,Z1407⟩,⟨Z2089,Z5807,Z2089,Z2089⟩,⟨(R (R Z2838 u87 87) u127 127),Z6588,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4210 u79 79),(R Z7611 u64 64),(R u45 Z633 45)⟩,⟨(R u90 Z1556 90),(R Z5308 u79 79),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2275 107),Z5986,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2983,Z6796,Z2983,Z2983⟩⟩,⟨⟨(R u20 Z1003 20),Z4616,Z7759,(R u20 Z1003 20)⟩,⟨Z1749,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1749,Z1749⟩,⟨Z2486,(R Z6242 u16 16),Z2486,Z2486⟩,⟨Z3206,(R Z7062 u16 16),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3591,(R Z7334 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨Z1293,(R (R Z5001 u63 63) u127 127),Z1293,Z1293⟩,⟨Z1990,Z5736,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z6452,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3814,Z7426,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u20 Z1433 20),(R Z5248 u79 79),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨Z2177,Z5829,Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R Z6670 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4328 u22 22),Z7654,(R u78 Z713 78)⟩,⟨Z1580,(R Z5454 u22 22),Z1580,Z1580⟩,⟨(R u109 Z2316 109),Z6014,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),Z6824,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z1089 u87 87),Z4686,(R Z7790 u64 64),(R Z1089 u87 87)⟩,⟨Z1784,(R Z5578 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6276 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3312 u127 127),Z7135,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3394,(R Z7186 u16 16),(R u65 Z29 65)⟩,⟨Z1151,(R (R Z4726 u63 63) u127 127),Z7834,Z1151⟩,⟨Z1867,Z5669,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6332,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3653,(R Z7360 u16 16),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1354 90),Z5025,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2049,Z5761,Z2049,Z2049⟩,⟨Z2764,Z6496,Z2764,Z2764⟩⟩,⟨⟨(R Z559 u79 79),Z3861,Z7503,(R Z559 u79 79)⟩,⟨Z1489,(R Z5274 u79 79),Z1489,Z1489⟩,⟨(R u107 Z2230 107),(R (R Z5856 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2887,Z6754,Z2887,Z2887⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4524,(R Z7684 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5502 u22 22) u63 63) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z6146,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3095,Z6851,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3462,(R Z7301 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1168,(R (R (R Z4936 u63 63) u79 79) u127 127),Z1168,Z1168⟩,⟨Z1886,Z5699,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6384,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3707,(R Z7378 u16 16),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1390,Z5045,Z1390,Z1390⟩,⟨Z2066,(R (R Z5787 u63 63) u127 127),Z2066,Z2066⟩,⟨Z2787,Z6554,Z2787,Z2787⟩⟩,⟨⟨Z608,Z4092,(R Z7560 u64 64),Z608⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5296 u79 79),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),Z5960,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R (R Z6778 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u20 Z991 20),Z4582,Z7742,(R u20 Z991 20)⟩,⟨Z1673,(R Z5538 u87 87),Z1673,Z1673⟩,⟨(R Z2457 u16 16),Z6194,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3151 109),Z6876,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R Z7318 u16 16),(R u65 Z128 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4977 u87 87),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1964,Z5722,Z1964,Z1964⟩,⟨(R Z2676 u84 84),Z6422,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z459,Z3761,(R (R Z7396 u16 16) u64 64),Z459⟩,⟨Z1411,(R (R (R (R Z5221 u22 22) u63 63) u79 79) u127 127),Z1411,Z1411⟩,⟨(R Z2099 u72 72),Z5811,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2843,Z6604,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4232 u79 79),Z7623,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1560,(R (R (R Z5312 u63 63) u79 79) u127 127),Z1560,Z1560⟩,⟨Z2294,Z5991,Z2294,Z2294⟩,⟨(R u90 Z2988 90),Z6802,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u20 Z1007 20),Z4630,(R Z7767 u64 64),(R u20 Z1007 20)⟩,⟨Z1768,(R Z5564 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R Z6253 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3210,(R Z7066 u16 16),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3604,(R Z7338 u16 16),(R u1 Z206 1)⟩,⟨(R u90 Z1336 90),Z5005,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2020,Z5740,Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z6460,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3820,Z7444,(R u90 Z501 90)⟩,⟨Z1445,(R Z5252 u79 79),Z1445,Z1445⟩,⟨Z2203,(R (R Z5834 u63 63) u127 127),Z2203,Z2203⟩,⟨Z2871,Z6682,Z2871,Z2871⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4365 u22 22) u63 63) u127 127),Z7660,(R Z746 u16 16)⟩,⟨Z1589,(R Z5460 u22 22),Z1589,Z1589⟩,⟨(R u109 Z2321 109),(R Z6028 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z6829,Z3067,Z3067⟩⟩,⟨⟨(R Z1094 u87 87),Z4694,(R Z7795 u64 64),(R Z1094 u87 87)⟩,⟨(R u107 Z1818 107),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R Z6284 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3316,(R Z7144 u64 64),Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z7159,(R u1 Z12 1)⟩,⟨Z1128,(R (R Z4705 u63 63) u127 127),Z7803,Z1128⟩,⟨Z1849,Z5654,Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R Z6292 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3617,(R Z7344 u16 16),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u90 Z1341 90),(R (R Z5011 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2029,(R (R Z5746 u63 63) u127 127),Z2029,Z2029⟩,⟨Z2737,Z6470,Z2737,Z2737⟩⟩,⟨⟨Z512,Z3830,Z7457,Z512⟩,⟨(R u90 Z1455 90),(R Z5258 u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2214 43),Z5840,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,(R Z6700 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z815 78),(R (R (R Z4420 u63 63) u87 87) u127 127),(R Z7666 u64 64),(R u78 Z815 78)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5475 u22 22),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3077 u64 64),Z6839,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R Z7256 u64 64),(R u1 Z37 1)⟩,⟨Z1156,(R Z4925 u79 79),(R Z7842 u64 64),Z1156⟩,⟨Z1875,Z5682,Z1875,Z1875⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3672,(R Z7366 u16 16),(R u8 Z305 8)⟩,⟨(R u90 Z1359 90),Z5031,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2054,Z5768,Z2054,Z2054⟩,⟨Z2774,Z6514,Z2774,Z2774⟩⟩,⟨⟨(R Z587 u16 16),Z3868,(R Z7511 u64 64),(R Z587 u16 16)⟩,⟨Z1507,(R Z5281 u79 79),Z1507,Z1507⟩,⟨(R u107 Z2236 107),(R (R Z5861 u63 63) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2892,(R Z6767 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u90 Z927 90),Z4546,(R Z7704 u64 64),(R u90 Z927 90)⟩,⟨Z1659,(R Z5521 u87 87),Z1659,Z1659⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6160,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3100,Z6858,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R (R Z7306 u16 16) u64 64),Z88⟩,⟨Z1210,(R Z4961 u22 22),Z1210,Z1210⟩,⟨(R u45 Z1892 45),(R (R Z5707 u63 63) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u20 Z2647 20),(R Z6398 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u8 Z372 8),Z3716,(R Z7384 u16 16),(R u8 Z372 8)⟩,⟨Z1395,Z5051,Z1395,Z1395⟩,⟨Z2077,Z5794,Z2077,Z2077⟩,⟨(R Z2813 u63 63),(R Z6568 u64 64),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z613,(R (R Z4117 u63 63) u127 127),(R Z7587 u64 64),Z613⟩,⟨(R u78 Z1548 78),(R Z5301 u79 79),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2252 43),Z5972,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2970 u26 26),Z6784,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4588 u63 63) u127 127),Z7751,(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5545 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2479,Z6218,Z2479,Z2479⟩,⟨Z3178,(R Z7054 u16 16),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3557,(R Z7323 u16 16),(R u8 Z159 8)⟩,⟨(R Z1279 u26 26),Z4994,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z1969 u6 6),Z5727,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2681,Z6436,Z2681,Z2681⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3767,Z7403,(R (R Z484 u14 14) u26 26)⟩,⟨Z1420,(R (R Z5227 u79 79) u87 87),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5818,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,Z6624,Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4244 u79 79),Z7644,(R u78 (R u70 Z699 70) 78)⟩,⟨(R u78 Z1565 78),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2309 45),Z6002,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,Z6811,Z2999,Z2999⟩⟩,⟨⟨Z1042,(R (R Z4648 u63 63) u127 127),Z7777,Z1042⟩,⟨Z1774,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z6261 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3305,Z7109,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R Z7166 u64 64),(R u65 Z21 65)⟩,⟨(R u70 Z1135 70),Z4712,(R Z7811 u64 64),(R u70 Z1135 70)⟩,⟨Z1858,Z5658,Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6302,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R Z7353 u16 16),(R u65 Z232 65)⟩,⟨(R u90 Z1345 90),Z5017,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2038,Z5750,Z2038,Z2038⟩,⟨Z2751,Z6478,Z2751,Z2751⟩⟩,⟨⟨(R u43 Z530 43),Z3845,Z7468,(R u43 Z530 43)⟩,⟨Z1467,(R Z5264 u79 79),Z1467,Z1467⟩,⟨(R u43 Z2223 43),(R (R Z5849 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,Z6733,Z2880,Z2880⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z4494,Z7674,(R (R Z828 u72 72) u79 79)⟩,⟨Z1626,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1626,Z1626⟩,⟨(R u45 Z2330 45),Z6126,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3083,Z6843,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R Z7293 u16 16),(R u1 Z44 1)⟩,⟨Z1161,(R Z4929 u79 79),(R Z7850 u64 64),Z1161⟩,⟨Z1879,(R (R Z5692 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z6362,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3679,(R Z7371 u16 16),(R u8 Z310 8)⟩,⟨Z1365,Z5036,Z1365,Z1365⟩,⟨(R u8 Z2059 8),Z5776,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2778,(R Z6532 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z591 u16 16),Z3876,Z7534,(R Z591 u16 16)⟩,⟨Z1515,(R Z5287 u79 79),Z1515,Z1515⟩,⟨(R u107 Z2240 107),Z5866,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R Z6771 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z982,Z4558,(R Z7729 u64 64),Z982⟩,⟨Z1664,(R Z5527 u87 87),Z1664,Z1664⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6168 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3104,(R Z6868 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R Z7310 u16 16),(R u65 Z115 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R Z4968 u87 87),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u109 Z1930 109),Z5715,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3733,(R Z7389 u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1400,(R (R Z5055 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2083,(R (R Z5801 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R Z2835 u87 87) u127 127),Z6582,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z617,(R (R Z4196 u22 22) u79 79),Z7601,Z617⟩,⟨(R u78 Z1553 78),(R Z5305 u79 79),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2272 107),Z5980,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2976 90),Z6791,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u20 Z1000 20),Z4608,Z7755,(R u20 Z1000 20)⟩,⟨Z1731,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1731,Z1731⟩,⟨Z2483,(R Z6236 u16 16),Z2483,Z2483⟩,⟨Z3188,(R Z7059 u16 16),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z182,Z3575,(R (R Z7331 u16 16) u64 64),Z182⟩,⟨(R u90 Z1286 90),Z4998,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u70 Z1984 70),(R (R Z5731 u63 63) u127 127),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2694 49),Z6444,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3810,(R Z7410 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u20 Z1430 20),(R (R Z5233 u79 79) u87 87),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2174,Z5826,Z2174,Z2174⟩,⟨(R Z2861 u64 64),Z6646,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z710 78),(R (R (R Z4250 u63 63) u79 79) u127 127),Z7649,(R u78 Z710 78)⟩,⟨Z1575,(R Z5451 u22 22),Z1575,Z1575⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3028 107),Z6820,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z1067 u22 22),Z4680,Z7783,(R Z1067 u22 22)⟩,⟨Z1780,(R Z5575 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z6270 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3309,Z7116,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R Z7174 u16 16),(R u65 Z26 65)⟩,⟨Z1143,(R (R Z4720 u63 63) u127 127),(R Z7829 u64 64),Z1143⟩,⟨Z1863,(R (R Z5662 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6316,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3641,(R Z7357 u16 16),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1349 90),Z5022,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2046,Z5758,Z2046,Z2046⟩,⟨(R Z2760 u22 22),(R Z6490 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u107 Z548 107),Z3858,(R Z7482 u64 64),(R u107 Z548 107)⟩,⟨Z1474,(R Z5270 u79 79),Z1474,Z1474⟩,⟨(R u107 Z2227 107),Z5853,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2884,Z6742,Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4514,Z7679,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5498 u22 22) u63 63) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),Z6136,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3091,(R Z6847 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,(R Z7297 u16 16),(R u65 Z64 65)⟩,⟨Z1165,(R Z4933 u79 79),Z1165,Z1165⟩,⟨Z1883,Z5696,Z1883,Z1883⟩,⟨(R u113 Z2613 113),Z6372,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3684,(R Z7375 u16 16),(R (R Z348 u72 72) u79 79)⟩,⟨Z1387,Z5042,Z1387,Z1387⟩,⟨Z2063,Z5780,Z2063,Z2063⟩,⟨Z2783,Z6546,Z2783,Z2783⟩⟩,⟨⟨Z602,(R Z4056 u79 79),(R Z7545 u64 64),Z602⟩,⟨Z1523,(R (R (R Z5291 u63 63) u79 79) u127 127),Z1523,Z1523⟩,⟨(R u43 Z2244 43),(R (R Z5870 u63 63) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,(R Z6775 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z986 u84 84),Z4572,Z7737,(R Z986 u84 84)⟩,⟨Z1670,(R Z5532 u87 87),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6182,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3139 109),Z6872,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3515,(R Z7315 u16 16),(R u65 Z125 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z4973 u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨Z2668,Z6416,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R Z7393 u16 16),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5215 u22 22) u79 79),Z1408,Z1408⟩,⟨Z2092,Z5808,Z2092,Z2092⟩,⟨(R (R Z2839 u87 87) u127 127),Z6594,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4212 u79 79),Z7612,(R u45 Z634 45)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R (R Z5309 u63 63) u79 79) u127 127),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u107 Z2276 107),Z5988,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,Z6797,Z2984,Z2984⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4618 u63 63) u127 127),(R Z7762 u64 64),(R u20 Z1004 20)⟩,⟨Z1754,(R Z5559 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R Z6246 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3207,(R Z7063 u16 16),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3598,(R Z7335 u16 16),(R Z191 u84 84)⟩,⟨Z1306,Z5002,Z1306,Z1306⟩,⟨Z1996,(R (R Z5737 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z6454,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3816,Z7428,(R u78 Z498 78)⟩,⟨(R u90 Z1440 90),(R Z5249 u79 79),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2178,Z5830,Z2178,Z2178⟩,⟨Z2867,Z6674,Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4340 u22 22),Z7655,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1583,(R Z5455 u22 22),Z1583,Z1583⟩,⟨(R u109 Z2317 109),Z6020,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3045 107),Z6825,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z1090 u87 87),Z4688,Z7791,(R Z1090 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5579 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),(R Z6278 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3313 u127 127),(R Z7136 u64 64),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3395,Z7230,(R u65 Z30 65)⟩,⟨Z1152,(R (R Z4728 u63 63) u127 127),(R Z7836 u64 64),Z1152⟩,⟨Z1869,(R (R Z5671 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6336,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3654,(R (R Z7361 u16 16) u64 64),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1355 90),Z5026,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2050,Z5763,Z2050,Z2050⟩,⟨Z2769,Z6498,Z2769,Z2769⟩⟩,⟨⟨Z565,Z3862,Z7504,Z565⟩,⟨Z1490,(R Z5275 u79 79),Z1490,Z1490⟩,⟨(R u107 Z2232 107),Z5857,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2888,Z6758,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4532,(R Z7686 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,(R Z5503 u22 22),Z1654,Z1654⟩,⟨(R u109 Z2358 109),Z6148,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3096,Z6852,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3463,(R Z7302 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1201,(R (R Z4952 u22 22) u87 87),Z1201,Z1201⟩,⟨Z1887,Z5700,Z1887,Z1887⟩,⟨Z2626,Z6386,Z2626,Z2626⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3708,(R Z7379 u16 16),(R (R Z352 u79 79) u87 87)⟩,⟨Z1391,(R (R Z5046 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u8 Z2067 8),(R (R Z5788 u63 63) u127 127),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2797,Z6558,Z2797,Z2797⟩⟩,⟨⟨Z609,Z4098,Z7570,Z609⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z5297 u63 63) u79 79) u127 127),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2248 43),Z5962,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,Z6779,Z2952,Z2952⟩⟩,⟨⟨(R u20 Z992 20),Z4584,(R Z7747 u64 64),(R u20 Z992 20)⟩,⟨Z1674,(R Z5539 u87 87),Z1674,Z1674⟩,⟨(R (R Z2458 u16 16) u64 64),Z6198,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3153 u127 127),(R Z6877 u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R (R Z7319 u16 16) u64 64),(R u65 Z130 65)⟩,⟨Z1254,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1254,Z1254⟩,⟨(R Z1965 u6 6),Z5723,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2677 u84 84),Z6426,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z463,Z3762,(R (R Z7397 u16 16) u64 64),Z463⟩,⟨Z1412,(R (R Z5223 u79 79) u87 87),Z1412,Z1412⟩,⟨(R Z2100 u72 72),(R (R Z5813 u63 63) u127 127),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,Z6608,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4234 u79 79),(R Z7626 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1561 78),(R (R Z5419 u22 22) u87 87),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2299 45),Z5992,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2990 90),Z6804,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u20 Z1008 20),Z4632,(R Z7768 u64 64),(R u20 Z1008 20)⟩,⟨Z1769,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R Z6254 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3301,(R (R Z7067 u16 16) u64 64),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3613,(R Z7339 u16 16),(R u1 Z207 1)⟩,⟨(R u90 Z1337 90),Z5006,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2021,Z5741,Z2021,Z2021⟩,⟨(R u113 Z2725 113),Z6462,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3823,Z7448,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1446,(R Z5253 u79 79),Z1446,Z1446⟩,⟨Z2204,Z5835,Z2204,Z2204⟩,⟨Z2872,(R Z6686 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4368 u22 22) u63 63) u127 127),Z7661,(R Z747 u16 16)⟩,⟨Z1599,(R Z5461 u22 22),Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z6102,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z6831,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1122,Z4696,(R Z7796 u64 64),Z1122⟩,⟨(R u107 Z1819 107),(R Z5584 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),(R Z6286 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z7160,(R u1 Z18 1)⟩,⟨(R u70 Z1131 70),(R (R Z4706 u63 63) u127 127),Z7805,(R u70 Z1131 70)⟩,⟨Z1850,Z5655,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6296,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3618,(R Z7345 u16 16),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1342 90),Z5012,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2032,Z5747,Z2032,Z2032⟩,⟨Z2742,Z6472,Z2742,Z2742⟩⟩,⟨⟨(R u43 Z519 43),Z3831,(R Z7460 u64 64),(R u43 Z519 43)⟩,⟨Z1458,(R Z5260 u79 79),Z1458,Z1458⟩,⟨(R u43 Z2216 43),(R (R Z5842 u63 63) u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2877,(R Z6708 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z816 78),Z4470,Z7667,(R u78 Z816 78)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5478 u22 22),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2327 109),Z6120,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3078 u64 64),Z6840,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7261,(R u1 Z38 1)⟩,⟨Z1157,(R Z4926 u79 79),Z7843,Z1157⟩,⟨Z1876,Z5685,Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3674,(R Z7368 u16 16),(R u8 Z306 8)⟩,⟨Z1360,Z5032,Z1360,Z1360⟩,⟨(R u8 Z2056 8),Z5769,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2775,Z6516,Z2775,Z2775⟩⟩,⟨⟨(R Z588 u16 16),Z3873,Z7522,(R Z588 u16 16)⟩,⟨Z1510,(R Z5282 u79 79),Z1510,Z1510⟩,⟨(R u107 Z2237 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2893,(R Z6768 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4550 u63 63) u127 127),Z7706,(R Z932 u84 84)⟩,⟨Z1660,(R Z5522 u87 87),Z1660,Z1660⟩,⟨(R u109 Z2363 109),Z6162,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3101,(R Z6862 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R Z7307 u16 16),(R u1 Z89 1)⟩,⟨(R u8 Z1211 8),(R Z4963 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z1898 45),Z5711,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u20 Z2648 20),(R Z6400 u64 64),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3719,(R Z7385 u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1397,Z5052,Z1397,Z1397⟩,⟨Z2078,(R (R Z5795 u63 63) u127 127),Z2078,Z2078⟩,⟨Z2816,Z6572,Z2816,Z2816⟩⟩,⟨⟨Z614,(R (R Z4118 u63 63) u127 127),Z7589,Z614⟩,⟨Z1549,(R (R (R Z5302 u63 63) u79 79) u127 127),Z1549,Z1549⟩,⟨(R u107 Z2269 107),Z5974,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2971 u26 26),Z6787,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u20 Z997 20),Z4592,Z7752,(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5546 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2480,Z6226,Z2480,Z2480⟩,⟨(R Z3179 u64 64),(R Z7055 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3559,(R Z7324 u16 16),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u90 Z1281 90),Z4995,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u70 Z1973 70),Z5728,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2682 49),Z6438,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3773,Z7405,(R (R Z485 u14 14) u26 26)⟩,⟨(R u20 Z1421 20),(R (R Z5229 u79 79) u87 87),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5819,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z6628 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4246 u79 79),Z7646,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1572,(R Z5443 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6005,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3002 43),Z6812,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4669 u63 63) u127 127),Z7778,(R Z1063 u22 22)⟩,⟨Z1775,(R Z5572 u87 87),Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R Z6262 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3306,Z7110,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R Z7169 u64 64),(R u65 Z23 65)⟩,⟨(R u70 Z1137 70),Z4716,(R Z7814 u64 64),(R u70 Z1137 70)⟩,⟨Z1859,Z5659,Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6304,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R Z7354 u16 16),(R u65 Z233 65)⟩,⟨(R u90 Z1346 90),Z5018,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2041,(R (R Z5751 u63 63) u127 127),Z2041,Z2041⟩,⟨(R Z2756 u22 22),Z6480,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z531 43),Z3847,Z7474,(R u43 Z531 43)⟩,⟨Z1468,(R Z5265 u79 79),Z1468,Z1468⟩,⟨(R u43 Z2224 43),Z5850,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2881,Z6734,Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4508,Z7675,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1627,Z1627⟩,⟨(R u45 Z2331 45),Z6130,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3085,Z6844,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R Z7294 u16 16),(R u1 Z45 1)⟩,⟨Z1162,(R Z4930 u79 79),(R Z7851 u64 64),Z1162⟩,⟨Z1880,Z5693,Z1880,Z1880⟩,⟨(R u113 Z2604 113),Z6364,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z3680,(R Z7372 u16 16),Z317⟩,⟨Z1383,Z5039,Z1383,Z1383⟩,⟨Z2060,Z5777,Z2060,Z2060⟩,⟨Z2780,Z6534,Z2780,Z2780⟩⟩,⟨⟨Z596,Z3878,Z7535,Z596⟩,⟨Z1516,(R Z5288 u79 79),Z1516,Z1516⟩,⟨(R u107 Z2241 107),(R (R Z5867 u63 63) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z6772 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4560,Z7733,(R (R Z983 u84 84) u87 87)⟩,⟨Z1666,(R Z5529 u87 87),Z1666,Z1666⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,Z6869,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R Z7311 u16 16),(R u65 Z116 65)⟩,⟨(R u8 Z1221 8),(R Z4970 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z1931 109),(R (R Z5716 u63 63) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,Z6410,Z2662,Z2662⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z3735,(R Z7390 u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1401,(R (R Z5056 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2086,Z5804,Z2086,Z2086⟩,⟨(R Z2836 u87 87),Z6584,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z618,(R Z4206 u79 79),(R Z7604 u64 64),Z618⟩,⟨Z1554,(R (R (R Z5306 u63 63) u79 79) u127 127),Z1554,Z1554⟩,⟨(R u107 Z2273 107),Z5982,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2979 90),(R Z6792 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u20 Z1001 20),Z4610,Z7756,(R u20 Z1001 20)⟩,⟨Z1742,(R Z5556 u87 87),Z1742,Z1742⟩,⟨Z2484,(R Z6238 u16 16),Z2484,Z2484⟩,⟨Z3189,(R Z7060 u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3578,(R Z7332 u16 16),(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1287 90),Z4999,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u70 Z1985 70),Z5732,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2708 113),(R Z6446 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3811,Z7424,(R u78 Z492 78)⟩,⟨(R u20 Z1431 20),(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2175,(R (R Z5827 u63 63) u127 127),Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R Z6650 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R (R Z4251 u63 63) u79 79) u127 127),(R Z7651 u64 64),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1577,(R Z5452 u22 22),Z1577,Z1577⟩,⟨(R u109 Z2314 109),Z6010,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3033 107),Z6822,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1076,Z4682,(R Z7786 u64 64),Z1076⟩,⟨Z1781,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z6272 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3310,(R Z7117 u64 64),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,(R Z7176 u16 16),(R u65 Z27 65)⟩,⟨Z1149,Z4722,(R Z7832 u64 64),Z1149⟩,⟨Z1864,Z5664,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6320,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3651,(R Z7358 u16 16),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1351 90),Z5023,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2047,Z5759,Z2047,Z2047⟩,⟨Z2762,(R Z6492 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z554 107),Z3859,Z7489,(R u107 Z554 107)⟩,⟨Z1475,(R Z5271 u79 79),Z1475,Z1475⟩,⟨(R u107 Z2228 107),Z5854,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,Z6743,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4520,(R Z7681 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5499 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3093,Z6849,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R Z7299 u16 16),(R u65 Z65 65)⟩,⟨Z1166,(R Z4934 u79 79),Z1166,Z1166⟩,⟨Z1884,(R (R Z5697 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6374,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3686,(R (R Z7376 u16 16) u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨Z1388,Z5043,Z1388,Z1388⟩,⟨(R u8 Z2064 8),(R (R Z5782 u63 63) u127 127),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2784,Z6550,Z2784,Z2784⟩⟩,⟨⟨Z603,Z4084,Z7552,Z603⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5293 u79 79),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2245 43),(R (R Z5871 u63 63) u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,(R Z6776 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z988 u87 87),Z4574,Z7739,(R Z988 u87 87)⟩,⟨Z1671,(R Z5535 u87 87),Z1671,Z1671⟩,⟨Z2435,Z6186,Z2435,Z2435⟩,⟨(R u109 Z3141 109),(R Z6873 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R Z7316 u16 16),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z4974 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z1955,Z5720,Z1955,Z1955⟩,⟨Z2671,Z6418,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R (R Z7394 u16 16) u64 64),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5218 u22 22) u79 79),Z1409,Z1409⟩,⟨(R Z2097 u72 72),Z5809,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,(R Z6598 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u45 Z638 45),(R Z4220 u79 79),Z7613,(R u45 Z638 45)⟩,⟨(R u90 Z1558 90),(R Z5310 u79 79),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u107 Z2277 107),Z5989,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2985 90),Z6800,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4620 u63 63) u127 127),Z7763,(R u20 Z1005 20)⟩,⟨Z1755,(R Z5561 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R Z6248 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3208,(R Z7064 u16 16),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z3601,(R Z7336 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1334 90),Z5003,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2006,Z5738,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6456,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3817,Z7429,(R u90 Z499 90)⟩,⟨(R u90 Z1442 90),(R Z5250 u79 79),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2201,(R (R Z5831 u63 63) u127 127),Z2201,Z2201⟩,⟨Z2868,Z6676,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z720 78),(R Z4352 u22 22),Z7656,(R u78 Z720 78)⟩,⟨Z1584,(R Z5458 u22 22),Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6022,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u127 127),Z6827,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4690 u63 63) u127 127),Z7792,(R Z1091 u87 87)⟩,⟨Z1807,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1807,Z1807⟩,⟨(R u113 Z2521 113),(R Z6280 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3314 u127 127),Z7139,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3397,Z7232,(R u65 Z32 65)⟩,⟨Z1153,(R (R Z4730 u63 63) u127 127),Z7837,Z1153⟩,⟨Z1870,(R (R Z5679 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6340,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3656,(R Z7362 u16 16),Z300⟩,⟨(R u90 Z1356 90),Z5027,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2051,Z5765,Z2051,Z2051⟩,⟨Z2771,Z6504,Z2771,Z2771⟩⟩,⟨⟨Z568,Z3863,Z7506,Z568⟩,⟨Z1503,(R (R (R Z5276 u63 63) u79 79) u127 127),Z1503,Z1503⟩,⟨(R u107 Z2233 107),Z5858,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,(R Z6764 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z883,Z4541,(R Z7687 u64 64),Z883⟩,⟨Z1656,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1656,Z1656⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6150,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3097,(R Z6855 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R Z7303 u16 16),(R u65 Z69 65)⟩,⟨(R u20 Z1206 20),(R Z4954 u22 22),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1888,(R (R Z5701 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2628,Z6392,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z359 8),Z3712,(R Z7381 u16 16),(R u8 Z359 8)⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u8 Z2068 8),Z5789,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2808 u63 63),Z6560,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z610,Z4100,Z7572,Z610⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5298 u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2249 43),(R Z5966 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2958,Z6780,Z2958,Z2958⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4585 u63 63) u127 127),Z7748,(R u20 Z993 20)⟩,⟨Z1675,(R Z5540 u87 87),Z1675,Z1675⟩,⟨(R (R Z2459 u16 16) u64 64),Z6204,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3158,(R Z6880 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3524,(R Z7320 u16 16),Z139⟩,⟨(R Z1275 u26 26),Z4991,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z1966 u6 6),(R (R Z5724 u63 63) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2678 u84 84),Z6430,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z474,Z3763,Z7399,Z474⟩,⟨Z1413,(R (R Z5224 u79 79) u87 87),Z1413,Z1413⟩,⟨(R Z2101 u72 72),Z5814,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2846,Z6612,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z663 109),(R Z4236 u79 79),Z7635,(R u109 Z663 109)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5420 u22 22) u87 87),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2301 45),Z5994,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2991 90),(R Z6805 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u20 Z1009 20),Z4640,Z7770,(R u20 Z1009 20)⟩,⟨Z1770,(R Z5567 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6256 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3302,Z7083,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3614,(R Z7340 u16 16),(R u1 Z211 1)⟩,⟨(R u90 Z1338 90),Z5007,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2025,(R (R Z5742 u63 63) u127 127),Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z6464,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3825,Z7451,(R u78 Z503 78)⟩,⟨Z1449,(R Z5255 u79 79),Z1449,Z1449⟩,⟨Z2206,(R (R Z5836 u63 63) u127 127),Z2206,Z2206⟩,⟨Z2873,(R Z6688 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),(R Z4382 u87 87),Z7662,(R Z748 u16 16)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R (R Z5463 u22 22) u63 63) u127 127),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2323 109),(R Z6108 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),Z6832,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u70 Z1124 70),Z4700,Z7797,(R u70 Z1124 70)⟩,⟨(R u107 Z1827 107),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R Z7151 u64 64),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7161,(R u65 Z19 65)⟩,⟨(R u70 Z1133 70),(R (R Z4707 u63 63) u127 127),(R Z7807 u64 64),(R u70 Z1133 70)⟩,⟨Z1853,Z5656,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6298,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3619,(R Z7348 u16 16),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1343 90),Z5013,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2034,Z5748,Z2034,Z2034⟩,⟨Z2746,Z6474,Z2746,Z2746⟩⟩,⟨⟨(R u43 Z522 43),Z3832,Z7463,(R u43 Z522 43)⟩,⟨(R Z1464 u84 84),(R Z5262 u79 79),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2218 43),Z5845,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R Z6712 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z819 78),Z4484,(R Z7672 u64 64),(R u78 Z819 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z5480 u22 22) u63 63) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2328 109),Z6122,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,Z6841,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R Z7264 u64 64),(R u1 Z39 1)⟩,⟨Z1158,(R Z4927 u79 79),(R Z7845 u64 64),Z1158⟩,⟨Z1877,(R (R Z5686 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z6356,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3675,(R (R Z7369 u16 16) u64 64),(R u8 Z308 8)⟩,⟨Z1361,Z5034,Z1361,Z1361⟩,⟨Z2057,(R (R Z5773 u63 63) u127 127),Z2057,Z2057⟩,⟨Z2776,Z6518,Z2776,Z2776⟩⟩,⟨⟨Z589,Z3874,Z7526,Z589⟩,⟨Z1513,(R Z5283 u79 79),Z1513,Z1513⟩,⟨(R u107 Z2238 107),Z5863,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z6769 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4552 u63 63) u127 127),(R Z7711 u64 64),(R u20 Z941 20)⟩,⟨Z1661,(R Z5524 u87 87),Z1661,Z1661⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6164,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3102,Z6863,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R Z7308 u16 16),(R u1 Z100 1)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R Z4964 u22 22),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1913,Z5712,Z1913,Z1913⟩,⟨Z2649,Z6402,Z2649,Z2649⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3722,(R (R Z7387 u16 16) u64 64),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1398,(R (R Z5053 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2080,Z5798,Z2080,Z2080⟩,⟨Z2819,Z6574,Z2819,Z2819⟩⟩,⟨⟨Z615,(R (R Z4119 u63 63) u127 127),Z7593,Z615⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5303 u79 79),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2270 107),Z5976,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2972 u26 26),Z6788,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u20 Z998 20),Z4600,(R Z7753 u64 64),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5547 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2481,(R Z6232 u64 64),Z2481,Z2481⟩,⟨(R Z3181 u64 64),(R Z7056 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3560,(R Z7327 u16 16),(R u20 Z161 20)⟩,⟨(R u90 Z1283 90),Z4996,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u70 Z1976 70),Z5729,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2687 49),Z6440,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3774,Z7406,(R u78 Z486 78)⟩,⟨(R u20 Z1422 20),(R (R Z5230 u79 79) u87 87),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5822 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z6632,Z2856,Z2856⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4248 u79 79),Z7647,(R u78 (R u70 Z708 70) 78)⟩,⟨Z1573,(R Z5446 u22 22),Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z6006,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3007 43),Z6813,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z1064 u22 22),(R (R Z4672 u63 63) u127 127),(R Z7781 u64 64),(R Z1064 u22 22)⟩,⟨Z1778,(R Z5573 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z6264 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3307,Z7111,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R Z7171 u64 64),(R u65 Z24 65)⟩,⟨(R u70 Z1138 70),(R (R Z4717 u63 63) u127 127),Z7819,(R u70 Z1138 70)⟩,⟨Z1860,Z5660,Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z6308,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R Z7355 u16 16),(R u65 Z239 65)⟩,⟨(R u90 Z1347 90),Z5019,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2043,(R (R Z5752 u63 63) u127 127),Z2043,Z2043⟩,⟨(R Z2757 u22 22),Z6484,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 Z542 107),Z3848,(R Z7478 u64 64),(R u107 Z542 107)⟩,⟨Z1470,(R Z5266 u79 79),Z1470,Z1470⟩,⟨(R u43 Z2225 43),(R (R Z5851 u63 63) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,Z6738,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4510 u63 63) u127 127),(R Z7677 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R Z5494 u22 22),Z1630,Z1630⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3087,Z6845,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3434,(R Z7295 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1163,(R Z4931 u79 79),Z1163,Z1163⟩,⟨Z1881,Z5694,Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z6366,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3682,(R Z7373 u16 16),Z320⟩,⟨Z1384,Z5040,Z1384,Z1384⟩,⟨Z2061,(R (R Z5778 u63 63) u127 127),Z2061,Z2061⟩,⟨Z2781,Z6536,Z2781,Z2781⟩⟩,⟨⟨Z597,Z3879,(R Z7538 u64 64),Z597⟩,⟨Z1517,(R Z5289 u79 79),Z1517,Z1517⟩,⟨Z2242,(R (R Z5868 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u113 Z2934 113),(R Z6773 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4568,Z7735,(R (R Z984 u84 84) u87 87)⟩,⟨Z1668,(R Z5530 u87 87),Z1668,Z1668⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6178,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3115 45),Z6870,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R Z7313 u16 16),(R u65 Z117 65)⟩,⟨Z1242,(R Z4971 u87 87),Z1242,Z1242⟩,⟨Z1939,Z5717,Z1939,Z1939⟩,⟨Z2665,Z6412,Z2665,Z2665⟩⟩,⟨⟨Z406,Z3738,(R (R Z7391 u16 16) u64 64),Z406⟩,⟨Z1404,(R (R Z5210 u22 22) u79 79),Z1404,Z1404⟩,⟨Z2087,(R (R Z5806 u63 63) u127 127),Z2087,Z2087⟩,⟨(R (R Z2837 u87 87) u127 127),Z6586,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4208 u79 79),Z7606,(R u45 Z631 45)⟩,⟨(R u78 Z1555 78),(R Z5307 u79 79),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2274 107),Z5984,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2982 90),Z6794,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u20 Z1002 20),Z4612,(R Z7758 u64 64),(R u20 Z1002 20)⟩,⟨Z1746,(R Z5557 u87 87),Z1746,Z1746⟩,⟨Z2485,(R Z6240 u16 16),Z2485,Z2485⟩,⟨Z3195,(R Z7061 u16 16),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3589,(R Z7333 u16 16),(R Z189 u72 72)⟩,⟨(R u90 Z1290 90),Z5000,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u70 Z1988 70),Z5734,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2712 113),Z6450,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3813,Z7425,(R u78 Z496 78)⟩,⟨Z1432,(R Z5247 u79 79),Z1432,Z1432⟩,⟨Z2176,Z5828,Z2176,Z2176⟩,⟨(R Z2865 u64 64),Z6666,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R (R Z4252 u63 63) u79 79) u127 127),Z7652,(R u78 (R u70 Z712 70) 78)⟩,⟨Z1578,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2315 109),Z6012,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3035 107),Z6823,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1077,Z4684,Z7787,Z1077⟩,⟨Z1782,(R Z5577 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z6274 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3311 u127 127),Z7131,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,(R Z7183 u16 16),(R u65 Z28 65)⟩,⟨Z1150,Z4724,Z7833,Z1150⟩,⟨Z1866,Z5666,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z6330,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3652,(R Z7359 u16 16),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1353 90),Z5024,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2048,(R (R Z5760 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2763,Z6494,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z558 107),Z3860,Z7502,(R u107 Z558 107)⟩,⟨Z1477,(R Z5272 u79 79),Z1477,Z1477⟩,⟨(R u107 Z2229 107),Z5855,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2886,(R Z6747 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4522,Z7682,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5501 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z6142,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3094,Z6850,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3460,(R Z7300 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1167,(R Z4935 u79 79),Z1167,Z1167⟩,⟨Z1885,Z5698,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6382,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3688,(R Z7377 u16 16),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1389,Z5044,Z1389,Z1389⟩,⟨(R u8 Z2065 8),(R (R Z5785 u63 63) u127 127),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2786,Z6552,Z2786,Z2786⟩⟩,⟨⟨Z605,Z4088,(R Z7556 u64 64),Z605⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5295 u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2246 43),(R (R Z5872 u63 63) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,(R Z6777 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u20 Z990 20),Z4576,(R Z7740 u64 64),(R u20 Z990 20)⟩,⟨Z1672,(R Z5537 u87 87),Z1672,Z1672⟩,⟨(R Z2456 u64 64),Z6188,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3150 109),Z6874,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R Z7317 u16 16),(R u65 Z127 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z4976 u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z1960,Z5721,Z1960,Z1960⟩,⟨Z2675,Z6420,Z2675,Z2675⟩⟩,⟨⟨Z455,Z3760,(R Z7395 u16 16),Z455⟩,⟨Z1410,(R (R Z5219 u22 22) u79 79),Z1410,Z1410⟩,⟨(R Z2098 u72 72),(R (R Z5810 u63 63) u127 127),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,(R Z6600 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4224 u79 79),Z7618,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1559 78),(R (R (R Z5311 u63 63) u79 79) u127 127),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2278 107),Z5990,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2987 90),Z6801,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u20 Z1006 20),Z4628,(R Z7765 u64 64),(R u20 Z1006 20)⟩,⟨Z1756,(R Z5563 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z6252 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R Z7065 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z3602,(R Z7337 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1335 90),Z5004,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2018,Z5739,Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z6458,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z3818,(R Z7433 u64 64),Z500⟩,⟨(R u90 Z1443 90),(R Z5251 u79 79),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2202,Z5833,Z2202,Z2202⟩,⟨Z2870,Z6680,Z2870,Z2870⟩⟩,⟨⟨Z736,(R Z4360 u22 22),(R Z7659 u64 64),Z736⟩,⟨Z1586,(R Z5459 u22 22),Z1586,Z1586⟩,⟨(R u109 Z2320 109),(R Z6026 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z6828 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z1093,(R (R Z4692 u63 63) u127 127),(R Z7793 u64 64),Z1093⟩,⟨(R u107 Z1815 107),(R Z5582 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z6282 u16 16),Z2522,Z2522⟩,⟨(R Z3315 u127 127),Z7141,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3399,(R Z7237 u64 64),(R u65 Z34 65)⟩,⟨Z1154,(R (R Z4732 u63 63) u127 127),(R Z7839 u64 64),Z1154⟩,⟨Z1873,Z5680,Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R Z6346 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3670,(R Z7364 u16 16),(R u8 Z302 8)⟩,⟨(R u90 Z1357 90),(R (R Z5028 u63 63) u127 127),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2052,Z5766,Z2052,Z2052⟩,⟨Z2772,Z6506,Z2772,Z2772⟩⟩,⟨⟨Z579,Z3864,Z7507,Z579⟩,⟨Z1505,(R Z5277 u79 79),Z1505,Z1505⟩,⟨(R u107 Z2234 107),(R (R Z5859 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2890,(R Z6765 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4542,Z7689,(R (R Z908 u22 22) u26 26)⟩,⟨Z1657,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1657,Z1657⟩,⟨(R u109 Z2360 109),Z6152,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3098,Z6856,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z7304 u16 16),(R u65 Z70 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R Z4957 u22 22),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1889,(R (R Z5704 u63 63) u127 127),Z1889,Z1889⟩,⟨Z2645,Z6394,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z360 8),Z3713,(R (R Z7382 u16 16) u64 64),(R u8 Z360 8)⟩,⟨Z1393,Z5048,Z1393,Z1393⟩,⟨(R u8 Z2069 8),Z5791,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2809 u63 63),Z6562,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z611,Z4108,(R Z7577 u64 64),Z611⟩,⟨(R u90 Z1546 90),(R Z5299 u79 79),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u43 Z2250 43),(R Z5968 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2960,Z6781,Z2960,Z2960⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4586 u63 63) u127 127),Z7749,(R u20 Z994 20)⟩,⟨Z1677,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1677,Z1677⟩,⟨(R (R Z2460 u16 16) u64 64),Z6210,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3167,(R Z6883 u64 64),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z141,Z3525,(R Z7321 u16 16),Z141⟩,⟨(R Z1276 u26 26),Z4992,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z1967 u6 6),Z5725,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2679 u84 84),Z6432,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3764,Z7401,(R (R Z480 u14 14) u26 26)⟩,⟨(R u20 Z1418 20),(R (R Z5225 u79 79) u87 87),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5815 u63 63) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z6616,Z2847,Z2847⟩⟩,⟨⟨(R u109 Z664 109),(R Z4238 u79 79),Z7637,(R u109 Z664 109)⟩,⟨(R u90 Z1563 90),(R (R Z5426 u22 22) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2306 45),Z5996,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2992 90),Z6808,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u20 Z1014 20),Z4644,(R Z7775 u64 64),(R u20 Z1014 20)⟩,⟨Z1771,(R Z5569 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z6258 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3303,Z7087,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3615,(R Z7341 u16 16),(R u1 Z213 1)⟩,⟨(R u90 Z1339 90),Z5009,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2026,Z5743,Z2026,Z2026⟩,⟨Z2731,Z6466,Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3828,(R Z7452 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1451 90),(R Z5256 u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2212 43),(R (R Z5837 u63 63) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,Z6694,Z2874,Z2874⟩⟩,⟨⟨(R Z749 u16 16),(R Z4384 u87 87),Z7663,(R Z749 u16 16)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z5472 u22 22) u63 63) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2324 109),Z6112,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),Z6833,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1125,Z4702,Z7798,Z1125⟩,⟨(R u107 Z1828 107),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,Z7152,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39244 ok39244)
