import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33671 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 216397) (lf 6696735035905060) (lf 3589)) (node (lf 31317118629) (lf 24469072926) (lf 31317118629) (lf 31317118629)) (node (lf 15696546595972) (lf 14591636560940) (lf 15696546595972) (lf 15696546595972)) (node (lf 61182633) (lf 31197024316) (lf 61182633) (lf 61182633))) (node (node (lf 22722974341) (lf 201089) (lf 13491852308522) (lf 22722974341)) (node (lf 16241464267916) (lf 30118821966) (lf 16241464267916) (lf 16241464267916)) (node (lf 107089) (lf 7895067696074806) (lf 107089) (lf 107089)) (node (lf 65399539) (lf 13487288907784) (lf 65399539) (lf 65399539))) (node (node (lf 8138247) (lf 25007256604) (lf 8138247) (lf 8138247)) (node (lf 8470687271) (lf 8953893374980120) (lf 8470687271) (lf 8470687271)) (node (lf 65389273) (lf 15346491738124) (lf 65389273) (lf 65389273)) (node (lf 34291441343) (lf 6907838048785420) (lf 34291441343) (lf 34291441343))) (node (node (lf 25812090008) (lf 14594749278262) (lf 25812090008) (lf 25812090008)) (node (lf 8740697647) (lf 8737565265909790) (lf 8740697647) (lf 8740697647)) (node (lf 117443) (lf 15971281588260) (lf 117443) (lf 117443)) (node (lf 207141) (lf 16239310198804) (lf 207141) (lf 207141)))) (node (node (node (lf 83595) (lf 210267) (lf 13078728570916) (lf 83595)) (node (lf 14376787499) (lf 30108860456) (lf 14376787499) (lf 14376787499)) (node (lf 5911824443228325896) (lf 8738529217639468) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8812479994762410) (lf 5779876012365832) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 53287563) (lf 51206188) (lf 8601364872617002) (lf 53287563)) (node (lf 8468059663) (lf 17475181230104) (lf 8468059663) (lf 8468059663)) (node (lf 109141) (lf 8739905486232634) (lf 109141) (lf 109141)) (node (lf 66974455) (lf 6202226456402956) (lf 66974455) (lf 66974455))) (node (node (lf 9857679021583380) (lf 13426109218846) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 16929599868054) (lf 23097530396) (lf 16929599868054) (lf 16929599868054)) (node (lf 113355) (lf 14521858541582) (lf 113355) (lf 113355)) (node (lf 199939) (lf 8315762698642444) (lf 199939) (lf 199939))) (node (node (lf 5263725831013024772) (lf 13770118172736) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062194735) (lf 8949633572697118) (lf 17062194735) (lf 17062194735)) (node (lf 28625477) (lf 15972892725286) (lf 28625477) (lf 28625477)) (node (lf 201009) (lf 11704364717092) (lf 201009) (lf 201009)))) (node (node (node (lf 37032581) (lf 201065) (lf 8385997494050854) (lf 37032581)) (node (lf 8200149547) (lf 52465710) (lf 8200149547) (lf 8200149547)) (node (lf 40523) (lf 8951009841290284) (lf 40523) (lf 40523)) (node (lf 66969319) (lf 21510516744) (lf 66969319) (lf 66969319))) (node (node (lf 23122482308) (lf 54101582) (lf 8390122004863024) (lf 23122482308)) (node (lf 20899323730988) (lf 7259820821862424) (lf 20899323730988) (lf 20899323730988)) (node (lf 6165082517612825622) (lf 8952250549977160) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33485089513) (lf 11703822603276) (lf 33485089513) (lf 33485089513))) (node (node (lf 15481371) (lf 17065021599784) (lf 15481371) (lf 15481371)) (node (lf 95803) (lf 13218583964700) (lf 95803) (lf 95803)) (node (lf 47701) (lf 16383592684558) (lf 47701) (lf 47701)) (node (lf 206093) (lf 8598062311177228) (lf 206093) (lf 206093))) (node (node (lf 5299825684776764422) (lf 17488075881592) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17480567059614) (lf 13216704912424) (lf 17480567059614) (lf 17480567059614)) (node (lf 29151847) (lf 15971283161130) (lf 29151847) (lf 29151847)) (node (lf 207161) (lf 13491876431914) (lf 207161) (lf 207161)))) (node (node (node (lf 39654023) (lf 202101) (lf 8390120662685734) (lf 39654023)) (node (lf 14645746213) (lf 27697650746) (lf 14645746213) (lf 14645746213)) (node (lf 106063) (lf 14594320924718) (lf 106063) (lf 106063)) (node (lf 16386971771056) (lf 6696731277808648) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 7400970914441363) (lf 13423423281176) (lf 16380765699132) (lf 7400970914441363)) (node (lf 63796915) (lf 8949632767390744) (lf 63796915) (lf 63796915)) (node (lf 111193) (lf 29966233608) (lf 111193) (lf 111193)) (node (lf 65922747) (lf 7329638200133644) (lf 65922747) (lf 65922747))) (node (node (lf 10069198377858070) (lf 17065558470700) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 13081846043802) (lf 17070915889180) (lf 13081846043802) (lf 13081846043802)) (node (lf 30257029793) (lf 28364587050) (lf 30257029793) (lf 30257029793)) (node (lf 211229) (lf 12113702576142) (lf 211229) (lf 211229))) (node (node (lf 14105727527) (lf 41434140) (lf 14105727527) (lf 14105727527)) (node (lf 50691248) (lf 7894516061208616) (lf 50691248) (lf 50691248)) (node (lf 12674634408839240) (lf 16383602121778) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 219457) (lf 27959271484) (lf 219457) (lf 219457))))) (node (node (node (node (lf 9739) (lf 215375) (lf 8385584908751908) (lf 9739)) (node (lf 23800924809) (lf 28495620126) (lf 23800924809) (lf 23800924809)) (node (lf 54366919) (lf 6556823253969964) (lf 54366919) (lf 54366919)) (node (lf 29153899) (lf 32002333756) (lf 29153899) (lf 29153899))) (node (node (lf 13764332424324) (lf 83523) (lf 13079533877290) (lf 13764332424324)) (node (lf 8468586027) (lf 33341632596) (lf 8468586027) (lf 8468586027)) (node (lf 25469513) (lf 7895892329801782) (lf 25469513) (lf 25469513)) (node (lf 65399509) (lf 16373517940744) (lf 65399509) (lf 65399509))) (node (node (lf 40185479) (lf 26894700572) (lf 40185479) (lf 40185479)) (node (lf 5588619561984091158) (lf 17063668104220) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385113) (lf 28356669452) (lf 65385113) (lf 65385113)) (node (lf 17557083503806) (lf 8385581687526412) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 30115185304) (lf 17068650459190) (lf 30115185304) (lf 30115185304)) (node (lf 8740695583) (lf 13215362735134) (lf 8740695583) (lf 8740695583)) (node (lf 124651) (lf 16383598451748) (lf 124651) (lf 124651)) (node (lf 202023) (lf 6204151675507732) (lf 202023) (lf 202023)))) (node (node (node (lf 6836920372497540) (lf 207763) (lf 16239836559396) (lf 6836920372497540)) (node (lf 5372024290913567754) (lf 24472742956) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621829) (lf 7472304129867820) (lf 31327621829) (lf 31327621829)) (node (lf 62248621) (lf 9638996088840) (lf 62248621) (lf 62248621))) (node (node (lf 44906123) (lf 47793718) (lf 15966568214576) (lf 44906123)) (node (lf 14914706983) (lf 6415121007530008) (lf 14914706983) (lf 14914706983)) (node (lf 6128983214411523092) (lf 8952248670928954) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64874167) (lf 8172551308057612) (lf 64874167) (lf 64874167))) (node (node (lf 21649238665) (lf 15419376713758) (lf 21649238665) (lf 21649238665)) (node (lf 16257413687) (lf 17065547159580) (lf 16257413687) (lf 16257413687)) (node (lf 114331) (lf 14522663851022) (lf 114331) (lf 114331)) (node (lf 206083) (lf 16236615331852) (lf 206083) (lf 206083))) (node (node (lf 30781297317) (lf 17068242825280) (lf 30781297317) (lf 30781297317)) (node (lf 25954186911) (lf 8950595645378590) (lf 25954186911) (lf 25954186911)) (node (lf 26511909) (lf 16795915839526) (lf 26511909) (lf 26511909)) (node (lf 208177) (lf 15964972306468) (lf 208177) (lf 208177)))) (node (node (node (lf 39131781) (lf 209257) (lf 22295900198) (lf 39131781)) (node (lf 6051088909) (lf 65073198) (lf 6051088909) (lf 6051088909)) (node (lf 21272133) (lf 8741140557774892) (lf 21272133) (lf 21272133)) (node (lf 62773993) (lf 5992631513925640) (lf 62773993) (lf 62773993))) (node (node (lf 10615537167) (lf 58769475) (lf 16379155085362) (lf 10615537167)) (node (lf 46488233) (lf 8948670694709272) (lf 46488233) (lf 46488233)) (node (lf 126681) (lf 15343269451784) (lf 126681) (lf 126681)) (node (lf 17144231350488) (lf 13490529011724) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 49102491) (lf 13424770706476) (lf 49102491) (lf 49102491)) (node (lf 8202774043) (lf 13219120837660) (lf 8202774043) (lf 8202774043)) (node (lf 115421) (lf 14523470733332) (lf 115421) (lf 115421)) (node (lf 208143) (lf 8600948529221644) (lf 208143) (lf 208143))) (node (node (lf 12529537205382) (lf 22588444696) (lf 12529537205382) (lf 12529537205382)) (node (lf 8740698681) (lf 6556822717099048) (lf 8740698681) (lf 8740698681)) (node (lf 62771943) (lf 16383600024618) (lf 62771943) (lf 62771943)) (node (lf 219451) (lf 23664291888) (lf 219451) (lf 219451)))) (node (node (node (lf 43855495) (lf 215971) (lf 6908254392180778) (lf 43855495)) (node (lf 23801976485) (lf 34140126266) (lf 23801976485) (lf 23801976485)) (node (lf 6020685853485732878) (lf 17481623703598) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 124531) (lf 8596687384761352) (lf 124531) (lf 124531))) (node (node (lf 9716662359303172) (lf 13216056901656) (lf 16381571008572) (lf 9716662359303172)) (node (lf 64317093) (lf 8738938850148376) (lf 64317093) (lf 64317093)) (node (lf 23374361) (lf 14526151952392) (lf 23374361) (lf 23374361)) (node (lf 33618516188) (lf 5992769489751052) (lf 33618516188) (lf 33618516188))) (node (node (lf 21650814607) (lf 24445217838) (lf 21650814607) (lf 21650814607)) (node (lf 17205014647962) (lf 11566090571806) (lf 17205014647962) (lf 17205014647962)) (node (lf 15491736379552) (lf 58540092) (lf 15491736379552) (lf 15491736379552)) (node (lf 218397) (lf 19074674702) (lf 218397) (lf 218397))) (node (node (lf 7663276581) (lf 47737884) (lf 7663276581) (lf 7663276581)) (node (lf 36419) (lf 8739490753450024) (lf 36419) (lf 36419)) (node (lf 12674634408824872) (lf 28371355704) (lf 12674634408824872) (lf 12674634408824872)) (node (lf 204101) (lf 32791128124) (lf 204101) (lf 204101))))) (node (node (node (node (lf 75397) (lf 212309) (lf 8315628480913444) (lf 75397)) (node (lf 12117354301576) (lf 23129511976) (lf 12117354301576) (lf 12117354301576)) (node (lf 54365831) (lf 7893829403307052) (lf 54365831) (lf 54365831)) (node (lf 65919723) (lf 16385215880254) (lf 65919723) (lf 65919723))) (node (node (lf 13766483841668) (lf 34332) (lf 16240641865770) (lf 13766483841668)) (node (lf 6589009423) (lf 34156379256) (lf 6589009423) (lf 6589009423)) (node (lf 59089609) (lf 8952248134058038) (lf 59089609) (lf 59089609)) (node (lf 64342741) (lf 8177086256685064) (lf 64342741) (lf 64342741))) (node (node (lf 41758343) (lf 30115938332) (lf 41758343) (lf 41758343)) (node (lf 25683650215) (lf 12804386476060) (lf 25683650215) (lf 25683650215)) (node (lf 47643) (lf 29967284236) (lf 47643) (lf 47643)) (node (lf 33354305) (lf 12113434140684) (lf 33354305) (lf 33354305))) (node (node (lf 26147) (lf 13426116558906) (lf 26147) (lf 26147)) (node (lf 17062723103) (lf 6767927609027614) (lf 17062723103) (lf 17062723103)) (node (lf 100003) (lf 14523743888422) (lf 100003) (lf 100003)) (node (lf 197931) (lf 8385582761268244) (lf 197931) (lf 197931)))) (node (node (node (lf 9703941) (lf 217441) (lf 8600951750447140) (lf 9703941)) (node (lf 31586604683) (lf 27693980716) (lf 31586604683) (lf 31586604683)) (node (lf 31327621769) (lf 7261747651579948) (lf 31327621769) (lf 31327621769)) (node (lf 62245549) (lf 5991119685426184) (lf 62245549) (lf 62245549))) (node (node (lf 7608843) (lf 48793146) (lf 13492657616944) (lf 7608843)) (node (lf 90673) (lf 7892864646271000) (lf 90673) (lf 90673)) (node (lf 8600134121530516) (lf 7895481355115584) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 8953906156129462) (lf 5991532539160588) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14864921996436) (lf 22591331368) (lf 14864921996436) (lf 14864921996436)) (node (lf 8739115545) (lf 25786604572) (lf 8739115545) (lf 8739115545)) (node (lf 128715) (lf 28357193742) (lf 128715) (lf 128715)) (node (lf 222127) (lf 14312462645260) (lf 222127) (lf 222127))) (node (node (lf 60119717) (lf 15420057501768) (lf 60119717) (lf 60119717)) (node (lf 34276212383) (lf 8741138678726686) (lf 34276212383) (lf 34276212383)) (node (lf 61196965) (lf 28364533802) (lf 61196965) (lf 61196965)) (node (lf 210231) (lf 22322114598) (lf 210231) (lf 210231)))) (node (node (node (lf 51718789) (lf 207213) (lf 13078997006374) (lf 51718789)) (node (lf 14641550861) (lf 26891292726) (lf 14641550861) (lf 14641550861)) (node (lf 21269005) (lf 13218583964718) (lf 21269005) (lf 21269005)) (node (lf 62771889) (lf 6203875186985992) (lf 62771889) (lf 62771889))) (node (node (lf 21243958406) (lf 65111672) (lf 26324531256) (lf 21243958406)) (node (lf 91699) (lf 17475181239320) (lf 91699) (lf 91699)) (node (lf 108183) (lf 14521856968712) (lf 108183) (lf 108183)) (node (lf 33355323) (lf 16789063919628) (lf 33355323) (lf 33355323))) (node (node (lf 8194894349) (lf 13426112888876) (lf 8194894349) (lf 8194894349)) (node (lf 5660817894048293930) (lf 14182002491420) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 65119) (lf 14525349788692) (lf 65119) (lf 65119)) (node (lf 205077) (lf 11289068849166) (lf 205077) (lf 205077))) (node (node (lf 15829951136902) (lf 25004373016) (lf 15829951136902) (lf 15829951136902)) (node (lf 17071673) (lf 8949360036965416) (lf 17071673) (lf 17071673)) (node (lf 64872167) (lf 28366108720) (lf 64872167) (lf 64872167)) (node (lf 203069) (lf 23932729394) (lf 203069) (lf 203069)))) (node (node (node (lf 9291426234108932) (lf 201607) (lf 8385998030921770) (lf 9291426234108932)) (node (lf 31855040165) (lf 30115151936) (lf 31855040165) (lf 31855040165)) (node (lf 28105870991) (lf 6768205708162102) (lf 28105870991) (lf 28105870991)) (node (lf 64874163) (lf 8174887233413128) (lf 64874163) (lf 64874163))) (node (node (lf 40184453) (lf 15419375140888) (lf 16386402865212) (lf 40184453)) (node (lf 64054436) (lf 8950594840072216) (lf 64054436) (lf 64054436)) (node (lf 31765065) (lf 15972884860936) (lf 31765065) (lf 31765065)) (node (lf 33618516188) (lf 6696456936770572) (lf 33618516188) (lf 33618516188))) (node (node (lf 7821947101064334) (lf 30107549742) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8202770973) (lf 7892865451577374) (lf 8202770973) (lf 8202770973)) (node (lf 51747) (lf 15347303339044) (lf 51747) (lf 51747)) (node (lf 215327) (lf 15962004813838) (lf 215327) (lf 215327))) (node (node (lf 14107824677) (lf 54041628) (lf 14107824677) (lf 14107824677)) (node (lf 100933) (lf 8951421621282856) (lf 100933) (lf 100933)) (node (lf 61197993) (lf 31999188024) (lf 61197993) (lf 61197993)) (node (lf 211273) (lf 6274247689784356) (lf 211273) (lf 211273))))) (node (node (node (node (lf 75399) (lf 210263) (lf 22027464740) (lf 75399)) (node (lf 15966585310344) (lf 25813876776) (lf 15966585310344) (lf 15966585310344)) (node (lf 10890807817) (lf 7049679344792620) (lf 10890807817) (lf 10890807817)) (node (lf 62772939) (lf 16386969361516) (lf 62772939) (lf 62772939))) (node (node (lf 11279883) (lf 51199006) (lf 8175853869497386) (lf 11279883)) (node (lf 14911036943) (lf 12802238986264) (lf 14911036943) (lf 14911036943)) (node (lf 109267) (lf 8738943413551162) (lf 109267) (lf 109267)) (node (lf 33354359) (lf 5217064030575628) (lf 33354359) (lf 33354359))) (node (node (lf 3361483273) (lf 11841668929566) (lf 3361483273) (lf 3361483273)) (node (lf 33201942183) (lf 14591099686940) (lf 33201942183) (lf 33201942183)) (node (lf 63003) (lf 15972885909516) (lf 63003) (lf 63003)) (node (lf 26405222006848) (lf 8315625259687948) (lf 26405222006848) (lf 26405222006848))) (node (node (lf 91811) (lf 17067437518906) (lf 91811) (lf 91811)) (node (lf 8471207455) (lf 6768202486936606) (lf 8471207455) (lf 8471207455)) (node (lf 30724709) (lf 29974100006) (lf 30724709) (lf 30724709)) (node (lf 208171) (lf 19879981076) (lf 208171) (lf 208171)))) (node (node (node (lf 18094597) (lf 202083) (lf 12116922753062) (lf 18094597)) (node (lf 8245948021818506) (lf 34136456236) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177644761352328) (lf 8950597524426796) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12886153764588590) (lf 8383657005292552) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 23122482308) (lf 50366016) (lf 16378886649904) (lf 23122482308)) (node (lf 8737020457) (lf 6415395885439000) (lf 8737020457) (lf 8737020457)) (node (lf 61017) (lf 8741143242129472) (lf 61017) (lf 61017)) (node (lf 16271069753) (lf 6695219986180108) (lf 16271069753) (lf 16271069753))) (node (node (lf 79387) (lf 13216730873896) (lf 79387) (lf 79387)) (node (lf 10981929802813464) (lf 30089960476) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 113245) (lf 14525348215822) (lf 113245) (lf 113245)) (node (lf 198925) (lf 16786373244940) (lf 198925) (lf 198925))) (node (node (lf 5298136284355380230) (lf 17483244043348) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34275683999) (lf 6556135522326568) (lf 34275683999) (lf 34275683999)) (node (lf 64342725) (lf 14525355555882) (lf 64342725) (lf 64342725)) (node (lf 198969) (lf 12117486886954) (lf 198969) (lf 198969)))) (node (node (node (lf 10228231) (lf 209263) (lf 16240104994854) (lf 10228231)) (node (lf 8200149517) (lf 33333768246) (lf 8200149517) (lf 8200149517)) (node (lf 11687544482203660) (lf 13219120837678) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 62235313) (lf 8174200038640648) (lf 62235313) (lf 62235313))) (node (node (lf 14177456166022) (lf 66684542) (lf 31972685880) (lf 14177456166022)) (node (lf 10774259677545490) (lf 6768201681630232) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 126663) (lf 15347295998984) (lf 126663) (lf 126663)) (node (lf 128699) (lf 6274107029604364) (lf 128699) (lf 128699))) (node (node (lf 9998691925767180) (lf 14591657289772) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25684698779) (lf 17069305270300) (lf 25684698779) (lf 25684698779)) (node (lf 130783) (lf 16246155302932) (lf 130783) (lf 130783)) (node (lf 213273) (lf 6696457205206030) (lf 213273) (lf 213273))) (node (node (lf 5513169417) (lf 28494047256) (lf 5513169417) (lf 5513169417)) (node (lf 17070641) (lf 8949634914874408) (lf 17070641) (lf 17070641)) (node (lf 60657319) (lf 28366633010) (lf 60657319) (lf 60657319)) (node (lf 209815) (lf 31717382200) (lf 209815) (lf 209815)))) (node (node (node (lf 9293627408781828) (lf 217471) (lf 8175029235770410) (lf 9293627408781828)) (node (lf 31856089741) (lf 30117249096) (lf 31856089741) (lf 31856089741)) (node (lf 7825252091006094) (lf 7472305472045110) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 13096848487663700) (lf 14311925772296) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 77335) (lf 26213891100) (lf 77335) (lf 77335)) (node (lf 64047252) (lf 8740313239693336) (lf 64047252) (lf 64047252)) (node (lf 56994505) (lf 15343538936844) (lf 56994505) (lf 56994505)) (node (lf 33355327) (lf 6274519346467852) (lf 33355327) (lf 33355327))) (node (node (lf 25946308249) (lf 12806293058614) (lf 25946308249) (lf 25946308249)) (node (lf 21723960603676) (lf 6556134180149278) (lf 21723960603676) (lf 21723960603676)) (node (lf 58947) (lf 28362962980) (lf 58947) (lf 58947)) (node (lf 198949) (lf 11703824700436) (lf 198949) (lf 198949))) (node (node (lf 14105727497) (lf 66649116) (lf 14105727497) (lf 14105727497)) (node (lf 15696547384002) (lf 12530044394540) (lf 15696547384002) (lf 15696547384002)) (node (lf 61196969) (lf 29980392508) (lf 61196969) (lf 61196969)) (node (lf 221513) (lf 6204153822991396) (lf 221513) (lf 221513)))))) (node (node (node (node (node (lf 5637) (lf 221517) (lf 7330053738222628) (lf 5637)) (node (lf 23800925833) (lf 25005945886) (lf 23800925833) (lf 23800925833)) (node (lf 101959) (lf 15416273427500) (lf 101959) (lf 101959)) (node (lf 33481396905) (lf 31730751548) (lf 33481396905) (lf 33481396905))) (node (node (lf 27017941637) (lf 203137) (lf 15965762908202) (lf 27017941637)) (node (lf 16241060825228) (lf 33340059726) (lf 16241060825228) (lf 16241060825228)) (node (lf 21274185) (lf 8950598866604086) (lf 21274185) (lf 21274185)) (node (lf 64349909) (lf 14311925774344) (lf 64349909) (lf 64349909))) (node (node (lf 14433815) (lf 26221245468) (lf 14433815) (lf 14433815)) (node (lf 8470160935) (lf 11566088993820) (lf 8470160935) (lf 8470160935)) (node (lf 59093657) (lf 14522663326732) (lf 59093657) (lf 59093657)) (node (lf 34290392767) (lf 7330050516997132) (lf 34290392767) (lf 34290392767))) (node (node (lf 30107057304) (lf 15417633194038) (lf 30107057304) (lf 30107057304)) (node (lf 8740697631) (lf 8948671500015646) (lf 8740697631) (lf 8740697631)) (node (lf 120551) (lf 15972892200996) (lf 120551) (lf 120551)) (node (lf 208165) (lf 11289874155540) (lf 208165) (lf 208165)))) (node (node (node (lf 99979) (lf 212315) (lf 13491047004196) (lf 99979)) (node (lf 5370334616419582986) (lf 33330098216) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5912387943877872648) (lf 8949635451745324) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 121453) (lf 5990982246471688) (lf 121453) (lf 121453))) (node (node (lf 40705675) (lf 83502) (lf 12255704933424) (lf 40705675)) (node (lf 14914706987) (lf 6766277536267288) (lf 14914706987) (lf 14914706987)) (node (lf 15725791765) (lf 7895892866672698) (lf 15725791765) (lf 15725791765)) (node (lf 65400551) (lf 9776970865676) (lf 65400551) (lf 65400551))) (node (node (lf 9857679021583368) (lf 13770109259806) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16930540702870) (lf 12530044393500) (lf 16930540702870) (lf 16930540702870)) (node (lf 128733) (lf 15346492262414) (lf 128733) (lf 128733)) (node (lf 201607) (lf 18806239244) (lf 201607) (lf 201607))) (node (node (lf 10280713976038404) (lf 14594751899712) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17062194719) (lf 8738939655454750) (lf 17062194719) (lf 17062194719)) (node (lf 28625445) (lf 16246160021542) (lf 28625445) (lf 28625445)) (node (lf 203057) (lf 12116681580580) (lf 203057) (lf 203057)))) (node (node (node (lf 39129733) (lf 202089) (lf 12254361707558) (lf 39129733)) (node (lf 6588487181) (lf 54041646) (lf 6588487181) (lf 6588487181)) (node (lf 61710027) (lf 7895890987624492) (lf 61710027) (lf 61710027)) (node (lf 62770895) (lf 21510518792) (lf 62770895) (lf 62770895))) (node (node (lf 45161092) (lf 55658068) (lf 13080607617074) (lf 45161092)) (node (lf 20899323730984) (lf 7470927055968280) (lf 20899323730984) (lf 20899323730984)) (node (lf 111315) (lf 8741145926484052) (lf 111315) (lf 111315)) (node (lf 17144231350488) (lf 12116139466764) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 15482395) (lf 23128202284) (lf 15482395) (lf 15482395)) (node (lf 8471737907) (lf 14592978742300) (lf 8471737907) (lf 8471737907)) (node (lf 24422941) (lf 14521860114452) (lf 24422941) (lf 24422941)) (node (lf 208141) (lf 8176262159829004) (lf 208141) (lf 208141))) (node (node (lf 24606232199) (lf 17488084270200) (lf 24606232199) (lf 24606232199)) (node (lf 17480567057566) (lf 15415736556584) (lf 17480567057566) (lf 17480567057566)) (node (lf 27577895) (lf 15972893773866) (lf 27577895) (lf 27577895)) (node (lf 208185) (lf 15965777612842) (lf 208185) (lf 208185)))) (node (node (node (lf 43848327) (lf 205173) (lf 6274935689863210) (lf 43848327)) (node (lf 14641547789) (lf 28502960186) (lf 14641547789) (lf 14641547789)) (node (lf 14919441935) (lf 15418957791278) (lf 14919441935) (lf 14919441935)) (node (lf 32005791920) (lf 6907837511914504) (lf 32005791920) (lf 32005791920))) (node (node (lf 76309) (lf 26212326424) (lf 14319978842172) (lf 76309)) (node (lf 32664022707) (lf 7050088977301528) (lf 32664022707) (lf 32664022707)) (node (lf 25473621) (lf 28355622920) (lf 25473621) (lf 25473621)) (node (lf 65918651) (lf 8174063136557068) (lf 65918651) (lf 65918651))) (node (node (lf 10069198377858062) (lf 17068647837740) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17205419664554) (lf 17072526508060) (lf 17205419664554) (lf 17205419664554)) (node (lf 30255981217) (lf 29975199786) (lf 30255981217) (lf 30255981217)) (node (lf 212253) (lf 8315625528123406) (lf 212253) (lf 212253))) (node (node (lf 7661178377) (lf 44060700) (lf 7661178377) (lf 7661178377)) (node (lf 50691232) (lf 8738940997632040) (lf 50691232) (lf 50691232)) (node (lf 12674634408839208) (lf 55343160) (lf 12674634408839208) (lf 12674634408839208)) (node (lf 220481) (lf 31180509244) (lf 220481) (lf 220481))))) (node (node (node (node (lf 4650039322884967428) (lf 216399) (lf 12116654317604) (lf 4650039322884967428)) (node (lf 31319216805) (lf 30106239006) (lf 31319216805) (lf 31319216805)) (node (lf 60658375) (lf 6767929488075820) (lf 60658375) (lf 60658375)) (node (lf 28628523) (lf 32804497468) (lf 28628523) (lf 28628523))) (node (node (lf 13766479907972) (lf 39880216) (lf 13491852310570) (lf 13766479907972)) (node (lf 6589011471) (lf 34146942036) (lf 6589011471) (lf 6589011471)) (node (lf 30253883081) (lf 8740317266225206) (lf 30253883081) (lf 30253883081)) (node (lf 127733) (lf 7331424369671176) (lf 127733) (lf 127733))) (node (node (lf 48050839) (lf 28496930844) (lf 48050839) (lf 48050839)) (node (lf 5588619149531696150) (lf 17475986537500) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 8741146621743256) (lf 29967282188) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 17556546632894) (lf 8596687921632268) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 18979) (lf 17479217511478) (lf 18979) (lf 18979)) (node (lf 17062723127) (lf 15414394379294) (lf 17062723127) (lf 17062723127)) (node (lf 120515) (lf 16385209064484) (lf 120515) (lf 120515)) (node (lf 204071) (lf 11702189970452) (lf 204071) (lf 204071)))) (node (node (node (lf 68101) (lf 211297) (lf 16377276037156) (lf 68101)) (node (lf 5372024291182003210) (lf 25009615916) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28104297097) (lf 7894516598079532) (lf 28104297097) (lf 28104297097)) (node (lf 121573) (lf 6694669693491208) (lf 121573) (lf 121573))) (node (node (lf 53302923) (lf 47744566) (lf 16241447170096) (lf 53302923)) (node (lf 14910508559) (lf 6555858496933912) (lf 14910508559) (lf 14910508559)) (node (lf 32939281045) (lf 8953897938382906) (lf 32939281045) (lf 32939281045)) (node (lf 66973415) (lf 8383657542163468) (lf 66973415) (lf 66973415))) (node (node (lf 29167530645) (lf 17064349200414) (lf 29167530645) (lf 29167530645)) (node (lf 7664849433) (lf 17477865592860) (lf 7664849433) (lf 7664849433)) (node (lf 108235) (lf 15347297571854) (lf 108235) (lf 108235)) (node (lf 207763) (lf 16786373242892) (lf 207763) (lf 207763))) (node (node (lf 44386949) (lf 17068653080640) (lf 44386949) (lf 44386949)) (node (lf 34276212411) (lf 8739901728136222) (lf 34276212411) (lf 34276212411)) (node (lf 62247653) (lf 14523476500522) (lf 62247653) (lf 62247653)) (node (lf 197939) (lf 16239850215460) (lf 197939) (lf 197939)))) (node (node (node (lf 43326085) (lf 199021) (lf 13078997004326) (lf 43326085)) (node (lf 14641550885) (lf 66649134) (lf 14641550885) (lf 14641550885)) (node (lf 21272077) (lf 8952246791880748) (lf 21272077) (lf 21272077)) (node (lf 62773969) (lf 6203737748031496) (lf 62773969) (lf 62773969))) (node (node (lf 9502945590383622) (lf 58820192) (lf 8175854943239218) (lf 9502945590383622)) (node (lf 50684589) (lf 12802238995480) (lf 50684589) (lf 50684589)) (node (lf 111255) (lf 15343537888264) (lf 111255) (lf 111255)) (node (lf 33484820696) (lf 14315162738700) (lf 33484820696) (lf 33484820696))) (node (node (lf 49100435) (lf 12804950881324) (lf 49100435) (lf 49100435)) (node (lf 16524801587) (lf 15418152481820) (lf 16524801587) (lf 16524801587)) (node (lf 113365) (lf 14523739169812) (lf 113365) (lf 113365)) (node (lf 198933) (lf 6202639041701902) (lf 198933) (lf 198933))) (node (node (lf 15829951401634) (lf 23125317656) (lf 15829951401634) (lf 15829951401634)) (node (lf 8740698673) (lf 6767928951204904) (lf 8740698673) (lf 8740698673)) (node (lf 64869095) (lf 16385210637354) (lf 64869095) (lf 64869095)) (node (lf 220475) (lf 23664293936) (lf 220475) (lf 220475)))) (node (node (node (lf 52252295) (lf 219513) (lf 7330466860392490) (lf 52252295)) (node (lf 23801976461) (lf 26893914176) (lf 23801976461) (lf 23801976461)) (node (lf 6020685853485730830) (lf 17072526508078) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 30729779) (lf 12112896221192) (lf 30729779) (lf 30729779))) (node (node (lf 9716662896174084) (lf 13426107645976) (lf 15970863194172) (lf 9716662896174084)) (node (lf 64317077) (lf 7472851201331224) (lf 64317077) (lf 64317077)) (node (lf 25473609) (lf 14527762571272) (lf 25473609) (lf 25473609)) (node (lf 65661164) (lf 6203875723856908) (lf 65661164) (lf 65661164))) (node (node (lf 25677872783) (lf 25007256622) (lf 25677872783) (lf 25677872783)) (node (lf 8809174868251802) (lf 6415121812836382) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 52837) (lf 14522132745252) (lf 52837) (lf 52837)) (node (lf 220445) (lf 13075775778830) (lf 220445) (lf 220445))) (node (node (lf 6587435529) (lf 48788508) (lf 6587435529) (lf 6587435529)) (node (lf 101059) (lf 8950596987555880) (lf 101059) (lf 101059)) (node (lf 12674634408300584) (lf 31193878584) (lf 12674634408300584) (lf 12674634408300584)) (node (lf 206149) (lf 16798732839016) (lf 206149) (lf 206149))))) (node (node (node (node (lf 83589) (lf 214357) (lf 12254094320676) (lf 83589)) (node (lf 15966585310372) (lf 44063784) (lf 15966585310372) (lf 15966585310372)) (node (lf 8106588688450694) (lf 8738254339730476) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248651) (lf 16386429344872) (lf 62248651) (lf 62248651))) (node (node (lf 71179) (lf 99868) (lf 16378081343530) (lf 71179)) (node (lf 14911036967) (lf 11565283686424) (lf 14911036967) (lf 14911036967)) (node (lf 30119664840) (lf 7050093540704314) (lf 30119664840) (lf 30119664840)) (node (lf 125669) (lf 8317823746088968) (lf 125669) (lf 125669))) (node (node (lf 48053911) (lf 33328787484) (lf 48053911) (lf 48053911)) (node (lf 33201942195) (lf 13216704909340) (lf 33201942195) (lf 33201942195)) (node (lf 63059) (lf 14525347691532) (lf 63059) (lf 63059)) (node (lf 33342017) (lf 6908250365648908) (lf 33342017) (lf 33342017))) (node (node (lf 84643) (lf 14594750326842) (lf 84643) (lf 84643)) (node (lf 8471211567) (lf 7893827524258846) (lf 8471211567) (lf 8471211567)) (node (lf 8530729332999330) (lf 28363485222) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 199979) (lf 8596688995374100) (lf 199979) (lf 199979)))) (node (node (node (lf 18092549) (lf 218465) (lf 6204154091426854) (lf 18092549)) (node (lf 12804953031818) (lf 28499290156) (lf 12804953031818) (lf 12804953031818)) (node (lf 8177645701663940) (lf 7472853885685804) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 122479) (lf 9776435043336) (lf 122479) (lf 122479))) (node (node (lf 7608837) (lf 51213370) (lf 14317294483504) (lf 7608837)) (node (lf 6589012521) (lf 8737289582694424) (lf 6589012521) (lf 6589012521)) (node (lf 8599858840176788) (lf 8739906291539008) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 127609) (lf 6202638773266444) (lf 127609) (lf 127609))) (node (node (lf 14863981684872) (lf 12529536101416) (lf 14863981684872) (lf 14863981684872)) (node (lf 16257413673) (lf 26862443548) (lf 16257413673) (lf 16257413673)) (node (lf 104091) (lf 29967806478) (lf 104091) (lf 104091)) (node (lf 198921) (lf 15961736378380) (lf 198921) (lf 198921))) (node (node (lf 8033879178167428) (lf 17481641819208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25684700831) (lf 8952244912832542) (lf 25684700831) (lf 25684700831)) (node (lf 64346853) (lf 29975146538) (lf 64346853) (lf 64346853)) (node (lf 213303) (lf 22322116646) (lf 213303) (lf 213303)))) (node (node (node (lf 51726981) (lf 209261) (lf 13491315439654) (lf 51726981)) (node (lf 8200149541) (lf 27696602166) (lf 8200149541) (lf 8200149541)) (node (lf 28615181) (lf 15417615608878) (lf 28615181) (lf 28615181)) (node (lf 62759601) (lf 11425701448712) (lf 62759601) (lf 62759601))) (node (node (lf 27686409350) (lf 66649123) (lf 27938289720) (lf 27686409350)) (node (lf 10770410849977362) (lf 7893826718952472) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 114375) (lf 15346490689544) (lf 114375) (lf 114375)) (node (lf 130811) (lf 5851894561392652) (lf 130811) (lf 130811))) (node (node (lf 9996488740972556) (lf 13767023562796) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5660817894048293914) (lf 15418957791260) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 48671) (lf 14526155098132) (lf 48671) (lf 48671)) (node (lf 206101) (lf 6203875992292366) (lf 206101) (lf 206101))) (node (node (lf 86569) (lf 25809682456) (lf 86569) (lf 86569)) (node (lf 17071665) (lf 6768203829113896) (lf 17071665) (lf 17071665)) (node (lf 62770887) (lf 29976721456) (lf 62770887) (lf 62770887)) (node (lf 205117) (lf 41973816) (lf 205117) (lf 205117)))) (node (node (node (lf 9293627404848132) (lf 213919) (lf 8597104265027626) (lf 9293627404848132)) (node (lf 31855040141) (lf 33336389696) (lf 31855040141) (lf 31855040141)) (node (lf 32132931215) (lf 7894105623393334) (lf 32132931215) (lf 32132931215)) (node (lf 8813030826419378) (lf 12250336224264) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 55915157) (lf 17064347627544) (lf 16798721298492) (lf 55915157)) (node (lf 64054420) (lf 7895475986406424) (lf 64054420) (lf 64054420)) (node (lf 23368217) (lf 16246152157192) (lf 23368217) (lf 23368217)) (node (lf 64084188) (lf 8314938064915468) (lf 64084188) (lf 64084188))) (node (node (lf 7824008820896918) (lf 30115938350) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740166173) (lf 8948396622106654) (lf 8740166173) (lf 8740166173)) (node (lf 54887) (lf 15348108648484) (lf 54887) (lf 54887)) (node (lf 217375) (lf 16236883769358) (lf 217375) (lf 217375))) (node (node (lf 14103628297) (lf 55617564) (lf 14103628297) (lf 14103628297)) (node (lf 22319685) (lf 8741140020903976) (lf 22319685) (lf 22319685)) (node (lf 33481412297) (lf 32002333752) (lf 33481412297) (lf 33481412297)) (node (lf 213321) (lf 11429459545124) (lf 213321) (lf 213321))))) (node (node (node (node (lf 83591) (lf 213335) (lf 15964957601828) (lf 83591)) (node (lf 15966585309320) (lf 26887622696) (lf 15966585309320) (lf 15966585309320)) (node (lf 14112033289) (lf 7260785578898476) (lf 14112033289) (lf 14112033289)) (node (lf 62772907) (lf 5005819820644360) (lf 62772907) (lf 62772907))) (node (node (lf 37558923) (lf 44123688) (lf 8316591358901290) (lf 37558923)) (node (lf 8468059687) (lf 14588952197144) (lf 8468059687) (lf 8468059687)) (node (lf 108227) (lf 8950049647657018) (lf 108227) (lf 108227)) (node (lf 31780407) (lf 11014211902476) (lf 31780407) (lf 31780407))) (node (node (lf 7656974857) (lf 13423424854046) (lf 7656974857) (lf 7656974857)) (node (lf 13081309170838) (lf 15415736553500) (lf 13081309170838) (lf 13081309170838)) (node (lf 6237280849675981850) (lf 16385202773004) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 51571114048) (lf 8385994004389900) (lf 51571114048) (lf 51571114048))) (node (node (lf 84517) (lf 17068651507770) (lf 84517) (lf 84517)) (node (lf 17062196783) (lf 7471889933956126) (lf 17062196783) (lf 17062196783)) (node (lf 27576901) (lf 15349988228134) (lf 27576901) (lf 27576901)) (node (lf 220461) (lf 16237689075732) (lf 220461) (lf 220461)))) (node (node (node (lf 9710085) (lf 207203) (lf 12116923801638) (lf 9710085)) (node (lf 16105366963338) (lf 47737902) (lf 16105366963338) (lf 16105366963338)) (node (lf 8177645701663880) (lf 7473266202549292) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12885122300288046) (lf 5991532002289672) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 37033092) (lf 51216448) (lf 16791205083184) (lf 37033092)) (node (lf 10700453750265896) (lf 6556133374842904) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 45591) (lf 8952249476235328) (lf 45591) (lf 45591)) (node (lf 31773241) (lf 6906326220285964) (lf 31773241) (lf 31773241))) (node (node (lf 8141339) (lf 13426111840296) (lf 8141339) (lf 8141339)) (node (lf 10985779033828392) (lf 33317477404) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 25475669) (lf 15349981936654) (lf 25475669) (lf 25475669)) (node (lf 199949) (lf 6909212438330380) (lf 199949) (lf 199949))) (node (node (lf 5299825684777029154) (lf 17483252431956) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 13219823971486) (lf 6767241756432424) (lf 13219823971486) (lf 13219823971486)) (node (lf 64342693) (lf 15349989276714) (lf 64342693) (lf 64342693)) (node (lf 201017) (lf 12254925841450) (lf 201017) (lf 201017)))) (node (node (node (lf 10231303) (lf 218023) (lf 16377544472614) (lf 10231303)) (node (lf 14645748269) (lf 34139077686) (lf 14645748269) (lf 14645748269)) (node (lf 11688643993831436) (lf 15418152481838) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 61186737) (lf 6204150064894984) (lf 61186737) (lf 61186737))) (node (node (lf 6040083) (lf 11222520970264) (lf 32779565112) (lf 6040083)) (node (lf 49114803) (lf 7049676660438040) (lf 49114803) (lf 49114803)) (node (lf 102039) (lf 14523467587592) (lf 102039) (lf 102039)) (node (lf 66975475) (lf 11288799365132) (lf 66975475) (lf 66975475))) (node (node (lf 5119330265992800268) (lf 14594746656812) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25684694683) (lf 15420836846620) (lf 25684694683) (lf 25684694683)) (node (lf 114335) (lf 16383594257428) (lf 114335) (lf 114335)) (node (lf 214297) (lf 8314938333350926) (lf 214297) (lf 214297))) (node (node (lf 14103629349) (lf 30104666136) (lf 14103629349) (lf 14103629349)) (node (lf 17068593) (lf 7050091124785192) (lf 17068593) (lf 17068593)) (node (lf 8671741968485542) (lf 14527773581362) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 211265) (lf 32791128120) (lf 211265) (lf 211265)))) (node (node (node (lf 22722974343) (lf 219519) (lf 8315766725174314) (lf 22722974343)) (node (lf 31855037069) (lf 33338486856) (lf 31855037069) (lf 31855037069)) (node (lf 8389164252632206) (lf 7894517940256822) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 25579378755668) (lf 15961199505416) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 8139287) (lf 22591328284) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 8951419473799192) (lf 93751) (lf 93751)) (node (lf 65385173) (lf 28361955340) (lf 65385173) (lf 65385173)) (node (lf 33353327) (lf 11701116228620) (lf 33353327) (lf 33353327))) (node (node (lf 30241275545) (lf 13425310200886) (lf 30241275545) (lf 30241275545)) (node (lf 21723960596508) (lf 6767240414255134) (lf 21723960596508) (lf 21723960596508)) (node (lf 6381115388755739682) (lf 29973575716) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 199973) (lf 21513662484) (lf 199973) (lf 199973))) (node (node (lf 14107824649) (lf 22590017566) (lf 14107824649) (lf 14107824649)) (node (lf 14595424355460) (lf 12804923350060) (lf 14595424355460) (lf 14595424355460)) (node (lf 33481411241) (lf 28371355708) (lf 33481411241) (lf 33481411241)) (node (lf 211277) (lf 6274522567693348) (lf 211277) (lf 211277)))))) (node (node (node (node (node (lf 5639) (lf 210255) (lf 8174478674646052) (lf 5639)) (node (lf 31319216807) (lf 25811255326) (lf 31319216807) (lf 31319216807)) (node (lf 20746823) (lf 17065547160620) (lf 20746823) (lf 20746823)) (node (lf 8741766846058664) (lf 31733897276) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27022144137) (lf 205185) (lf 16240641863722) (lf 27022144137)) (node (lf 16241464264844) (lf 34145369166) (lf 16241464264844) (lf 16241464264844)) (node (lf 25469519) (lf 7473267544726582) (lf 25469519) (lf 25469519)) (node (lf 125683) (lf 15961199507464) (lf 125683) (lf 125683))) (node (node (lf 40185491) (lf 25812566044) (lf 40185491) (lf 40185491)) (node (lf 5586648824694721558) (lf 12528165338140) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 65385161) (lf 14523468636172) (lf 65385161) (lf 65385161)) (node (lf 17557085609182) (lf 8174475453420556) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 15418974878872) (lf 15419383005238) (lf 15418974878872) (lf 15418974878872)) (node (lf 17062723131) (lf 12528165346334) (lf 17062723131) (lf 17062723131)) (node (lf 124647) (lf 16246159497252) (lf 124647) (lf 124647)) (node (lf 197927) (lf 6203876797598740) (lf 197927) (lf 197927)))) (node (node (node (lf 83603) (lf 215387) (lf 14315683870756) (lf 83603)) (node (lf 5372024291182269986) (lf 34135407656) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28104298121) (lf 7050091661656108) (lf 28104298121) (lf 28104298121)) (node (lf 25028547102764) (lf 6202088480577544) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 44899979) (lf 34350) (lf 23638077488) (lf 44899979)) (node (lf 14910510607) (lf 7892177451498520) (lf 14910510607) (lf 14910510607)) (node (lf 6128983214411523140) (lf 8740317803096122) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400503) (lf 9776971914252) (lf 65400503) (lf 65400503))) (node (node (lf 9857679021582344) (lf 14594742986782) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8739122729) (lf 12804923349020) (lf 8739122729) (lf 8739122729)) (node (lf 113307) (lf 14522126978062) (lf 113307) (lf 113307)) (node (lf 201987) (lf 13075507343372) (lf 201987) (lf 201987))) (node (node (lf 10280714512909316) (lf 15418975371328) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17062190623) (lf 8950045889560606) (lf 17062190623) (lf 17062190623)) (node (lf 30722629) (lf 16383598976038) (lf 30722629) (lf 30722629)) (node (lf 204081) (lf 22053679140) (lf 204081) (lf 204081)))) (node (node (node (lf 43324037) (lf 204137) (lf 12254362756134) (lf 43324037)) (node (lf 14642600491) (lf 55617582) (lf 14642600491) (lf 14642600491)) (node (lf 54367883) (lf 8740315924047916) (lf 54367883) (lf 54367883)) (node (lf 66969295) (lf 14315161690120) (lf 66969295) (lf 66969295))) (node (node (lf 73231) (lf 55674452) (lf 15966836652082) (lf 73231)) (node (lf 20899323729960) (lf 7893139524179992) (lf 20899323729960) (lf 20899323729960)) (node (lf 114393) (lf 8952252160589908) (lf 114393) (lf 114393)) (node (lf 33484826856) (lf 21511565324) (lf 33484826856) (lf 33484826856))) (node (node (lf 41760403) (lf 26217569324) (lf 41760403) (lf 41760403)) (node (lf 8471737899) (lf 15417615608860) (lf 8471737899) (lf 8471737899)) (node (lf 47645) (lf 14522128550932) (lf 47645) (lf 47645)) (node (lf 197903) (lf 8598474628040716) (lf 197903) (lf 197903))) (node (node (lf 31052354215) (lf 39860248) (lf 31052354215) (lf 31052354215)) (node (lf 17480431529118) (lf 17065010289704) (lf 17480431529118) (lf 17480431529118)) (node (lf 29150759) (lf 16246161070122) (lf 29150759) (lf 29150759)) (node (lf 210235) (lf 16240655521834) (lf 210235) (lf 210235)))) (node (node (node (lf 52236935) (lf 203659) (lf 12117459623978) (lf 52236935)) (node (lf 14645746189) (lf 30113579066) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732934) (lf 17068231524398) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32004743344) (lf 7330049980126216) (lf 32004743344) (lf 32004743344))) (node (node (lf 11416121877) (lf 13424765463576) (lf 15969252575292) (lf 11416121877)) (node (lf 8527424342803602) (lf 7472301445513240) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 23374409) (lf 29966235656) (lf 23374409) (lf 23374409)) (node (lf 65923821) (lf 8314800625960972) (lf 65923821) (lf 65923821))) (node (node (lf 10069198377856014) (lf 17477875334188) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17205419664538) (lf 17484844941340) (lf 17205419664538) (lf 17205419664538)) (node (lf 15491736383696) (lf 58540088) (lf 15491736383696) (lf 15491736383696)) (node (lf 215325) (lf 12251141530638) (lf 215325) (lf 215325))) (node (node (lf 14107824679) (lf 45111324) (lf 14107824679) (lf 14107824679)) (node (lf 50684064) (lf 8950047231737896) (lf 50684064) (lf 50684064)) (node (lf 12673603213496360) (lf 58488888) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 222127) (lf 31717382204) (lf 222127) (lf 222127))))) (node (node (node (node (lf 69253) (lf 221519) (lf 12116655366180) (lf 69253)) (node (lf 31317117577) (lf 33327476766) (lf 31317117577) (lf 31317117577)) (node (lf 52792967) (lf 7049404466883628) (lf 52792967) (lf 52792967)) (node (lf 29152811) (lf 15352410447934) (lf 29152811) (lf 29152811))) (node (node (lf 7048439726935172) (lf 51195928) (lf 14316489177130) (lf 7048439726935172)) (node (lf 14911036971) (lf 33344778336) (lf 14911036971) (lf 14911036971)) (node (lf 54894281) (lf 8951423500331062) (lf 54894281) (lf 54894281)) (node (lf 65399525) (lf 8386955540200456) (lf 65399525) (lf 65399525))) (node (node (lf 41758355) (lf 28505319452) (lf 41758355) (lf 41758355)) (node (lf 5588619561984085014) (lf 22560657436) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 47691) (lf 18812270604) (lf 47691) (lf 47691)) (node (lf 8989227831901374) (lf 6274931663331340) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 20003) (lf 17480967322678) (lf 20003) (lf 20003)) (node (lf 8740691487) (lf 17475986545694) (lf 8740691487) (lf 8740691487)) (node (lf 120483) (lf 14522670142502) (lf 120483) (lf 120483)) (node (lf 207143) (lf 11702191019028) (lf 207143) (lf 207143)))) (node (node (node (lf 3412485) (lf 213345) (lf 8316590553594916) (lf 3412485)) (node (lf 25144153739) (lf 25814925356) (lf 25144153739) (lf 25144153739)) (node (lf 31325522569) (lf 8738941534502956) (lf 31325522569) (lf 31325522569)) (node (lf 62245549) (lf 6905775927597064) (lf 62245549) (lf 62245549))) (node (node (lf 7118946179815563) (lf 51211318) (lf 16791205081136) (lf 7118946179815563)) (node (lf 14914706959) (lf 6766964731039768) (lf 14914706959) (lf 14914706959)) (node (lf 8600134121530564) (lf 7472856570040384) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973367) (lf 11015017211916) (lf 66973367) (lf 66973367))) (node (node (lf 29167530633) (lf 17476666063902) (lf 29167530633) (lf 29167530633)) (node (lf 16255315497) (lf 24441805852) (lf 16255315497) (lf 16255315497)) (node (lf 128723) (lf 12113708605454) (lf 128723) (lf 128723)) (node (lf 208131) (lf 13075507345420) (lf 208131) (lf 208131))) (node (node (lf 60117669) (lf 17480969944128) (lf 60117669) (lf 60117669)) (node (lf 25954184863) (lf 7895889108576286) (lf 25954184863) (lf 25954184863)) (node (lf 64344805) (lf 15348110221354) (lf 64344805) (lf 64344805)) (node (lf 199987) (lf 11704633152550) (lf 199987) (lf 199987)))) (node (node (node (lf 51714693) (lf 200045) (lf 15965226037286) (lf 51714693)) (node (lf 8199099917) (lf 25012237366) (lf 8199099917) (lf 8199099917)) (node (lf 19696141) (lf 8953896059334700) (lf 19696141) (lf 19696141)) (node (lf 62773937) (lf 11288263542792) (lf 62773937) (lf 62773937))) (node (node (lf 9505144613639174) (lf 65095288) (lf 8316592432643122) (lf 9505144613639174)) (node (lf 50684585) (lf 15413589072920) (lf 50684585) (lf 50684585)) (node (lf 108231) (lf 14519709476872) (lf 108231) (lf 108231)) (node (lf 33484296408) (lf 15964430192652) (lf 33484296408) (lf 33484296408))) (node (node (lf 49100427) (lf 13425307579436) (lf 49100427) (lf 49100427)) (node (lf 8471209515) (lf 17067426214940) (lf 8471209515) (lf 8471209515)) (node (lf 49759) (lf 28358766612) (lf 49759) (lf 49759)) (node (lf 199957) (lf 21512089614) (lf 199957) (lf 199957))) (node (node (lf 15828072088710) (lf 39869464) (lf 15828072088710) (lf 15828072088710)) (node (lf 17071677) (lf 7893828866436136) (lf 17071677) (lf 17071677)) (node (lf 61198023) (lf 16795916888106) (lf 61198023) (lf 61198023)) (node (lf 198973) (lf 13080364874800) (lf 198973) (lf 198973)))) (node (node (node (lf 70153) (lf 221561) (lf 8174891796815914) (lf 70153)) (node (lf 31856089771) (lf 27699223616) (lf 31856089771) (lf 31856089771)) (node (lf 6020685853350202382) (lf 17484844941358) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 64875251) (lf 12112897269768) (lf 64875251) (lf 64875251))) (node (node (lf 9716662896962052) (lf 14594741413912) (lf 16245742149692) (lf 9716662896962052)) (node (lf 64309909) (lf 7895063669542936) (lf 64309909) (lf 64309909)) (node (lf 31769177) (lf 15352396292104) (lf 31769177) (lf 31769177)) (node (lf 65661148) (lf 11426238319628) (lf 65661148) (lf 65661148))) (node (node (lf 25677346447) (lf 26221245486) (lf 25677346447) (lf 25677346447)) (node (lf 8740173357) (lf 6555859302240286) (lf 8740173357) (lf 8740173357)) (node (lf 54885) (lf 15346766466084) (lf 54885) (lf 54885)) (node (lf 210207) (lf 13488094214158) (lf 210207) (lf 210207))) (node (node (lf 14105727525) (lf 50364444) (lf 14105727525) (lf 14105727525)) (node (lf 102083) (lf 7895890450753576) (lf 102083) (lf 102083)) (node (lf 65393383) (lf 31197024312) (lf 65393383) (lf 65393383)) (node (lf 209221) (lf 5992772710976548) (lf 209221) (lf 209221))))) (node (node (node (node (lf 99973) (lf 217429) (lf 6697284791723044) (lf 99973)) (node (lf 8174891678910600) (lf 24471694376) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 102985) (lf 8949360573836332) (lf 102985) (lf 102985)) (node (lf 62248619) (lf 16386432490600) (lf 62248619) (lf 62248619))) (node (node (lf 3938827) (lf 42810398) (lf 16790399776810) (lf 3938827)) (node (lf 8468585999) (lf 11840162641944) (lf 8468585999) (lf 8468585999)) (node (lf 43603) (lf 7472306008916026) (lf 43603) (lf 43603)) (node (lf 125653) (lf 8388192490790920) (lf 125653) (lf 125653))) (node (node (lf 48049799) (lf 33337176092) (lf 48049799) (lf 48049799)) (node (lf 24608853655) (lf 13766462820380) (lf 24608853655) (lf 24608853655)) (node (lf 63051) (lf 15349981412364) (lf 63051) (lf 63051)) (node (lf 31769153) (lf 7330462833860620) (lf 31769153) (lf 31769153))) (node (node (lf 85667) (lf 15418170064954) (lf 85667) (lf 85667)) (node (lf 8471211551) (lf 8738252460682270) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 29974097958) (lf 117349) (lf 117349)) (node (lf 203051) (lf 12114506833940) (lf 203051) (lf 203051)))) (node (node (node (lf 5511685) (lf 220075) (lf 11704606938150) (lf 5511685)) (node (lf 16105367230114) (lf 30109909036) (lf 16105367230114) (lf 16105367230114)) (node (lf 7614145052117128) (lf 7895066353897516) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 17074804303) (lf 6694807132445704) (lf 17074804303) (lf 17074804303))) (node (node (lf 11811341) (lf 50364451) (lf 15966568216624) (lf 11811341)) (node (lf 8737021485) (lf 8948395816800280) (lf 8737021485) (lf 8737021485)) (node (lf 8600133718083732) (lf 7895893671979072) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31779433) (lf 10189287729164) (lf 31779433) (lf 31779433))) (node (node (lf 14864921996424) (lf 13424769657896) (lf 14864921996424) (lf 14864921996424)) (node (lf 16257413657) (lf 27669322780) (lf 16257413657) (lf 16257413657)) (node (lf 128667) (lf 28357195790) (lf 128667) (lf 128667)) (node (lf 201993) (lf 16236615333900) (lf 201993) (lf 201993))) (node (node (lf 85543) (lf 17070121873486) (lf 85543) (lf 85543)) (node (lf 34275686071) (lf 8953894180286494) (lf 34275686071) (lf 34275686071)) (node (lf 62245573) (lf 28364535850) (lf 62245573) (lf 62245573)) (node (lf 214327) (lf 15965240741926) (lf 214327) (lf 214327)))) (node (node (node (lf 69127) (lf 197999) (lf 14315952306214) (lf 69127)) (node (lf 6588484109) (lf 28501911606) (lf 6588484109) (lf 6588484109)) (node (lf 28609037) (lf 17066889341998) (lf 28609037) (lf 28609037)) (node (lf 62247633) (lf 11425702497288) (lf 62247633) (lf 62247633))) (node (node (lf 27690344074) (lf 66668158) (lf 31165806648) (lf 27690344074)) (node (lf 10774259678340642) (lf 8738251655375896) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 126687) (lf 14522125405192) (lf 126687) (lf 126687)) (node (lf 128755) (lf 5992632050796556) (lf 128755) (lf 128755))) (node (node (lf 9998687764228108) (lf 13770112929836) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5660817894048289818) (lf 17068231524380) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 115423) (lf 14527765717012) (lf 115423) (lf 115423)) (node (lf 208149) (lf 11426506755086) (lf 208149) (lf 208149))) (node (node (lf 6587436581) (lf 26883428376) (lf 6587436581) (lf 6587436581)) (node (lf 8740172337) (lf 7894103744345128) (lf 8740172337) (lf 8740172337)) (node (lf 62770855) (lf 16247773255728) (lf 62770855) (lf 62770855)) (node (lf 207165) (lf 25543343160) (lf 207165) (lf 207165)))) (node (node (node (lf 4758337233296296964) (lf 210303) (lf 12254899627050) (lf 4758337233296296964)) (node (lf 23801973389) (lf 34141699136) (lf 23801973389) (lf 23801973389)) (node (lf 32132404879) (lf 8738530559816758) (lf 32132404879) (lf 32132404879)) (node (lf 125557) (lf 7330599735944200) (lf 125557) (lf 125557))) (node (node (lf 55913093) (lf 17068642594840) (lf 16386939738172) (lf 55913093)) (node (lf 32795871380) (lf 8739900922829848) (lf 32795871380) (lf 32795871380)) (node (lf 31765017) (lf 16383591111688) (lf 31765017) (lf 31765017)) (node (lf 130687) (lf 8385306809617420) (lf 130687) (lf 130687))) (node (node (lf 7824008820896910) (lf 33328787502) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 11122667829090332) (lf 11840968480798) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 58983) (lf 28362960932) (lf 58983) (lf 58983)) (node (lf 218399) (lf 16374323247118) (lf 218399) (lf 218399))) (node (node (lf 7663276553) (lf 58769436) (lf 7663276553) (lf 7663276553)) (node (lf 22317573) (lf 8952246255009832) (lf 22317573) (lf 22317573)) (node (lf 65393381) (lf 32804497464) (lf 65393381) (lf 65393381)) (node (lf 214345) (lf 11429460593700) (lf 214345) (lf 214345))))) (node (node (node (node (lf 99975) (lf 214359) (lf 16239836557348) (lf 99975)) (node (lf 87595) (lf 27692932136) (lf 87595) (lf 87595)) (node (lf 14114132489) (lf 7471891813004332) (lf 14114132489) (lf 14114132489)) (node (lf 65918635) (lf 5216926054750216) (lf 65918635) (lf 65918635))) (node (node (lf 40704651) (lf 51204136) (lf 8598066337709098) (lf 40704651)) (node (lf 6319525391) (lf 15413589063704) (lf 6319525391) (lf 6319525391)) (node (lf 124627) (lf 7895068232945722) (lf 124627) (lf 124627)) (node (lf 33353271) (lf 5780013988191244) (lf 33353271) (lf 33353271))) (node (node (lf 9855475836790792) (lf 21918931998) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16930540709030) (lf 17065010286620) (lf 16930540709030) (lf 16930540709030)) (node (lf 114397) (lf 14519711049742) (lf 114397) (lf 114397)) (node (lf 197891) (lf 8597100238495756) (lf 197891) (lf 197891))) (node (node (lf 10276865685341188) (lf 17479754382394) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17062196767) (lf 7894102402167838) (lf 17062196767) (lf 17062196767)) (node (lf 27576869) (lf 14526159816742) (lf 27576869) (lf 27576869)) (node (lf 216367) (lf 8386957150813204) (lf 216367) (lf 216367)))) (node (node (node (lf 18098693) (lf 209251) (lf 8174891259944998) (lf 18098693)) (node (lf 88621) (lf 48788526) (lf 88621) (lf 88621)) (node (lf 8177645701662856) (lf 7895478670761004) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 66969323) (lf 7328538151626760) (lf 66969323) (lf 66969323))) (node (node (lf 23122482308) (lf 52465731) (lf 7331842055243824) (lf 23122482308)) (node (lf 10700453750265896) (lf 6767239608948760) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 36375) (lf 8951013599386696) (lf 36375) (lf 36375)) (node (lf 31765049) (lf 11291505739788) (lf 31765049) (lf 31765049))) (node (node (lf 7616019) (lf 13770111881256) (lf 7616019) (lf 7616019)) (node (lf 10985779033828376) (lf 34124356636) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 49757) (lf 15971275821070) (lf 49757) (lf 49757)) (node (lf 203021) (lf 8175849842965516) (lf 203021) (lf 203021))) (node (node (lf 5299825134215644166) (lf 17072546181216) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17480567059638) (lf 12529507523624) (lf 17480567059638) (lf 17480567059638)) (node (lf 60132005) (lf 14526160865322) (lf 60132005) (lf 60132005)) (node (lf 202041) (lf 22858985514) (lf 202041) (lf 202041)))) (node (node (node (lf 18632199) (lf 199029) (lf 16789862905894) (lf 18632199)) (node (lf 14642600461) (lf 25818595386) (lf 14642600461) (lf 14642600461)) (node (lf 11688645606020108) (lf 17067426214958) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 32005804240) (lf 6274518809596936) (lf 32005804240) (lf 32005804240))) (node (node (lf 13380115) (lf 13421544225816) (lf 15968447265852) (lf 13380115)) (node (lf 48064147) (lf 7894101596861464) (lf 48064147) (lf 48064147)) (node (lf 126615) (lf 14523736024072) (lf 126615) (lf 126615)) (node (lf 66975467) (lf 11288800413708) (lf 66975467) (lf 66975467))) (node (node (lf 9998691925764108) (lf 15416291016748) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 33738815147) (lf 17070110579740) (lf 33738815147) (lf 33738815147)) (node (lf 115297) (lf 16795911120916) (lf 115297) (lf 115297)) (node (lf 218393) (lf 6204150870201358) (lf 218393) (lf 218393))) (node (node (lf 7663276583) (lf 33325903896) (lf 7663276583) (lf 7663276583)) (node (lf 11263474171670576) (lf 7261197358891048) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 119401) (lf 15971285258290) (lf 119401) (lf 119401)) (node (lf 213313) (lf 25543343164) (lf 213313) (lf 213313)))) (node (node (node (lf 27017941639) (lf 221567) (lf 22832771114) (lf 27017941639)) (node (lf 12117892221068) (lf 34143796296) (lf 12117892221068) (lf 12117892221068)) (node (lf 8389164252630158) (lf 8738942876680246) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 25579782195284) (lf 16785836371976) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 14430743) (lf 24470383644) (lf 14430743) (lf 14430743)) (node (lf 8470687283) (lf 8741137873420312) (lf 8470687283) (lf 8470687283)) (node (lf 56994457) (lf 29972568076) (lf 56994457) (lf 56994457)) (node (lf 33349183) (lf 11701117277196) (lf 33349183) (lf 33349183))) (node (node (lf 30249665183) (lf 13426115510326) (lf 30249665183) (lf 30249665183)) (node (lf 97855) (lf 7048715393062942) (lf 97855) (lf 97855)) (node (lf 118501) (lf 14525353983012) (lf 118501) (lf 118501)) (node (lf 202021) (lf 21513664532) (lf 202021) (lf 202021))) (node (node (lf 23800925861) (lf 23126890526) (lf 23800925861) (lf 23800925861)) (node (lf 15694935983236) (lf 13217241783340) (lf 15694935983236) (lf 15694935983236)) (node (lf 65393353) (lf 28374507580) (lf 65393353) (lf 65393353)) (node (lf 212301) (lf 11704337454116) (lf 212301) (lf 212301)))))) (node (node (node (node (node (lf 9735) (lf 213327) (lf 8315216164049956) (lf 9735)) (node (lf 31317118601) (lf 26885001246) (lf 31317118601) (lf 31317118601)) (node (lf 5876288089845695494) (lf 17477865593900) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 120427) (lf 31999188028) (lf 120427) (lf 120427))) (node (node (lf 11565309168772) (lf 209281) (lf 16790399774762) (lf 11565309168772)) (node (lf 6589011495) (lf 30120394836) (lf 6589011495) (lf 6589011495)) (node (lf 13040393801) (lf 8951011183467574) (lf 13040393801) (lf 13040393801)) (node (lf 65399525) (lf 16236078462984) (lf 65399525) (lf 65399525))) (node (node (lf 41759383) (lf 26222821404) (lf 41759383) (lf 41759383)) (node (lf 5588619561984091174) (lf 15414394371100) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 56988313) (lf 15348102357004) (lf 56988313) (lf 56988313)) (node (lf 17557085600958) (lf 8315212942824460) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 30115185310) (lf 17066900647990) (lf 30115185310) (lf 30115185310)) (node (lf 8740695599) (lf 12803044301854) (lf 8740695599) (lf 8740695599)) (node (lf 118467) (lf 16247770109988) (lf 118467) (lf 118467)) (node (lf 200999) (lf 11427313110036) (lf 200999) (lf 200999)))) (node (node (node (lf 99987) (lf 221531) (lf 15964957603876) (lf 99987)) (node (lf 5372023466279846922) (lf 45112364) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 29180138181) (lf 7261197895761964) (lf 29180138181) (lf 29180138181)) (node (lf 121579) (lf 9638995040264) (lf 121579) (lf 121579))) (node (node (lf 53288587) (lf 99886) (lf 13080339181616) (lf 53288587)) (node (lf 8468057615) (lf 8736602387921944) (lf 8468057615) (lf 8468057615)) (node (lf 6128138514200037396) (lf 8741142436823098) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973427) (lf 6694807669316620) (lf 66973427) (lf 66973427))) (node (node (lf 21649239689) (lf 15415081746462) (lf 21649239689) (lf 21649239689)) (node (lf 8739122713) (lf 15416273426460) (lf 8739122713) (lf 8739122713)) (node (lf 128735) (lf 15346760698894) (lf 128735) (lf 128735)) (node (lf 203659) (lf 15961736376332) (lf 203659) (lf 203659))) (node (node (lf 45437605) (lf 15419385626688) (lf 45437605) (lf 45437605)) (node (lf 25954186935) (lf 8739489411272734) (lf 25954186935) (lf 25954186935)) (node (lf 30722597) (lf 16385209588774) (lf 30722597) (lf 30722597)) (node (lf 207153) (lf 22053681188) (lf 207153) (lf 207153)))) (node (node (node (lf 51712645) (lf 207209) (lf 8175028698899494) (lf 51712645)) (node (lf 8199099941) (lf 58769454) (lf 8199099941) (lf 8199099941)) (node (lf 16108059722890) (lf 8951422158153772) (lf 16108059722890) (lf 16108059722890)) (node (lf 17486886587598) (lf 16239307053064) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10611334663) (lf 58803808) (lf 16241715607602) (lf 10611334663)) (node (lf 25950509737) (lf 8737564460603416) (lf 25950509737) (lf 25950509737)) (node (lf 111303) (lf 8953903038656608) (lf 111303) (lf 111303)) (node (lf 33484826840) (lf 21511567372) (lf 33484826840) (lf 33484826840))) (node (node (lf 41760395) (lf 12530072972332) (lf 41760395) (lf 41760395)) (node (lf 8202774059) (lf 17479207775260) (lf 8202774059) (lf 8202774059)) (node (lf 59095765) (lf 14522665423892) (lf 59095765) (lf 59095765)) (node (lf 206095) (lf 8319473550413836) (lf 206095) (lf 206095))) (node (node (lf 31052353159) (lf 21246262296) (lf 31052353159) (lf 31052353159)) (node (lf 98881) (lf 17477328722984) (lf 98881) (lf 98881)) (node (lf 27037223) (lf 16247771682858) (lf 27037223) (lf 27037223)) (node (lf 212283) (lf 16790411339818) (lf 212283) (lf 212283)))) (node (node (node (lf 43851399) (lf 213369) (lf 12117460672554) (lf 43851399)) (node (lf 5408123594653062156) (lf 33334816826) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 6020121941324106766) (lf 17480549957678) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 31736307888) (lf 8385581150655496) (lf 31736307888) (lf 31736307888))) (node (node (lf 9712814068605956) (lf 13425302336536) (lf 16244131530812) (lf 9712814068605956)) (node (lf 47008405) (lf 7894513913724952) (lf 47008405) (lf 47008405)) (node (lf 31765077) (lf 14525346642952) (lf 31765077) (lf 31765077)) (node (lf 64346845) (lf 8385169370662924) (lf 64346845) (lf 64346845))) (node (node (lf 5155429569463331854) (lf 17480964701228) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17205419660442) (lf 17488066179100) (lf 17205419660442) (lf 17205419660442)) (node (lf 15491736383648) (lf 55394364) (lf 15491736383648) (lf 15491736383648)) (node (lf 217373) (lf 6697281838933006) (lf 217373) (lf 217373))) (node (node (lf 14103629321) (lf 23580) (lf 14103629321) (lf 14103629321)) (node (lf 35395) (lf 7895065817026600) (lf 35395) (lf 35395)) (node (lf 6489412817325690920) (lf 28369779768) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 200005) (lf 31985818684) (lf 200005) (lf 200005))))) (node (node (node (node (lf 71301) (lf 211285) (lf 8174890991509540) (lf 71301)) (node (lf 31319216777) (lf 34132786206) (lf 31319216777) (lf 31319216777)) (node (lf 60661447) (lf 7471616935095340) (lf 60661447) (lf 60661447)) (node (lf 62773995) (lf 16383605267518) (lf 62773995) (lf 62773995))) (node (node (lf 13766483841670) (lf 83484) (lf 15965762910250) (lf 13766483841670)) (node (lf 8468586023) (lf 34150087776) (lf 8468586023) (lf 8468586023)) (node (lf 59089615) (lf 8741141899952182) (lf 59089615) (lf 59089615)) (node (lf 65399509) (lf 7331836686534664) (lf 65399509) (lf 65399509))) (node (node (lf 48049811) (lf 30107549724) (lf 48049811) (lf 48049811)) (node (lf 5588619561848556566) (lf 12529507520540) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 63069) (lf 28356671500) (lf 63069) (lf 63069)) (node (lf 33354337) (lf 12113433092108) (lf 33354337) (lf 33354337))) (node (node (lf 22051) (lf 13219146793018) (lf 22051) (lf 22051)) (node (lf 17062723119) (lf 6556821374921758) (lf 17062723119) (lf 17062723119)) (node (lf 124611) (lf 15347303863334) (lf 124611) (lf 124611)) (node (lf 208167) (lf 6696732888421396) (lf 208167) (lf 208167)))) (node (node (node (lf 5509637) (lf 215393) (lf 8319476771639332) (lf 5509637)) (node (lf 31590275755) (lf 26888671276) (lf 31590275755) (lf 31590275755)) (node (lf 29180138121) (lf 8950047768608812) (lf 29180138121) (lf 29180138121)) (node (lf 121517) (lf 7327988395808776) (lf 121517) (lf 121517))) (node (node (lf 72205) (lf 48842298) (lf 13080339183664) (lf 72205)) (node (lf 5444222897855681550) (lf 7470652178059288) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 7755433910044820) (lf 8739493974675520) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64868023) (lf 5850795049756684) (lf 64868023) (lf 64868023))) (node (node (lf 11015690987656) (lf 17480961031198) (lf 11015690987656) (lf 11015690987656)) (node (lf 16255315481) (lf 24979725340) (lf 16255315481) (lf 16255315481)) (node (lf 108187) (lf 14523737596942) (lf 108187) (lf 108187)) (node (lf 209815) (lf 13487825778700) (lf 209815) (lf 209815))) (node (node (lf 45435525) (lf 14183106911304) (lf 45435525) (lf 45435525)) (node (lf 34276212407) (lf 8951420279105566) (lf 34276212407) (lf 34276212407)) (node (lf 61196997) (lf 14523744937002) (lf 61196997) (lf 61196997)) (node (lf 202035) (lf 12116950016038) (lf 202035) (lf 202035)))) (node (node (node (lf 43330181) (lf 203117) (lf 16377544470566) (lf 43330181)) (node (lf 14645746219) (lf 25817546806) (lf 14645746219) (lf 14645746219)) (node (lf 28615237) (lf 12806265531438) (lf 28615237) (lf 28615237)) (node (lf 62771921) (lf 7329637663262728) (lf 62771921) (lf 62771921))) (node (node (lf 9505146761122822) (lf 65073219) (lf 25517652024) (lf 9505146761122822)) (node (lf 25816291496) (lf 17062862806040) (lf 25816291496) (lf 25816291496)) (node (lf 126675) (lf 28361953288) (lf 126675) (lf 126675)) (node (lf 128635) (lf 16239308101644) (lf 128635) (lf 128635))) (node (node (lf 12803069781130) (lf 13217267744812) (lf 12803069781130) (lf 12803069781130)) (node (lf 5658706694147429402) (lf 17479744648220) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 48719) (lf 28358768660) (lf 48719) (lf 48719)) (node (lf 202005) (lf 21512091662) (lf 202005) (lf 202005))) (node (node (lf 8104935117636742) (lf 24467500056) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740696625) (lf 8738253802859560) (lf 8740696625) (lf 8740696625)) (node (lf 61197991) (lf 28366106672) (lf 61197991) (lf 61197991)) (node (lf 199997) (lf 23932727346) (lf 199997) (lf 199997)))) (node (node (node (lf 9808654857) (lf 199555) (lf 8315629286219818) (lf 9808654857)) (node (lf 23264578189) (lf 28504533056) (lf 23264578189) (lf 23264578189)) (node (lf 28105873039) (lf 17488066179118) (lf 28105873039) (lf 28105873039)) (node (lf 64349875) (lf 7330462296989704) (lf 64349875) (lf 64349875))) (node (node (lf 40184467) (lf 15415080173592) (lf 16248963387452) (lf 40184467)) (node (lf 46745748) (lf 8739488605966360) (lf 46745748) (lf 46745748)) (node (lf 25473561) (lf 15971274248200) (lf 25473561) (lf 25473561)) (node (lf 65657052) (lf 11426239368204) (lf 65657052) (lf 65657052))) (node (node (lf 25677344399) (lf 25812566062) (lf 25677344399) (lf 25677344399)) (node (lf 8740173341) (lf 6766965536346142) (lf 8740173341) (lf 8740173341)) (node (lf 58981) (lf 14522669618212) (lf 58981) (lf 58981)) (node (lf 213279) (lf 14312731080718) (lf 213279) (lf 213279))) (node (node (lf 7661177353) (lf 52465692) (lf 7661177353) (lf 7661177353)) (node (lf 104131) (lf 8740315387177000) (lf 104131) (lf 104131)) (node (lf 61198025) (lf 31730751544) (lf 61198025) (lf 61198025)) (node (lf 209223) (lf 6203878945082404) (lf 209223) (lf 209223))))) (node (node (node (node (lf 71303) (lf 221525) (lf 8315765919867940) (lf 71303)) (node (lf 15965644998792) (lf 25008567336) (lf 15965644998792) (lf 15965644998792)) (node (lf 14114132549) (lf 6768204365984812) (lf 14114132549) (lf 14114132549)) (node (lf 65920747) (lf 16798746208360) (lf 65920747) (lf 65920747))) (node (node (lf 11278859) (lf 41453086) (lf 6909216464862250) (lf 11278859)) (node (lf 14914708015) (lf 12527360030744) (lf 14914708015) (lf 14914708015)) (node (lf 42563) (lf 7894518477127738) (lf 42563) (lf 42563)) (node (lf 126583) (lf 8599298724896776) (lf 126583) (lf 126583))) (node (node (lf 78361) (lf 34142485532) (lf 78361) (lf 78361)) (node (lf 25683644055) (lf 14178781253660) (lf 25683644055) (lf 25683644055)) (node (lf 38427) (lf 15971275296780) (lf 38427) (lf 38427)) (node (lf 51572699200) (lf 8174887770284044) (lf 51572699200) (lf 51572699200))) (node (node (lf 87715) (lf 15419384053818) (lf 87715) (lf 87715)) (node (lf 17062196791) (lf 8949358694788126) (lf 17062196791) (lf 17062196791)) (node (lf 28627557) (lf 28363487270) (lf 28627557) (lf 28627557)) (node (lf 207147) (lf 12114507882516) (lf 207147) (lf 207147)))) (node (node (node (lf 9705989) (lf 221537) (lf 6696735304340518) (lf 9705989)) (node (lf 16103487915146) (lf 33331146796) (lf 16103487915146) (lf 16103487915146)) (node (lf 8177095005538440) (lf 8739491290320940) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 17074789935) (lf 7328125834763272) (lf 17074789935) (lf 17074789935))) (node (node (lf 9432439138292740) (lf 50415168) (lf 16241447172144) (lf 9432439138292740)) (node (lf 8737021481) (lf 11840163174424) (lf 8737021481) (lf 8737021481)) (node (lf 45639) (lf 8951424842508352) (lf 45639) (lf 45639)) (node (lf 31779385) (lf 10189288777740) (lf 31779385) (lf 31779385))) (node (node (lf 14864921995400) (lf 12804414010408) (lf 14864921995400) (lf 14864921995400)) (node (lf 16255308313) (lf 28476202012) (lf 16255308313) (lf 16255308313)) (node (lf 8811378329097370) (lf 29967808526) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 206089) (lf 16374054811660) (lf 206089) (lf 206089))) (node (node (lf 7394316839) (lf 15421668114516) (lf 7394316839) (lf 7394316839)) (node (lf 34275686047) (lf 11842310658088) (lf 34275686047) (lf 34275686047)) (node (lf 62245541) (lf 29975148586) (lf 62245541) (lf 62245541)) (node (lf 219447) (lf 16240118650918) (lf 219447) (lf 219447)))) (node (node (node (lf 3936775) (lf 205711) (lf 15965226039334) (lf 3936775)) (node (lf 14642600485) (lf 30112530486) (lf 14642600485) (lf 14642600485)) (node (lf 11688645606020164) (lf 17479207775278) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 62247601) (lf 7329775102217224) (lf 62247601) (lf 62247601))) (node (node (lf 27690344070) (lf 66649155) (lf 31703726136) (lf 27690344070)) (node (lf 10774259140674578) (lf 8949357889481752) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 114327) (lf 14522662278152) (lf 114327) (lf 114327)) (node (lf 128747) (lf 6203738284902412) (lf 128747) (lf 128747))) (node (node (lf 9998691925767188) (lf 14182429793324) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25684698795) (lf 17480549957660) (lf 25684698795) (lf 25684698795)) (node (lf 114383) (lf 15971277393940) (lf 114383) (lf 114383)) (node (lf 211225) (lf 11426507803662) (lf 211225) (lf 211225))) (node (node (lf 7661178405) (lf 27688737816) (lf 7661178405) (lf 7661178405)) (node (lf 17070649) (lf 8738528680768552) (lf 17070649) (lf 17070649)) (node (lf 64868007) (lf 28366630962) (lf 64868007) (lf 64868007)) (node (lf 208189) (lf 31180509240) (lf 208189) (lf 208189)))) (node (node (node (lf 9293627408781830) (lf 211867) (lf 6697285597029418) (lf 9293627408781830)) (node (lf 31856089765) (lf 28506630216) (lf 31856089765) (lf 31856089765)) (node (lf 8389164252632262) (lf 8949636793922614) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 25579782202468) (lf 18269368328) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 14588969297028) (lf 17480959458328) (lf 14588969297028) (lf 14588969297028)) (node (lf 32795871380) (lf 7895888303269912) (lf 32795871380) (lf 32795871380)) (node (lf 59093717) (lf 16385201724424) (lf 59093717) (lf 59093717)) (node (lf 33355375) (lf 6204150601765900) (lf 33355375) (lf 33355375))) (node (node (lf 7824008685366414) (lf 34134096942) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 21723960603692) (lf 6415396690745374) (lf 21723960603692) (lf 21723960603692)) (node (lf 58987) (lf 29973573668) (lf 58987) (lf 58987)) (node (lf 220447) (lf 8390117441460238) (lf 220447) (lf 220447))) (node (node (lf 14107828777) (lf 65073180) (lf 14107828777) (lf 14107828777)) (node (lf 5840189336398889988) (lf 8953895522463784) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61197001) (lf 28369779772) (lf 61197001) (lf 61197001)) (node (lf 216393) (lf 8174203796737060) (lf 216393) (lf 216393))))) (node (node (node (node (lf 75403) (lf 221527) (lf 16789594468388) (lf 75403)) (node (lf 7931189803) (lf 28498241576) (lf 7931189803) (lf 7931189803)) (node (lf 5912387943877872708) (lf 7894104281216044) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61707947) (lf 11013942417416) (lf 61707947) (lf 61707947))) (node (node (lf 44898955) (lf 45172268) (lf 8387372420466730) (lf 44898955)) (node (lf 14910510631) (lf 17062862796824) (lf 14910510631) (lf 14910510631)) (node (lf 108179) (lf 8950599403475002) (lf 108179) (lf 108179)) (node (lf 65400563) (lf 5850382732893196) (lf 65400563) (lf 65400563))) (node (node (lf 9857674860046344) (lf 13425303909406) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16930540709014) (lf 17477328719900) (lf 16930540709014) (lf 16930540709014)) (node (lf 113363) (lf 29972569102) (lf 113363) (lf 113363)) (node (lf 199555) (lf 12250873095180) (lf 199555) (lf 199555))) (node (node (lf 10280714513697314) (lf 17480968371258) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8470158879) (lf 8738527338591262) (lf 8470158879) (lf 8470158879)) (node (lf 30726757) (lf 15971282112550) (lf 30726757) (lf 30726757)) (node (lf 198961) (lf 11429486808100) (lf 198961) (lf 198961)))) (node (node (node (lf 18106885) (lf 199017) (lf 8315628749348902) (lf 18106885)) (node (lf 6588487205) (lf 50364462) (lf 6588487205) (lf 6588487205)) (node (lf 104011) (lf 8739903607184428) (lf 104011) (lf 104011)) (node (lf 62772943) (lf 11703821554696) (lf 62772943) (lf 62772943))) (node (node (lf 45161098) (lf 52528712) (lf 8600953361059888) (lf 45161098)) (node (lf 20897309677608) (lf 7048714587756568) (lf 20897309677608) (lf 20897309677608)) (node (lf 60951) (lf 8951425916250184) (lf 60951) (lf 60951)) (node (lf 6777679273082794040) (lf 11428944694284) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7616011) (lf 15419379335208) (lf 7616011) (lf 7616011)) (node (lf 10985779033821208) (lf 12806265531420) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 25475613) (lf 15972886433806) (lf 25475613) (lf 25475613)) (node (lf 204045) (lf 8316587332369420) (lf 204045) (lf 204045))) (node (node (lf 5299825683971458054) (lf 17484863044704) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8950050334534814) (lf 12804386479144) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 118375) (lf 14527771484202) (lf 118375) (lf 118375)) (node (lf 205113) (lf 22858987562) (lf 205113) (lf 205113)))) (node (node (node (lf 37556871) (lf 200053) (lf 8176265649489958) (lf 37556871)) (node (lf 8199096845) (lf 26892341306) (lf 8199096845) (lf 8199096845)) (node (lf 11688645606017036) (lf 17479744648238) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 32005804208) (lf 11700580406280) (lf 32005804208) (lf 32005804208))) (node (node (lf 47000211) (lf 11841667356696) (lf 16243326221372) (lf 47000211)) (node (lf 63794867) (lf 8738526533284888) (lf 63794867) (lf 63794867)) (node (lf 8670640303869078) (lf 28355620872) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66975419) (lf 6696319497816076) (lf 66975419) (lf 66975419))) (node (node (lf 81439) (lf 15419380383788) (lf 81439) (lf 81439)) (node (lf 33737762475) (lf 15421642156060) (lf 33737762475) (lf 33737762475)) (node (lf 12391577405141072) (lf 29973626916) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 220441) (lf 11701385712654) (lf 220441) (lf 220441))) (node (node (lf 6587436553) (lf 34131213336) (lf 6587436553) (lf 6587436553)) (node (lf 25954181793) (lf 7472303592996904) (lf 25954181793) (lf 25954181793)) (node (lf 16267907625) (lf 16246163167282) (lf 16267907625) (lf 16267907625)) (node (lf 215361) (lf 26348652604) (lf 215361) (lf 215361)))) (node (node (node (lf 27022135943) (lf 199041) (lf 13079533875242) (lf 27022135943)) (node (lf 16241464267940) (lf 28508203086) (lf 16241464267940) (lf 16241464267940)) (node (lf 8389164117101710) (lf 7472855227863094) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65399539) (lf 13074970474504) (lf 65399539) (lf 65399539))) (node (node (lf 8138259) (lf 26220194844) (lf 8138259) (lf 8138259)) (node (lf 7664854567) (lf 8952244107526168) (lf 7664854567) (lf 7664854567)) (node (lf 59093705) (lf 14521858017292) (lf 59093705) (lf 59093705)) (node (lf 6885977045520137278) (lf 6696731814679564) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 30249665177) (lf 14592999467062) (lf 30249665177) (lf 30249665177)) (node (lf 8740697655) (lf 7893140329486366) (lf 8740697655) (lf 8740697655)) (node (lf 120549) (lf 15349987703844) (lf 120549) (lf 120549)) (node (lf 204069) (lf 13490531108884) (lf 204069) (lf 204069))) (node (node (lf 22726658697) (lf 41442334) (lf 22726658697) (lf 22726658697)) (node (lf 8036632260609156) (lf 14179318127660) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 65393321) (lf 31193878588) (lf 65393321) (lf 65393321)) (node (lf 215373) (lf 11704338502692) (lf 215373) (lf 215373)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfea2822d8886e8af9cf27488d722ca8afa8a59cca8ba9d1e01e87ce0c983960e680aa0339c6e04ca2da8b79d161889cea06e8cd60058cf28b48e398b6c5f68a99c7a2dd9d2e07582de0fea2822d8886e8af9cf27488d722caa2ea1bc9d16188a2d98a5c3fa0c9a2e60d98afa2bfa2958bac3fa07583260c783227329cea8b983662be8afe0e585b611a62e7006801e0e68b0611b62e30fe81d60c986828b79cca11a84662bf801e0d962df1a29d051bcc1d60b783fa0c986f2007802e0d98afa0e646f31bc809605d62db73a8cd68988cf23d5a2d343790b989fe27e1bb46f3717a2a671e81d60b783fa8a09d1e8b49d2e2518b4a73c9d061e4a2860a886f23e88e4e4308cfa35c8cae74862d30b783fa8a99c7a0759cf20c98b760d9801e02585d27179cea74182a206e868617e87921698f5638f8f9a1ba84ca1269d26732a2b730a846d0b7c2de741626306e85a521ec5368989cc90b7c2de745a2b674b887a1a1a2b31749ce921ec1d672b82de8b49cca8a99c7a8b69c5e0a8a2de72b81d673c82de74586028ad9d2e2dd831a8a99c7a0c9801e052836671b83a610585d202d9d2273a887a06ea2b18b7c326745a26211b8c2a74984ca5906263154854e89862db72b81d673c82de74586028ad9d2e2dd831a8a99c7a0c9809604f83660e984161749d2273a8b8606e85a63d68e463c38376154a2d711b8c3674a62d30759cf20b79d161e49cae180a2b674b8b760c6a2a671e832614d868a8b29c5e02583660e984161749d2273a8b8606e83768ace2b216962cb0a8812e12686ea89fc4462bce2aa3e642df8ad9d2e8b29d0674982de732849e3059cae0c6a2a671e9cf21749cea06e85fe1a385a63d78e4e3caa27e11442df8ad9d2e8b28b7672b831a8a99c7a0759cf20c9a2d20d983a610585d27489cea06e85fe0b78126052813e71b9c5e02d806a21e8f0e3918e423d680162bc85ad0b7dc7a73a81ba2e1831a67599da11b84662c58c3e30d86821ad9d2a1698f5a3918f0e0dd887a15580aa71b805207089b60b788ee06c62d37498096029a2cf8a69c5d8b2dd068ad9d2e2dd9cae8a99c7a0759cf20c98cae3269d227469d2a0f28d768b29cca30a846e007814a04f836671b9c5e16682a215596618b2e2b674b9cae0c6a2a671e9cf21749cea06e85fe1a385a619d8f564378f718b1d7fa166976d8addcae07583268ad9d221058b628a083660258cae8a14e738aa8e718addcf235c8b320f28b868ad8bc58b0c7d60298b7a1fe62bf2508946747a2bb1f580a62de87fd8addcf235c8b328a99c7a4208e4642f8cfa25089467478ea71f580a62de8801395ce563a96287717a28674762ab4378f218a9c1d60c9809e8aa9d262db836610585ce1769d2273a9d2e2cca2a58accf0e8abd0e23d662ab02781d673c83268aa9c5e17385da7419cea74b83223358b3e8a983662be8afe2d89d2235c8cee42e8e3e3c28f568a89cae8ab85aa1a0868e732813e11c62af17d83958a8c3220f285fe8a862a733583228a99cf18aac1d673c85ce1769cea74b83223358b3e8a6a2828a9c3a60fe841672b9d2217f8d7233b90ba38f8f0a3d5a2a321ea29f00385ad8a6c8aa74762970e6a28f00b846d8a2c2d60c041d78a29d1e2de84ee7499d0613a9c5e1349cca0d7812e305847a8a39c7a0759cea17499d68a54e834148e818a5c7d61fe880227ca2932a58961075c06a0a887d604b831e1a381ba1148f2238f8e960758942200628f305831e17385da73c9cea74b868e2cf8cd61148f223ca8e3e3938f9a42e8f5e1bb8cee19485a98a2c4ea71784ee8a1c8aa74962830c980a62de836589fc12e71784ea049a27b025817989dc7be722627317f9cf189bd09e89ad0ca3be626730f815611c507339390722bd626371b9d2a897c14a896cc3611b62570c780b614e8379894d0ee3b641af2608ee2434903906ac1aa00b81ad554c666194866a5545d1b74187ae73c5cfb02c8b860de5ccf35d8d6a73e5c733218b2571ac14a30a8475718dc6a7189c721509ccd718c55a1519c6171adcc271a854a746624f2ea8c1e323624b2aa8ac63828a6223b6247120868e5fd4fef42d8fed890dcae737850e732623f2aa8a022b362132aba21188ec13e135817188dc6ae1728b1211d46b32c48469189cce20cc862617286ae1ac815988ccc3a11b4dc71b48dc33718dc22c9421b08682ee0a3805188bc7aa19c487b2e1837d21bc87a263886d30ccc3230b8a6d88aca0e0994bd743990212f4cbd62b58bd1889d0264348ec9888ca7e0aa8abe887cec64399059886c88222c621722288fd884c81223e620f36f8e11882cdb23785ca37289cd60f29ce1881cc3611d46c73b690ee3ab426f3ba906a43d425f09b899609746c31b18a6a1b0428b3058c49086c21a0a282ed880e2025a586da59362031b786e660f4c632a9827687d4c533148c622c961ff0a482e587ec10a21c61f71c4814308182c104ec13a0508a6d87cc31e151868a11261ef0c58341) (ReplayFast.packedGroup 6 0x72b9cca0c78e6200183a62b98aea1138f263ca8e463939cf23c38f5e17fa29e0dc62733ca8f128954dd7001834e04986b2075a242732831e3989cde37586821118f2238f8f9a73c9d061ea86ed891c5ce89c9ce9375c00607586b289084327419cf21ac9cca39880060759cde8919cea1749d2e35b8bfe60246b30759cde73c86b2330c7aa74146b38bb8e620759cde0c98dd674586b272b8cc200b814a71b944e516853274a8c362ea846a1d383a1330c6b272b8006100a2ee075832611b8c2a30d8cc11accdd6745a2ee73c83268be85fe73a86ae1198dd67459cf28be85fe73a86ae17da2ee0c9803e1ac85c98bee2ee39881d6737a2fa0529c6e148944d8becdd6745a2ee39881d67378326119846e30d9d2a14997fa1d397f18b5c0ce11b8b060e84dd78bb8e620759cde375814a71b852a5134dd78b58e3e3c28dd673c80060e981d67378c2a30d9d2a330852e1009cae0c686022e283758b5e2ee39880060e981d673783263cfa2fa15e852e8b562fb39880060e981d6737814a71b852a15d62f314b8579375cdd68bbc34e00162cf0c685fe16a62874378f3e15d4e433908015429d0ca3e84f570b59c89398c47a0759cde0c99d0612c848212d9c5e7329d2604fa2b5375c32611b4cf72e08bc52caccf21614ae327c8961001c1d67378326001847a2b883660259c5e12c9d052b8c00611e81d67378b6e74984ba1229c5e732809616cc13e06045834378f550e7ce623af40070019cf1074cdd62918de5001dd060e79d2e0759cde1ea800671785820748ada2b88b4a747a2821389cca429812e1138f2238f8f9a16c9c7a1738b2916cdc5e74182a21bd41d31608b6e0019c5e0759cde74187aa0e79d2e2caa28616c84e21739cca4299c7a0c7812e0a886f63e68fa238f8e4e3c890c21138aee0748cf58a1c00671781d67379d061ea839e74b80a60279d1e71e82a225186f63e88e4e43099d735b8cf92cac39e73a8b2a16c809e1794b2b0c885820759cde74187aa1389cca4298b29160c0060759cde74187aa0e79d2e0c999d66769d262cfa2860d8a2ce1f580a61608502200a2c225089f28bb85ce73a8cd633d90c23938fa21bb86821a1a2fa7459cae8bc8ade0e6863218ba30303589bd160e2ce02987d60759cde74187aa0e79d2e749a2860d88b3e200a2c225089f28bb85ce73a8cd633d90be3918f4216062ef675a2918b3dd26001a2cd8afcd6e33b4fd33f4a2b342b90c58a1c0068a0a285001c1d67379d061ea809616c84de73290a60c7800671e85ce73a8b2b1a38b2a2bccaf21bb400702585b20e79d2e0d88006074c9422519d1e004c7d620040070759cde74187aa02585b213d839e74b9d262cf84de7328c160c790a68ac8c4a425909e38f8e4e3c88e9e430844e33e8006004866e07462b30e79d2e7498b3e30581d67378f9f312857a8bf909916cc1d60c983662d88b6e333439f741839e8ac84de71785b28af81d673785da1749c7a73c9cea0a8806a1ea832206e86ea3e68f9e3e88e3e3918e4e3d58f423a7a26215e865607362bf1a085b2075839e8ac84de73783268c0814a881847674a8b068c19cae0c68b8a1749cf273a87aa0eea2ee8af630703383998c0dc5e0759cde71b812a1769c7a73c82a201a87aa05b858239dce768bfd0e23d045b30e781d6737832616c86828be9cae8bc839a00b80ce8819c6e14c9d298bec1d6737832614985228bddd2a71b814a88162f30759cde0c98b062ea847674a814a14c9c6d8bbc5f617fa2eb72b8adf0e4839600b8b0611d45b30e7a2b21379c5e0759cde0c985da1749c7a73c9cea0a8806a1ea832206e86ea3e68f9e3e88e3e3918e4e3d590823a7a26216c81ce17d85fe2b78aea195865e72b8bc68b8c3968b6cb9e74862b30e78b760759cde0c9836617685d2007809671e9cf273a9c5e0a887aa0c8a2b21ba8f9a38fa2e63d59cae17fa2618acc3261a084650e7cb760759cde0c99cca0c790a60e7836617685d20259c7a73c9cea7419c5e1ea868e8b2439f4299cca0c781d673783268b69d06140a2b20258b2a3c88f2a17685d238f8e4e71e9cf273a8f3e3d787aa898857a17d85fe0fb9cae7488b9e05d802e0e762b38ac9cc98b6dcca741a2da8acc68e8ac62db13d9c5e74190a6732831e0759cde1769c7a73c87aa8b250a773281d6737a24214590a60339c6d429dcca0759cde0c9a242146839a2ea9d29397ce5e42962bf8af85798b4d0de3c262bf3d183763c4ce4e3c4507b2bd8e5e41e4c233088c2629b4b2b11e81d62ca9cdd8a9dcca737a24214486227454e3b15e8cf33c290de3cf4b2b2ca844a7178c1613d9d252cac12e12184451bccf0e0b7d0e23c941d707583260b783fa8a59cca1bc9d162ca836600683921889cea33c868e7414cf307582de8a59cca0fe86f274583262ca8366006839a2ea9d2a30683921889cea0259c5e04b85f68baa2a671ea2623d79d06393849a3ca84511bcc2de8baa2e21bc4b2b8a99c7a2dd9d2e07582de)) (q (ReplayFast.packedGroup 6 0x2d1806e0d28efa4328fa23bd90e23dd83327468d6e1bb867e19e86820e983ae17da2e92c2c4f273285d68a644f3164847a7419cf20019c9e13c9cae0eb88023bd90e23dd8f5608b8b0a14f9d2a1eb867e35d8ca27484b0b0019c9e73c83ae3309d1a89d978113cdcf20019c9e741847a0cc831613c8b0a0f89d222e7a2da8c59c6e7458132150a27d2c2cf5608b847a2008ef23bd90de4388f223dd99d60cc800672783163d6839600c80ce2c28baa1729c6e74a868204c8c1a152845513cc0067279d0611e83160e988023bc90de3c884f22ea8e6274a9c6e71ecc1a152813211344f33d5822e74183a611e9cf20019c9e2008ef64388f766758ef24378f221029d220cc83160e880320339c6e04c8cd21a084523059d2635d84f1334c0060cc85ca33785f27338cd1675dcf217d862219c87927454f570cc9c8a72b9c7a8b69d22033a28a6759cca11e9cf20019c9e7418e620e885f61889d161e4a321398c0ce3d6a28a2008ef24378f222c2838a2ea9d2a3068e62745a32600f8f558c9c3320019c9e0c585ca1a084520498f553d6e28a2008ef24378f220cc839a0e48baa1888f598b6cb9e102a3058a2dcf20cc800672783a60f8a2da0e65c7b7229cae6759cca71ba28a150854a7459d2a2ea85928c544f311e9cf22008efa4328fa21eb84f271786f61bb82a21a08cd271e628b6759cca04c847a0019c9e0c5a28a2008ef24378f221138c163069d263269d29200c0067278316200628b73c80067279d067229cae6759cca11e83160e983e27488b9e8c59d1689fc7921a2a27d722d9d6732847a73c800672783ae3309c8a71ba24b02d853a0c5a24a0de8ad62b9833e8bba31d892c3163c28f0e43790e23bc8f260cf8ada8c74cc30019c9e0eb847a0c59d161809d060e090de3bc88030cf8cc20ce8b4674b88027495c8b89da28a72261f326389928924fa742b8fa5334c1be0cc800672785ca3348cde74b8b4e87c8cc18c8c3162ce8d760cf86763bd90e23dd631f04c853a113629f14f8b8a8a7631b74686ed8c5c33218883958c4ca8e25859d7675a29b1359c5e7419c7a0a8847a1369d260019c9e0c58b4601b9d060d28efa4328fa274686f5675c47a1369d261359c5e1759d2e8a699d588dc33218885ca88d8b0a00b83a1675c1be0019c9e0c58b4601b9cf20d28efe42b90c607b8942675629b028a2998c3e2be74b630b052846d8beca9637643833c28f220e04f573d581a18bbe2aa3bc62df00681a13f5d0523f562cf0019c9e12f9d058a9e2d23bc628712f848e1309c5e7329d2604f8c2a8a1438314d868a11284462b9800a0e062871358471206c81a01461f33bf90ae4318ced421c7ce25187ed3e6cdea1de4f5f0cc8b062c483a200c85c93d6dd2a7458e63306a1f1393cef6391e2fe15e4e3f0a886b1075c3320758d9b00b803e0e88b0a17241d70cc8d9a0e8803203385ca71b8b1214581d5366cb062ea847674a851a73248032d98006727805601f80767479c7a1f589562004cc30c58b4e0cf4af33048c491acc12a05b44433be90ca3e886ed075c4767324007001834e2bc9cf21ac9cca0759cde33084421448e3e745a2a674187aa3914cc374181d67379cf21ea8cc22bc8ae62b680061009d2273c8e620e981d6737857a3d18e4e35d90862f14af30018cc21009d228a18b8274a9d063d68f5e1749d163e686221a08e3e2bc4d8b36289923666287741800633084027489cf239883a60759cde1ea8f5a1749d2e2cc8d723d79d161888e3e15e8bc63d1a24743290853e6ccc21888e3e0019cf21009d2274b8d7239883262ea980a0e880321728ce23624e3f33086b273281d6737832638f4f5f1ac9cca0759cde144a2de2bc4f5b0759cde73c87aa1ac9cca73a868e2bc85123919d152bcc1d67378af273c4e47001835a0d58cc210086b27328e620759cde0c9851a1459d2a71b8baa03383a218c8e463338e624a68cc22ea80060d684027489cf20c98c1e2c98d766108d023624e471d392a237182970a682960144e3f146851674a9c6e2ea8dd703383a11e5c31e1a287968b24cc31ac81d68909cae732831e39880060e99cf23d78cc273a85fe0dd8f0e3918f263d69d061a3a2ce2bb8449330c1d673c9cde330a2ee3d78dd61ac81d68909cae7328e6200183a674183561739c7a8919d26305a29e38f8f9a8c286f5891c00607584323249d2a0759cde1aca24273c80068918e620e99cca72b8f5e306a2868a7c31e3c28f220de800a113624707587b67374f5f001834e0018356741a24600181d672b8ae673c86b28909cca0c78e620e99cde1ea8f5e113800a38e83713d7c1d67379cf21eaa2460019cae1aca242732831e0e98f223c98e3e3918f723c386760dc800a3d79cea1748d6e74b62471ac81d68908ae63759cca0c78e628918e3e3c8844e04ba2f9891dcf272b9d068919c7a3758f9a8a7a30b0a8a2fb05c9c5d2bcc7aa1ac9cca0c78e622bc84498a7c1d673787aa39886f53d7c6b2075a242) (ReplayFast.packedGroup 6 0x7d87328a2628f8a38ed98cfcdba36d8b258cec93a36d8ce58cdc54a85c4e1b2ac8dbe1db8e198ccc932258632f0819d193f0cfc25db82c5256c932256506741a90658cac2821b782ad8c9c2ae8c6d0c63ac4f0b09d81f63c282c18c5c6c6090412307d9d19047c11e00681218c3cda68bfca9237659d72fa99d58a7cd422ac8cfe3438da68a75c5f072892a71762f716d86c18bacd428b8cab23698e0d8b3c5b61b2629f382a29b31e8c822c9628f43b90558a2ceda0b062872ad875a89fc2260b95ccf274892a7336277419a25b41a8fc1892cd4a890ca0a2fe8d95226c89a28d50eb43b90e988dcd4a0899d2f16d863d74ac766089a1fd749c76a1e75c6f2aa9c6d748c81221d5d1b2a987060a182c1745d02273cd0e63f95cdf4349025733c9520909ccb40890e63ac5caf36f8d42727cab21d58e0d722d0224398edd71bca024295c5f25499db40990d23b282ad675cd422ac8bda2c98dba31e8e0960bcab23698d425ddce0a3208c7a363977333f8d0e2c9576f41a8ee9431d0e63b150a72a48acd3e6ceda43b8fb53c9c216356863d3c8c2763188f0b0ab8efb3b690ee3b04e632a589f62584e4f3508d1e391c9f63634dd72778abd0d0c07e0d04d9b04fa2592c6cbb22eb89bd1e7cdbe1afcd5a383452b2cc8d6a2f144f32c68b060318399086cefa432909e31241d737e8c71061c1d636684f273c8006727818673783d2086a2423bd90e23d087b615e421b1af9c6e0759cae0868d9a13c8ef243790aa3c29cf20019c9e0619cde0f483320c5852a0529d1611da2063039d2a1498b8a375837631c878e17d8f991afc1d672b821a36684f23bc90de3c29cf20019c9e0619cde0f483320c5852289280b6732837a2e29d2a881813e71787b61af41d70868d9a13c8efe42b90c63bc90de3c881867379cf20cc800672783161e79d1618881d63d78cd2391847671b9cca04c9c7a1139d2a2b68aee2ea83a200c85ca337a30d391c0ce2c284360e44d9b0619cde0019c9e1299d051afdcf20019c9e0619cde0f486bd200cc2a04f84e611c479f73c8186737879e0019c9e0f4852a2009cc914adcf20619cde1e7800672783d214a8d9a04f9c5e1afc4aa1af4d9b0869cf20019c9e0619cde0f483323664dd70869cf20019c9e0619cde0f483320528d9b119847a1af4cc38bf8ef514ac21a0619cde0cc852e14aa2f5086dcf20019c9e0619cde1a0821a745879e74184a611084f12c2cb9e375480311f85121afce4e13c462b3918f2513cdcf20019c9e0619cde0f48801086c6821ab9cf20019c9e74181867379cca11f87aa0f486bd061c0067278186717806e18a831608686828b3833a3be90ca3e8a31a741421b0cc9d06398862a2008ef24378ef643890823c28d9a73290a674a8ca22c283327418e6218a9d1a08684f2001842e89d97752c2c3327418e6218a88023bc90de3bd90e24208f0a3669cca4299d2a08686222c28cc1429c21a3c8862a73c83320019c9e0c58c1a8a79c7a72b9c6e1888b0a03383a27488b7e2ce8f5735d8bc5366c62a08684f20cc80067278316119846a00f814a2c48c36172a23671b9d2a17d9cae15580b60dc4cd30cc8d99330dd222ea83a200c8cd118ac21a73c800672783ae0f89cae2c29d21086c21a8b39c5e061c4f205fc17e0078185086c21a16d86291e4d0a63be462b18a87920e9821a0019c9e3d59c5e01b8cc13d5cf561e483a6086868274584f273c8006727831688e8172732812604d9c6e15097f211186023ca9cae432840a3be9d222ce833d3d5c62a1e483a60868056330c78e1a0800672783160ce8442741479318a878e08686823d59d061afc442200462b74584f273c83320019c9e18a86be741879260597761808cc13d6ca120994f5773c83320019c9e0eb8cc30f8a2e272b46bf16d821918ac21a74584f273c862a72b860216d9cf21e8981518ac3a610280067279d222ce862a732821a13c85b61a09d160cc800672783161af83a22ea9d2a30685461128f2a4328efa0cf46bf7459cf20339c6e15097fa1e49d0518ac21a74584f273c833267686be741879216d98161809cae5fe8742617838274a8e1a1568bae3d543832ea8c368a383a1086dd1613c9cf20cc80066768cc20e0842e7418792398859a60b92a21a29cca11a84665fe8f5e00b801e052873218a821a5bd487b30a84690e0c3a61029cae741833213c887a73c86020019c9e0c58e622008ef24378f0a0e083767328b8a74a8c3611a4cc374584f273c83320019c9e3d683ae0f88cc272b9d22732a2da71b85427418e621a297f53d6dd1613c83323d69cca7418e621a297713d6dd1613c83320019c9e3d6846611a813e30a9c5e1319d253d6c4f20cc976e119846a21e802e2c1839a72b4cc313c9cf20cc80063309c9d3d5cdd671b4cc30eb846a72b8b063304e63001a2867274cc3119802e0e64b0b0cc86222e7840a0e544f313c9cca11e84da74984d67178f5608b8cc22c29d2d330c006727831673c9d06))) (q (q (ReplayFast.packedGroup 6 0x625d58e8f39889607ca86606c1ca73350231b18a923099021605d0c63ee5803307a3a9408d46e1b18a928e99022278945d408c6c62818a922aa8aca40886c6247946e1b18a928e9824a5168aaa09d8aa60af942251c94625179d262029452167a41251381aa87d8d36081819269681ad408d45a388946d3f0cfc21ee49732aa83022b346c70928db2508897240898161b1958a19881f6600a3f63b6580309d8aa631882c2608872261698951b1d81625c86c627189de7d795851b1c97240886c66168e264b28d1616d85e2179809e0d98b6e07446c7508824a25c902260582be0c28db23458e261b1a4022ac8d42382957a27d980260792b64ac9819900d88e7d7ca9630946c709290226058e2609d89725088d160af830a2a98db29088ab2350a40238286fa55e8a0a1b1864a87d82063b690ee3aba3a246f91c255b981b15b836e7d746c72a9981a55c80de19881f61b18245908c2762a9959260a866207d81ca8c5a1f5605c97228498164ae92be901cd168f863ff2848d8d605c97260590218f9cd4a615cd1636358530c985e1605ca123458e263638d424b392ca8f8557b3508d8d4a7d2b64aca29d408d29e615897209294223458c260748a9661489c68f9957a408865636298162d585b65fec5e25fe85e525cd4220928276516897262486662a98e226258ab27499806608871a0dba1f634d82063c9cee28d88619394c0164148e511dac76a3c949738ff8a7e092945a09d8aa636c9422901989a2ac9d26609864a87d87120818eda3b890ee43490563da980a0db861a34b89723828abe322890a61f64073899459258cd2a25863ff38a94598facb562c9634707d82418adc71a5fc585f32481d1050caa61d18141616cab2749584f36c92a1612c92a07189515fec09e0d952332a9873e050505f204a345408ca96614892a29f82762a981f6072a3fe3ac8eb643990d23b1902241782aa25388a2375424b48c824a4fe52a333a8dd9092ca923098249402d0ee4024ebb1678eba8534c2736c8d16376424b09282925088c26199864a6098766406cdb28b34f6338894713aee4061c7870e60a4c27508824a907a4121678c2504ec13a8ee4c272a494228e9811e21fdcd651780de4e5479f0cba2b5092caaa1e7985a2a48a024a792a20a48db2345887e374423b092897608e487f3638d8a2678d4634f8b5629b8c262c9479f0a48a922aa8db2508a41e55e89ea19b8f623ae985e3838e121e7899226e899e31998162b282ee29b81fa24088e6062887e8ff984e3af8a9e2348fca40650d71d0a3dd3aecf62907957a19b89ea0a48db21b297fa435906a3aea3fe07ea3e95fecd322a48dda33aa3a635f8bbe6124f63907957a19b89ea1be876e1d9985e60597fa34c81fa0db861a3d890ee3aba3fd907ca928eccaaa0bda3b1906c1fa0dba40a186a3b63ed641728c8a1e0ab641315b944d8a4c9328a4640f25d8972186640b15b870e1ee64075fc871660363fb3889895897ce2a820ce266265ea726589ba36357773518bda36156f78199ea6152a08148ce3fa2aca25e5bd96fe5dd830a74996ee5bd942248d92322ac8db25ba856e0db8e2a5c08d423829f5f8a78c8207483963269f5d3c9c5b63c9577748d92322ac8db238a97023508a125dd625f36c876e0a486ca1b38332897945a9029422608864a2aca406601640b5168db21db82921b2833289786ce38a942236ca402609864a2ac980a901c70e0dba0960e0a20d900cab23508e0d8ffc24209181c607280de614984a2b8c9322a58d2a2b8625f356a25e38663fb51ca3fa5166293344a2918fece2651a63f743b8eae3458dda2a598868fcc9d28e863ef82c88a6777496324c8a9625863eb16d98158f9ca12345a3e5728e07a0fd9ca18f9d29e4a8a3e30748d8e3158c4e8d54e633458e618f7c36e18663db246a2113ced0b63ce46c71b182c1897cdbe1da82928f5a25e1b363d72ad82260a482ed8f4ca96378463b078805118dc63626e86398f3ca86072a3cb07d9ccd8f1cd5a8b863932918a4a1b25d2b2ad9d29409c92a2a181ca8ca8eca43490268e463c32aaa3b189fca4a28ea27d3e3c76a74b4f672ac8da6356875e38346a718486a63d990e63e363bf24a87e625263bb02081798edd0ee3d863b32818acd8ebc80a40cd0ee40c89818eacd4e3558b258e9caaa24889fe2b24fc73f28fc543cd0f2405d0b640562fb34aa2f98e8c1ca090639f2aa90a58e6c1fa197a39724a8a8607282423ac90e6408a3931f9894d8e3cc568e2cd2637461ff2ad876e87f496307989618e1c5b6179638324e8a6d8dfcd4a363637b2faa3722c963778dc8b2636a8dd9226ceda3b790ee4398ec240790460aa889a25363733138dae374636f2ad875287f4e6324c8e618c4c9328c44eef3f28eed8daca6a37663673b886128d8d0d23da635f417a35b4348eb58d5cd468d4cd3e2c9634f2a4a34b36c8dd9430d0ca430634732288ed8d0cab21d882e629a8e0d8a2ca9a0a18abe41590ee) (ReplayFast.packedGroup 6 0x43890bd3f3d0e23f34e9b4388e993bdd0e23bd503b4389099400d0b64004fdf4348fdd40dd0e640d4ffb4398ff93ecd0ee40e4f8b43b8f89203cfb220350533ec910d413cfb242c504b3ec90913f6cfb23f64e8f4148e8d39bd05239b504742b91093dfd0ae3df4ea342b8ea1410d0de42a4e8b4378e892bdd0762bd4a374138a3540fd04a28d503b4108a3540dd04628d498340f89813f7d03a2604e5b40d8981203cfde20340173968015392ce4a00562172e1837f0c6837d883c2060b0caa60b062072778abf2a68abd87dcaa687d5a5b2849a59429cab24294b0b0ca8b0971ec31e71e617b0cba309820c32a8c14d9b0cb8d9971ac32e71a5f5f0cba231749cab28835cf32aba21573ac32e88147f31f587f11ffc7d61ff4ce724e8ce5070c93e07043670c983650e8c32a0e844670cb84652b4caaa2b44acf2aa8acd2b2caaa2b2439b0ca83990e5c32a0e543930ca839125ac93225a495f24c895d259c932259488f1f7888d1fdc7d61fd47fb1f587f923ccaae23c48271f6882511dc32e11d58930cb846911cc32e11c446f0cb846d23dcaae23d48ef2ab88ed23ecaae23e48ff2ab88fd382cab23824e132ac8e11621c18673a45cb0cc85c90b8cab60b842e72ad82e50bacab60ba4e0f2ac8e0d385cab2385587b1d9a3d561bcd4e8ce48030cb8801617c32a8b6583f0cba26560ec4d28a558373638d8a5dd8d3e8de4db736e8db632099d660cd77236242ef2ad82ed601c6fa243481720589bd375c1fa2778a9a091a35e375557f28295772fe8d854adc08204352b31dca27d4aacd22341a2994a9cda61af528b313a3a9470cb963024de73158d2637951bf1d9822618f4fc3202a21a2109cf23fe4eeb08582653afdd1620f4eb70bd9d29243caa607d82c121fca86072a329211cdae36a8b25092d45a09294222118eb6262899228489f62808a0a3f0887e3698e0a3228ebe19891c255f958655b9582345856e2438d8a2fa8ca232787e61fca1793afc8463ad89c228489f65168a02508824a2828fc221f8da6264898a3828ebe50889c227d8a0a2848da6264898a3828a7e1b78c7a32082823ba91be4084feb4348fe9253c92a072a32a889894d46fccea5dc92b271791bd408d85e3624fc361a983e621958a3b1c0de1988fc121fc87e1988e26564487f21f8e264a94eb72118ec63ad4eeb47092b64a292a93b1cd426154ebb315a32d3adceb67d788453adceb63ba945a50888463aea3e64e5945e51489e60378a8a07e8fc209194663aca29243981c63b1a3293bac24a5154ebb19286628f995713adc84651694223ad864a8f994513adc24a51688463ad8eb93b6ceea89687b93aed4221e0a3e69048eb93add45a09288463ada41e8f99422601856e1de8eb93adce2651c487f3899845211d45a0929422211898a2648eb63698e0e1be887e27f8a0e27c9d263b69d2629f8e2a5639842622980a1b781ca15ba32a3fcd8161ee487f508824a51688463ada426408887e5084ebf322957660c983a60d80de072880a08e89061f98ebe2108fca3fc502336989922628e0a3228c662708a0627e986a624988661e8bbe2a7880a24188821f988ca408883d3adceb627f8f693b5cfca3b54eb73ada25e90ba42a27b9d264a98e22563986e4a298894a9d59261c988e4a2c0de3f0ca86072823a8c6a3293adca063da4847516824a5088846749a3fa3f8a0823698eb63b6d83e88098920a08fc21af92893ade0823699d262a68e2a563984227782821b78eb64a997021c18ed93adc6de36986be609a40a07e8fbe4348eb68e8a2fa62249732a489718fed422516884621fdd26508811e904859e21f62b7037945d4a2d58a60198221c08d369064847516824a5088846820a2b69098fe260fa2020a08fc219998913f0cfe260f96fe1c18da62ac8fc24a2632f3138b253b6e4226028eda15b90ee3ed87b98ade41e90d60833da8fe32a4a3a53dacf6a82098913dace2a8fe4847517a4322ac945a092942290d8a922b2a41e24793fa51b82762a989021998bbe278a43a34b8d5a8ad8846514a1f63b690ee3ed87ba1b79455211d4565189452202a32e0818eda3b890ee4348fe23da88460ef86198adc7128ad643b3698ab23828c9e329a4128546437516a42651a4fc32a98c8a601987a15b81923f064335168f6251b642f6108e22611642b8fe9891909ce2a51b64235c0980a61f81920b1640b6029826900c64a90263f7350a3cf28498557d7cbfa6255a5b3528d95625cd1636252a72ac8c8a4a2ce0a3848d5a1dd52873118ddd258c9fa25846bf2ad87721af50234028fe11b1c92a253424b1b18a9230994225169022749824a1b18a922aa82be36ca3a625c899227b9a5a4a18dda3778cea3428d266259f5e3828c92326a1522ef92aa4a9a2994a1dd2636c856e3768cea3428d267d78e0a4a1928a8a65f5f564a3ce6235a5b1b1824a0af8a924088972508945a6969d2719986625635a5b1b189ee2a49022092945a36c8dda33a8e22)) (q (ReplayFast.packedGroup 6 0x90656b34c8d366466563007846d931c1f65ca639b2478ad1139c4e61e7635316385098b2c45e2c958070b78f415bec8122468875226c89a51955833458a0260d47972428795226c89a4e552a32479581226d45a93182fa4f2889a4fe8fe22a489d2961a56a4a8a2ca60152a333aa34a51581f69168ee235ba35a8fc489b3f889d20be92a28d496fa2a481f69658cea8d2889a35ba3f23aba2529168142604489b27488998d4c2fa4fe8a9290492a29658cea3628caa07452a33f88a9227482fa8d492a25bed6ee5c0a39a5be52a307d92a18d4cd6695858078d498058b2c9d20728a8607da2b68b265970728a862748952407a2520509451964c7461d297f1931e4c64e5658f292901b1d39019962cbda362635316694215ddca0a55f97768d465538a3a4f5931d3ca516a552931946a962a55d226caa20728a8624a97026108276368889a916658b94e8305931d46a931a55f387946d931e4c634594523628bfe50886568fc8eae8ed945242c944d954d3ca516a552957a5873d99471957c1ca2a1a55e0c165831d887c1957d13e450a4c651ca55e73387628b88cea92b81d1954d45a0c1a55251c657f0aa86c62288abd95eca0a2fe886536dcd423838db638565772e783a1601c2760728a86254901e89498061f06573007811195bca028f9656b09d89d20728a8651ba56633a8952407a252243874a5136567280a37d902c9ca90252a30728a8695794727338da64a864ef2a4a4ed958ca9244f914251b947293bca0293b50af05290ad957d452197946d956c74e1f065572d581d1954c7628ba654f1d6829261e85b61b086ca0529f5d952cc3611b65472a09035950ca9236c874e9388dde1f0a53f32c8ac994ec75a94dcd161f0a50f94381d194ce4ae331652f8b88e12353a4ae8a6a52b34981d1949d592387958d948ce1e611651f6028e1e603651b04f846d945d6523879655944e3b63ab52b703192b5943ccae362650b92ba5078a68e09940cc9a1f064ff1f78a6d93ec59a1f05863322986193dca762af64f332288ed93bcda63508e0a55e8d963778d0e33f8b9293564eb1f9a1c5939cb922d68b25938c996264874e74b64df0a49019936cb66935cc1e2c964d360e86c1933cdbe1b24c073018d95932c75e8cf8e0d916c28691664c707e9451050c27605064c309d82c192fc82626f63fb252a3fa22f64bb2a0a21a8fe894992dcc561fe64b320488ed28aca2a22e647b29d89c624487e691e64af315928992ac8823ec64a734f8ce5928c09a1fd649f26e8261926cbfe62564972dc87fd924ca122ff8d95923c0ce0e8400720b8bba20d8005922e28e2af6487369a4833508e0991fc98e26d8265418d016418647791d895191ec6c691dcbd64168abd91cc72a0a1a20d91bca92913646b43182a9919cdb2377635f8d7a25d918c1fa197a3f1917c7720b9645b1ce890d915c9ba0b964532ff8d898b2e2ca254644f27f8acd8b1c38a3578bb5442e2c6442644b22ea4474008ecd2fdcd8a3018bf61fe64431dba43f36f8e0d90ed0163b9584b33a984990ddcca08e643335485be339642f2218c7e23b642b40e9081745c2920bb45bb7458949087c21e16e64278ea8e0930cc08205e802e04448eb30c88ea22363775dda375908c80a23340070018435906c13606050e308a90e1904ca022b248cb43c88c9902c7e61b188ae8fed00240a4ebf2a087e63af86c588cc9ee8e75cfb73e8d122a5a23173ecd1273e477b0b882921de45bb16e81c18f5ca922b463a387ba37b33085898cec882233632f74588418c8cbaa0e8631f25aa2c217c46971a58fb18c2cda638463071f986c5428d0a22bc4af73948af5061c18600185e18b9cd5a38362db202a2658b5cb5e1fe62cb732823d8a5ca8e27b8ac98a4cc8a8a2cda6382627f4aa8e09899c88223262631738402190625f29fa205896c5b618d623327d8d8a256a3322fd9c5d888c95a8cc81ea1fe5cfb3018d8971cc9b23655c5f02887f9443c846382510b3118cbd0d5c35a0d58011392ce4a39e50ef2048865375c65637550e703289bd438c21e01450df22b88ca4028ff5435cc1e71c4f0b2a98f09434ca8671750cb0f8a32142fc31e8b250b72a6a22142ccd3a4354797277a289075cb8207545131448795189c03e189505f246905d0d0cb520d0487b0ca88792b7c32e2b750af0cba2d52bccb2e2bc50ab0cb8879426c31a8c743830cb8381424c322898506b0f39cf93f2c32e8b9446b0ca84690b1caa60b143730c6837116bc32216b45ab0c885a9169c322169437b0c683790ddc31a0dd444f0c7844d111c31e11144530c78451112c31e11244570c784551fbc7ce1fb433f0c5833d0d2c3160d248cf2a788cd254c92a254494b24a89490b3caa60b342cb2a982c937fcaa237f48db2a788d9235ca9e23548cb2a788c9234ca9e23443470c583450cec3160ce4f373f28f353e5cfca3e54ed341a8ed1392d0ca3924e9f4328e9d39ad0ca39a4f7b4328f79390d0e23905077) (ReplayFast.packedGroup 6 0x93dc9c693d66db16d86d19b5ca4e28e8ddd9b4d04a3c766cf24294399b2c516601d80615d66c72eaa0819b0c06e0ce56f32848d95183c7361d296f1182c60e25f86099afc5e225585dd9aec06287b66b703580ce23c66b330a84da85e667704ba6759abc06e87b66ab8b087fa02384359a9c8568b06677306851a15f9807601844d33cc0b62e1852215f8cf20de63fb04b850e113619726e8e0a3838baa18b83a1861c08298c60f327d8a963448959823cc8620788ed80ac85a2d7808e1ff5ff7272a3f97f8c96e25e8abe8a382c1790cd362ef8d7d779de2280684c685b5db3624847604f85094bcc08e2d7885a1fe5297137a279498c36e1d0a095060cf66369a2e23539296498a0062c080460138b1600aa676377a4fa1f08596060836611ba61a1729e4245052d74c291e2488981a4db528327a8a86072895240b839e918915949bca9600452633698e124988ca21f05263498926e0cb83260098042163817613e526f0cb832600980420cc929605e9db244f5267009804205c52634a5a08e0cb83321b083260ca92627799ff6809a02a7f885364bc92d5498c32e0cc86c23d9926649b92628ba92820cc929635da185498c7264985de7823832a0cc83b6779608f0cb83321b0832a823a18a865a0f21a285364b566a32da8b7207462df8b781759a7e69e847a04e11fa1699a7e69e12084a6802669f807848e836669b9a6a04e79984aa85a669b9a69e2e1299dc59a6c4be12ca01d9a5cc8a2498ccd9a4c65a0db9dd983ac59605f6007998a2e292ba52976cddb2801a0ea12f9df1801c48e1249e3d76cdff6809849a76c5dc3770a04a1249e61770c49a1239dc1781e11a78184be801668f17ca66b06f85c9998e2e2991cd4e369a29a3846503940a64677e849676e6647128a645940de6a81484928486087821849a12fa00d821de0e1239dc981bc1761415de70f8a0854bce02a1a29ff54a6c01e00f81ed00cc01a00c81ed4a5cda6384a502369a666168a2e23538e1237781d28e48d264bc92969998da63778f668b88e124a681d2168a392349a66299aa06d4bce6663698dde3d9a2e2384929a07485a28e48d2605fa6629a09de6993a06e1a686864bca12213187c20fe9ffd779e6663698dde3d9a2e2384929a07485a28e48d2605fa662779a66b93e92f1779dde6774849e777606f99aa06e1a1a0694bccd560e5529b369a666168a2e23538e123d9929a181a67637781d28e48d269988c7a4bc86861a6817e9a39dfa0c9945205a91fe8ea668f05f869a1a19dfa8489ffe13194519a2c3b60f0a0190b4c2d205181a19a1c04600a8181998c32e30da66211c529b99985a23698e123d9a676377a39280b817e9a0a68651485fe86752974a5929a8a6668751485fe515868e83f66839a0a68684d849a79f668712784ca77f668386fa1121289e5999fc252043667b00d803a8ea6677369a5023846673022a66f2db836599ac68e1a6a0a1999c5961f06663011a3a991dc9c691d665f35d9e45996cd7683e613384c869a1a1a11d84ce1ba1a3a131995c2f20b96553271a551994c2fe8e7664f05a93d5992dd821239d79991c4c67ff5f2b0729f29990d0c60a9663f88782b14bcd2f24bda29903dc0f6014602f30d9891790e63e80b84961249e4180be02e1289db198fe0f67fd84c677c648f009802a8ea42b72a2816a0ad42bb2eaa48d0a9c2a628882b9348ca963158d22374663b2348a1a2af66373848e16355a33d5becc025be663304d817598bc13e05d662b33388e632f627f377a27e37646170c6832218548bb22e9059989c6c21b2829a11b646b91a8edd988cc52377661f0a48305986ca4629286cd985c88a01466131d088cb31b880a22088ca37f660f2118ddd89fcda692ba27d982c136069635f8d7a3f1981c91a3228cc9727cdbe72766032f2a5ff4128f0597ecc0233242eb0a482e926dc99626d887197dce1e55065f31d482e995fc9c629f8ede89490c62f5905695f65ef2f280e697ace6e42365e70208175978cc5e37765df36c86c9931c1fa931631707289d209da315575c9ce27895d5915c1fa07d96098d0e4562b38992265a341915ca4a2918762915876238365db2a88a9e54263af2a7a3ad3facfea35a883d606ca8607e9819975c27624365d331781d1973c1927b063fb2a087e68fe6317081a31688365cb3178509971d8b638798bd96ee5ba972a5c683384be77b65cb11f84aa1299df9971c48e1249e2196ee5ba8069dae1269ff196ee5ba76a84b27ff65c311f84ae129a12196fc48e125a16d96ec4861209db9839e17678e849a83965b796da5ba1d287365c765bb5c2873a62765b796c872e1d1970d96cc73e1c987425d063cb29da3c9955c9da95565af31784fd96ac1f68c5890d969c0a200465a308181fa553655727389ea57b59872a089512e5cb9a2e589bd57cd5f227799852d6c79221148bb3fe88b91e4cb5a95546f70cf87921bd659f3178179966cab62ac8789965cd3234d94b5961c1fa)))) (q (q (q (ReplayFast.packedGroup 6 0x294ca525b69b6e1299ae15b6c4826f64a536e99ae61239b5905ec01a00b817926bdb4226b84a61309ba926bdae612d9b0d183c09a16fcb6a004444364d992e387993109aca52293826a11086fa1b3971a16684422948a4e09a86fa1b396ee9cca7220ca89aa26b863e16f860e5b6970266597066d99ae20f79b8e0f899b26e184f22d5a76d5c1ca5229386fa1b396da1509706031839a2e797f61a294795fddbca70083e26bd5707669970612399ca0f79bc95c1daf61278cae6c357031108a52293826a1be86ce5b6a75a5bba73226a89ae18f860e28e96ea17497026ca83655c0c09602297025c197f60fd9bca1269a155fdd99212699c95c1da321269c015c0d9b26e183f66d956ef2ac8ab696da2ce659a5b21cc98ed1a5caae2ad801a00781b1110c44209a86969b687be2ab8ab606a9a3d1a5caae2ad81aa69d44431a5826a9d696ee11097021529b76695a6d95c0db96704853a126848e1279b4e68d9b1670c83fa9e956ef26a898a6158aaa9bd9492387948d1a5c26a9d6944e0628aae26a8ab226284421a5854a6939b665bb8d966e18d7661f8c6e62656ef2e7840a5ba839a5089ae203183de66c46976e5853a6d386965ba840a6c599ee50856eb2e783fa2d8836600683991a5dbe62ab89aa2ad898a70a8d9635d987e0649701110cc9a9b5426b6afa75a293826a9b5a6b230a8c9a624a62611b868267885c200b801e011813e1a596ea6bf9bf269d9c2268a84be5bb85566cd83920e984415bbcc9a7088aae5ff88c632c9c195bae75a9b58c9a30a989209a8a4e98985c211b801e011869604fa6b218396ea5bb9a4612f99f15bbe6d6326a75a30a846e04f989209a8a4e98985c200780461a5860e5ba970615696ed5c1da3612f9b151a5cb6e1a584160d956eb326a6b269b9c125ba96ef37ea6f55bac55a1539c129ba9b31183e75a2ac8ab618396ea603a5921ce99e25fd460f9d68ab22ad99fa5c196ee678860d67ee75a2ac874a1cc873e61199e260a59672ac8ab68b3a5b296d972d5bbcab22ad97065ba87425bb49a731b99651a5cc2a0cb89a626a983a2db8bb62c944e71199892007a7a109ac26a1efa73d09ae6d6139983a9d6826a6af90aa30a846e00b813e0e4874e6b244e72938a3a377a75a09a84e630a846e0079ada99ba75a67e9421139ca3a04f84e69f0426b09a859a6b4426b2ac8ab609a859a1a5426b101826a18886ae966426b26b898a09aa75a29385de9b58c2a11b801e00fa2fa07b67c32938ddd6b2d9fa5165abf6af9ac99efc13e13967bb0cc832e1b45b8f6e39b6e1259c096e3c48e1309b8d9edcc422c9506b0c690699ecc0c604367af2c1846d97fe5fe2f167ab0cb84722c580516f6c47e6bd5b437029ba612b9af56cacb6e3785adb32ba66e6ca9ada6c183ae6d05adb0f283e26b65b2b6ca9bda0ed9aed9e9c09699b67a32bf83659e7c09a004679b04f84659e5cb629e4c0960d95ad32ac8ab660e86971a587856afc78e9cf59fb67e9abe12f9ad1683cb9e0e55a039e39a0e68884a6680678f9e39ae612c9af59e3c4aa12f9ba59e2ce265f9490f0a1890d9e1cb6210699c30228365669d9a66709aed9e0cf0239b80e1670d9c20f99bd99dfc0e69dece6e3c06677121a67538fc06a38f677721881159dccd0a2c967034fb93f26c7ce1e4fa5ac75a996aa38796ad633cc1611358bf1588cbd1a5c9aa26b864619086969b6574b63198ce38798c95c6cab22ad971a9c0974a62f5a7f2ea8395699ce823ea421f077821d695c7be6b159ef0e99be60f883de70aa76267b59970e99a6669183e20f79a7e9d89995693da4e155853e6955a4f693854a6c7673326a89ae191671703383919c0e7025c6e7165c667032ac8ab662f97321d2993562fcab22ad98ce9cc99e262f97121c5970962fc7221d198a15c6cab22ad971a62f87225c3571b2ac8ab61c1870a5c662cf2ac8ab696d971a9c098ad678ca52293a2cd669d9a60fd83de6c159a767883e2669676f2e7a7399dac0c60e6676703183919d8c0c69d7cb9e0e6675b2938a3a9784443110a6c19d5ce1e58d66ff02b80e15b5d6d65b9873e5e856d71d287425b556db2aca6fe5b6874a1cc97b15b6cab22ad96e61cd96d99d4c5d2376674f17f961d1e0e2a69c246972ac8ab61ab87811a4c6921a5674b27599599d1cb4e3358ced9d0c7221c5870a5c7673f2aa8ab60c35acb6b487ae6b2673b0e6803a2c9673758d8e2658f67332ac8ab662c97121ce98cd9cbd4325108e26512672b02ca6f95d2c7321cd97499c9cbaa0e667232ab8ab606a671f18083759c6cef63d0857d9c5cab22ad871e1c687025d0671302c837d9c3cc1a11366032ce8b82980833d9c2c0b6155a6f99b6cab22ada6da1e1670703180519c0c72a62f66ff2ac8ab65df978e1ce96d19becb8a0de66db9b687819bdcab252566f3306980596dcab22ada5b53e7cad62b98f9d9bbce1e52466eb2ab8ab29b9cc362ea8c8d9b8c14a73a66db2948a4e9b666df2f69771) (ReplayFast.packedGroup 6 0x10c686712e9db9233d06223350b319590b1375c0de37567f300e80461f681a223c64df2fa8d89638e7f293788ad26dc10a30089b52f7cbee2f749b728389b60994f533d4857d1ccc7326384bdf2f78b2593fc93693f68630948431951c332951685f25894dda16c0fa88a65fb29d89493f3cc022194f3b3f39081288c59a97e455f0b1855e3ce8ee5234ce0a3838c661bea63a0b18a2228b8abe41888d18e0cb26370a381a15ca222af4e17356875e38562074029056881663b3b9a252405905698e586f61ba299a14c6e2516684f0728951991cda6348a645a12c6e2a0168478cc896a27ca2c1991e64638359870cc832617785e207199855f2d7c238797c9a10c4967df683f194866a56946a302886a1a00c712a004f1f4138f1da0ec90220f57431c89741a0dc4a6790683334a8915a0bd0a6264a2e1a0ac3be9ca68270cc832e1b063d334aa3d18c7ca968c768231b9a805210c80a2418841a07ce0a6dda2998f7c2061cfa3dda06cb6a2d989593c9c2061cf92320db8f25a05c09207b681302f8051a03d8160ac680b0188345a01ca8a05a82b17eec6ae7ee68031c6989d0d2cb3a0d266bf0cca6bd9ffc45a1b4552b54a834e54967fb03381a19f1c7e69f1a2d926ce1f2322891e2908a4623b89b238262db241a2d9911c88291188b18cec90a8ce67c79f1a7f19fdc7e69fcc9ce2a089495bec10a5be48173578815199c66619497999fbc4de16c67eb2da87f19dccda61dd8e0d349cd269dc67e7247a2959f8cc3e22361c787188aa798631385284d683e491727ba311204c9fe204891621a481b1f688199f7c91e6206267319a26587ccc8a247a39a87c8ac99f6cd5a38267d722091fd9f4c34e97258a71c6871262967cf3948f199f2cda697867c740590299f0c3a22078baa23f679f2ea84319dbcb0e2c78d6291767431088b0a10d673f02f81a19afc3269af485716387c90d5c85621483559cec7f61fca2c20238b5e10d67333258e099c8c882202903f3f7903d9bde6a21fc668f9a385e19bac3920e580d22c666db0558475286cc2a11c48bf0c9832e13e48b722d8a1a22f66d79b5873a1ca99219b5d9521d198e58c7cd2a8c763530d3a3518b5c8528b548df2378a6d9a5c5961f24997264899618f667f02f810d99bd5f61f995e1995cb7613aa791994c6221724b732dca79d993cd5a385498b2628a6d661ccea6616607322a60598fcda63774daf13f8dae76c662710fa0f9981c3429818a622218bee90966171cc890d980cf6654565bf1d787c196de69632f65b3244997d964c90a53f4a2b3778c4628a657b1d587c1954c0c6045631f8c7a331934c74e16d87c218da4d2177631f27ca31d951c32617764f310f86a9937cc4633a8de15d0c7121c198ed486e7424869741927c01a00781a190ee43a2334a2b2878a2991dcbe22fca33d866e022708a0dd84dc34e10860f783da136866868e86f60f791da1221a1a0f591dc69a1a2a18d917c7da24d89bd0d5c35610d5e3b78e894675963fb2bf8b06302420b08281c18dbc98626882618d0c9929275d5f7579c3a0ef9d658c1c3320ca86418b3e16285d89467cb5e8b858a166227a16d486c7067a2521702f808204551ff24aa54547ed216486805116ed1fe47e805103cc5ba20f40ef03b800203c61fb17c85de33785c9865ca828c15e8b1bf870a5cb5e870caa739790c3da9805e071969e4133cc3c233c545799394553afc9ca3af5dc3121a3f970cc08699f5c2b29da475708c47e96f55f395595f1203c7d22035b5b2ac9b591a8cb721a852b710192b5706c20e9955c13034a1954a5c13e4a555d727a95d56fcc14a1195be72809579417c226917487b1d9a4dd0d0cab241743170c58341136c4da21e5bdb13690a96d9c20e6d9495727b89556eaca069945b970bea3416e3ca929045b8736ca2f96ddc5c261b5b6f23e88f6208a6156d9c2f28db48eb29b814e23a4f8f3568f8d437c8824375b5b24d87da2848d4226f5b4f86b9e466d0c8aa8685b3734581d16c5c9ee2a389596c3c02a2c09aff10483656bdca6a3775ae728589bd6b8ddc27815adb1668bfe10c5ad316687c96b2c33694084c282146b71ad8a6d69dcd768025a5776c84fd693ca0e1f587da300a1f9691e55a0e85a3f2ac89361f69993356999168dcdb229b53878589eda145a1154d7c90267e890a244935d22eca7a242888222ea4f54d5d35638a8e264e153574d58e1e4d65a33241a4e968ade8a35a9e85685c7de1f6a4f167ec7d61f6a57967cca7698fa4f567bd31a66cca128f959a70a090d1665ca1224d87da352999308589bd659c762060593795482c1626c7d683c58570d3858e10d4c072828c055ffcff221f57f728495795c6c41636253674d987e64dd570737086c95c0c34e17850ef24690ed255ca8e25746a325587fd1a7c6a228c869d434c9d243456ef2e48c2e2c956db28190a526bc14a95249ab9d689ae2aa946a9d689ae26a8ab22629472387985651b49af09a9a0226ba7be)) (q (ReplayFast.packedGroup 6 0x4618a251e5c1424f9458f16381b6537a69640c458f87c951653181b6537879654382fa504873a0bf93b22438ee28d681f6163943e462918674b951219b89ea0918fe22d7458f531a1f25458da206d94de40c8796543918a461858e21582fa0bf94124ec873a2438eee43e9d2e544948a34c8dfe3198c6e53f8c5e2478cc5215d03206d885653761f31e5950e40c8a929f250331e5950e53181b6537918a46194662a49baa74b93b2544a1f28e793e60be86e250490325458f6636994aa377865e52290aa98961f306d94de1e5950e2a494c627f94ee87c94120be9966a258ad254594aa2408da28e694fe932948987cc992461918a06d94de1e5950e74b95126ea93b251994c64f986e240c95163d9a28a52aa02e197a626522503351994c61b8828606d94de1e5950e6ea93b291690323b75d2f280982f2a4a23928dc1b606094dd1e5e1f254581b6537918a461879628d95122769d2e52a996606094121be8a7a4f98206930948a3b8a2528d8905628b8abe50f8912964859a98194ed1e5d3b287c951606d94de2ae94c646291864f98a7e1e5982e5449d2e52a996619783061f29fa616586e251947974eca1f254581b653794c626499668a4941253f879652261f3531918a4618e1e5448d16a388a268f88d8a51993e605f8a0a2ff86e205a8b5e0479c517e7c2fa71b5d2f06d94de387a601600ce1e54557f70a086e293c506392b8c9a8a24a27284a40506dca2606d950e46291863898e2a5459512350a28a8a4a29e31994fe55f890a53b89d68b68a2b4188abd289c1b65438a7e4f941b706d951628994122a48fe287c94ee53f890628a41b72a48a265048e2254481b688f48cb8c38a9236c8dde2d9a2e26009d250b3caa620281920b388c9289caaa5fd95122a48e225458da628994c60a488eb1dba43e38489ba26788ea7454a275fd9512388951690793b24f98a921b78282289a7ca5195d1b3529d2d5fdd7f65319a1b2a48c255fdd3e61b7a4113e5c0d60e64a375fd918a461a29d090c1fa19782411aae3aa8a2455f064855d06dc78e2a482be0c08a062b289022478a2a53f418f1c188822a282762a98fb228d90363b08eee3e5900e0aca32a9849d1a1aaa2da01a816206d818e71e8e523cb4a2b22093e609d8aa64f9a8de53186de2a48a2a7e7946528ac47a05a8a2a05f9a19a37d3e62a48db2978946605f86e605a9a1a28a5f9f974a7ca3459f9d904ca92904891e53f88822a78902a379466a38cc5e6cd68df4f9847a05a817e6868a2a0a08c265314a2b05a8a8aa018ec23b38fb24008d9e28a5033431a805289cfe253b89e62a4866a38895164a9a1f252294aa53f870215a843e07e8d362a7880a1ee8fb63e2903228986a9560ca924629186560623b34598357e7d51638895117bdc9a226182657a6cd1a2d58d89720dfa67209f9212084b612c9e99720dc827d284c212384be7a6dfb27dea7be7625c837209e9a76282a21329ef67ec809e2db859a0d95e9b025a8de0d983fa7d8a41a88e9e9a14e9f79720dc827bd82a205f9d89720c09e1769fb6a37836617383fa10484167e79f627209fae335906a2cc8f0e41d8d6a33b68df2bf8b6e7ec849e1329f7a9469d89a14c6dea14627389c9099a36cb9e82067b724d893a2958a5a9ed4fd32d28fd12d7d3b250f80de53b47ff2d787fd3f4c9464218fd233e68d717d9091206c85a20647831e083451dec77a1e168d300b801e04568cf138a785940c02e007810d821e50282184ca1279da9a32e16281183aa8294ce33368ce217b68c704c9c7aa30c19e3a38f2da2fcb3a0d1689b17fa899a2ec3ae0d168b71c88f09961c64e961481b2d78c0903eca0e206805203e8869a2cc0be98263c30bfa3c190de43686564472a289166c581c61f8a4460a9643b064871a0b19fe290e68af06e81cda2ac88623f68a70528475a28c43610980c60e8689f1db829290f9d2626e89ae0bb689b8b485829c48aea16b686711186f20dd5c2f6f58d6e70b5de7779a8659c7c3ba9c7447330e8471a25c75a1f164df3518d3e2c997729376893322a485208c8ee23d8822068688f00b8399a22c06a0a8816da21c0b61488379046c0c60ff8119a20e01680d83c27f95de7a209de612984aa79a5de7a209e3212f9de5a20c4c213184ae7886867a20a86676b84ca779686712da865a20e02277284b281464bf2c6a4bd8f7cd3a18650f330e989128cca963698dd128bcd36196a3dd25fd85a356847630e8e090b3ca3228981ae0b348db0b282c625e897e28b8a3223690f237f687f36f8e09a1ec6ae73a6857319a7c530fcc3e11b66db072a5a998ec1ca3c266130a187060b157430b282c625da855235cee698e901625b88d5486d7424865e072789e0597ec9c697e6197272a1953d7cc3e9b64cd318886ae3348f5e11d48cb24188c9932cd3a9846397274a3953f0cd5a9324d872418fc12f9cbe6361687727d8d128df5c732639c71a1cc7121c698a9a1bcdbe92048d306488d1a1ac112) (ReplayFast.packedGroup 6 0x9b6c276274a6d94b1d2ce38792c5a37c39669f8d568a252c3945964d4aed2ba4b06847011804e0a7a4fd620e25e240890a823988161fe08e61f64b3246a4b1608e84660865279499589a30ccea8c3663b2a1a639a26e31a96165239489841a11d82638798294aed2ba38792c989dc7ba89da4f589fca96369a27da10c90a897529f344929d61ac9062429869881ca7a2af5a33881a2d925cca0225c4f1b20aa7ea68c4e8f02b8836039882397a8bd10b6c53a02da2560658e8e3c641470b6814620881a9115c13215288c6a30845541acb860f280b614e9709413c3fa1674e932e08bca41fa2d214f9069067cb8a231819e31d904e3a4507741da2bda02c682172680335c8fd301e8fd19e2cc4611e817e7d0508701e90859b4c1baa2666af8b490b9989c5da074661f17d85c97edc2367de5f437ed9d8e760849e76753e77d09f561279f4d33bcb4e20d83e64f98efe3c1a2b24128cee2ba8bcd7e2df8a130a8417e2df8a1239fc9980c17e76365f32e197095c6df5a7ed971a761847a2db9afe71f849a7215aff0229afd5c6d71a7d65fd753c94d638994f97e1cd6a96a5f5b7d69f4212f9f7d7d6c49a1249f4d5c6dd8611e971a3a99fd63599f5a1269fb67ef8b6e7e1809e17683667f485ce0e983fa1058b4a7e8a5f27d9a6269805f877d6849a0369efa97c825e9875f772f3a5ea03a5f5b5c68ea67e0a6ae7e38b4a7ed8b6e7f58d66761847a97ca6d2027836617383a60fe84167dd9f5a7e1a6272e185fe20da6259b4e5f27df80da7bc825e9b466af7df80da9e25fd70369fd67dfa6ae7e3a78b1769ef2097a5f29b4c2a208d93899abdfd67de9d867ed9fd632b9f8635ca5a97f5dfb61269d8632ba5aa7f59fc5989e7129b48bcd987c236984c16a4e2571b34a97197f5cd7697c571b761847a7f59fb696a89f65c689668a080a62fd571b2db809e5c683657f5dd867f5847a0279fb62db8366105a5f29808d727e3849a7f466037e1849a7f165f37de849a7e95fd72a5a8457eddfb67e2849a7f25fb713284a27df5f737dc9fb635d9fd57dccd6e35a9fad761e56a7dc9d8596ac16a4fb65939649d8211f9d79964c4aa1219f417dcdf7212c84867df5f7376384827605d8795a9f72761849a7e5656b11e817d94ae2463ca64f31b6a4f1942e78a5fb64e303381a58cce33286564cb0c4830e0839d158c5c712193a315929ca8607287061b78f093b6c7061948eda91c643f04da59d90dcdaa90c64131b9856a1ee46c707286c56f9cd166f96333407900a8b6625b2a1a84d708ca022a3a296347a33225681ea708623f34a9b1588ec1c6a0c623700b8175879ca8607282a97d1ccea8d35d2f0bea39d746ca9629b5c238b58d89664cc526cd58b30408265628c74a0b1589f12e9d0d600c73631b8da237f576f0cc832a18d571f1548dfa5e357130a48dbe1db86cd426caea0df4ae78b4a2aa8958ae6426570f847a0ae14e9ee15c2c37a9b48bc55c1cc5e91955171dba2e9544c91293d550f19881ca037a43553fcd2a2a5a8326c581d207a8b6a8e987f93cecd166cd9e9a3ce889a94387c953be49a09254df1c4870663a54c70cc832e1b554ab08382e1519d46652a971e1c0970952ac6fe1c3970d522cab266450e708490e5519c706a0054135049f4550fc4a27fc54137dc849276153e72d3a8094ecd8b25c4872a62846071a68536181989d237c2da237518b2a48ac9461cc8a92050fb1d9a23540cd85a43ca02e3824a2b8b689d629e8a293dbcf6e9709c228334f6f806a0521229ffd3cec9f62a5a37534bc5da34b4eef00885c9379cd7635ba1e534bc7ca097859a16599c1346cc5694a4c7f31fa4b1340cd02170a4a52d7c2d606a4a373df90891fbc05e2cc883625187ee3ce8bcd243cb46131a6ad232c2fa97c48573698a928c38dde3798d0a94247971d58181163c856544858e06d94de46291861e593b227a88ca1be874e1d5875252294aa545a56a50481fa1978db2387950e3f88a9253b8dde8d2a5e237982ce3138d0a51994fe2c9a39a20790d624787be23b8cca23e93e605f814e2f8a73e05a8b5e71348cb06d94de1f1858e4629186243950e28d88ca5454a371e593b206d94de243950e0be941207d93e616388565448d3228d94aa1d1865e0508ee28d88612168a3921b08db21b28dde0a68c2a978846d28dc1b6537890e54382fa50493e609d885654487964ec89ea163a4d2071948a1d2a5aa19ba4fa50f490f215951228d98011e5c58e06d94de21595126d99412243943e4f982761e595166169c9e52a8d2e1968f26522479706d94de1e58d1a1f14797243943e06d94de1639b665048856544874e1d5948a52a951628b8f6e5db8795243c1b6537890e6b4858e06d94de1d59516346c85654482fe387950d243c1b693e94dd215c58e06d94de462918656088561d39d1a085a25a35285b6938a37e1f18d96346a61e2e79705215d89652a88564ec8bfa2ff8bda52283962d7811e50f836e1959ca5215d18a))) (q (q (ReplayFast.packedGroup 6 0x48b8d42921935e319a4f6415900a345957e8b6921149ac6de0a090d28c68cea1938662914926987cdd2e280988e4499f8b45681fa193a31a163598724899f91c8c7221a09f8a6618aaa2a4a8463699376929922d661d9867daa4a64885987048a252415998647ea17f4d7a25d661c2861c1998562bc7d683c98ae163615b242a2057e2d1821c887d64978da683c8ab2492868247ca84621f8a924319252416a8411c8c22e1e38e261c88972494472308b878e25c8e2648887227da45ef17b92be0d3927d4ddc7d683c93757dac7d683c936d47ec7d600a804e011803a83c91f916ec02a013804600e85ba1dca2e97cfc64e8c65d2f1f58d1e6c549fb36c89f9704c9f6352a45d259cd1e25949fb2ad829293f496727e89656bdc7d688f53e77e293e5661c1f662bd35e64d589b09da57e050588f3528ab6089a45d622cdb2620ca92978587f2968a4e26f4a3b28e8a3e2e558773048b46312a26e9ae585330aa179610ddb677d8496794580f2929af55fecdb25fe580b65487026364b5b2d68ddd5fee392377578b2a5a37225687d62c9566f8548d6e85f564f795958f35d9e9153bcd76856419f304819d521c7c21f294770b5a73d1a9c7521a9947941ed6661f9966d1a9c6a66ea9079518c16a4f3507b1a982fa88ca46e1d6876274b8a928e689c251d94964f3939a1639482976948607e8da234e828224a8a869c846a7523907a1d4876251e86a64aee6ee52546a70bc939a1d694764f386a653fa6be83c46a70bc87621be94960a081fa1e38da234e8d16a388d1a914889a51a94261b885a219586a541ec7521d8986a51892ba61a948e1d6876253b967641e967953bd49238798ae1f2859a165978e603865a72052bb61a875a1d8948e53b98ae59e98de568865e1f29fa616586e24ae54ef1f2859a1658e1e62a94ee60254ff62692ad53bd59e5e296761959c8151ad8525fe546397198b941ece1e6ea96710c6c31a2e29079517dc9a0ef9fe94a8c42295d8435450c64e194958d44fc3ae8544f63342a435259c1e62594ebf061913e61f8e225169baa3afa8e65174ebf44f946a3d881863af822e59392a13afcebe44f946a0618a9251895924508e2253b546344f946a0618a068f08aca5168e229f752a30618a920618ebe8e69461450d2a20614ebf51a947244f8e2261d822e0618a9253b890261093ca3af910b53f858d3afca8a220880a07291428cc8ebe90280de3198c6e2ee910961dd39644f818661d987f51a947161dce226ea9459610c1861f8a23e60bc7e616351432a189e68cb86c544fd46e0618a02450913e60b58232479b8d1c8ca860728722a2d87ae9b656571dca64d593d4fe22654ef061a2962268ad151ac186450913e21554530ca832610953fb9b687ae98e52cf70492cb8c0a4bd4b1c36e192a07103cc9ca1f9890620280f1391c64e6064a7709d90d1061d46a3918a760618d166cda3fe7a68d4634f8c4e4508b264b0c33261452bb39194714a4c7e6868528f103a76142cdf6a0f89f3d3dacd462f68d953cec1fa42c418739181865168f6a3ce94ee5934f3b061945a3918e263da94ee59541871e38f3a2269b861e38f3a226a2fa36a8d2a51a818617d8d1a8c7a66a07a85e20d9a4523918a753ced46a1f28e466198a779579471061c78e3918186608928e4a48f39061d46a29d93fa1e3875a061889a1f14187391a876949a8764b189321d6976e0898ab634aa2fa346a31e1f0a4fa0748a6a21181ea5088cb20bb8d5e99f86462c689f28ad8186244945d29dd46a0af8e465148a764ae988ea1da51e4b098460c1944d4b0ce4656492ca4b3a6168949056346a2fa9458a6262088454aeca7638792c262292ba6e198414aece4694992c64ae8e1e916a252415a5168978902346a2fa2988846242987d4b0e8761634a771e38942226944e391987694987ca947998633aa52229d89c6391a6163b78bd6a1392c1661c1d232b9f7251b58771e38942226986b1f29867345a50d513c74e1f152af2a589f63449835391d86639189424ab889a5168f661f2859a508a8de514944e0db93961959f614abd8665168f665149866516996651a8e4651392ae33a8d0a4fe8d1a8fd81821be8a7627193ca4a78276240a20e3b78ee22f5a36225481c6951914251b89128a68a2e5178a2250852af4f2946a3919866516944e61a89c64a7890261d9a1624292ad61dd866516946a391944e06086fa61a82768838ede2f589c64a781d2661890a92ba292518586b65993f9619d46a38a946e345902251a8e2a921946d618c65e606529f29f82769229231391e8fa391946a6228e2a516879687c4e4751a8d429218c664a78e468ff957a5618a0a619a292618986a61d5013193a8f53facfea40468fb369a2f9a3dc1fa8c6c87e8c6a3f1a3ccc7a3104a3334a8a313f0e89e5c4475f1d7a64e3208fc1a3be09a0f6a071a3ac7ba3e68c6168ce0767b0853a8334d871f98d8561aca7a68c586361a891261868e791ba3a62a38899) (ReplayFast.packedGroup 6 0x6238fe209c91266228ebe1b9917e4a191d916eca922b4918a28183010a1c1b20a18e2a47f4287661818606c985a38a92224c292e6629827634da1f61948f263b7a25249f8bd63eda4124af8c5e9f281d22a58cea4db92d69fd9a4e4d841b7264a289061c18606d828616e85ee4cb861a4c882fa2a4a44e25d91cd186c5ba06185ee0a1932e06c81b618692064739b964c8866a6bd8da61af93264bd895fa309819186ce224cf45ef0a185ba25781b606c8df24d3887a48891e219a88ca4db81ca00a804e07b89ea4c292d634d81fa0908cea3aba35a8ed8fbe4b9870e1868612904836e16885ed37cc1b20a185ba25791e206d88ca488936e072887a4c2865e07e829236c87521b285a2659937e34c89ea0908eae8ed86121d092e5257dc1206d495b26ea44116ec1b62ad81b2359820e16e895a2578a063ada76d257c95a06d85ba6d9828606c91fe4d3495b06d85ba083804600e876e0699d1516ec1b60a181864cb8a060bd90a6061933e06c85ba388932116ecab628182f635985ba292a3c10a1c28606d48d325685da25748cb2a589f921ae4ca0ba428706c8d66061804600e8e2a21a93224d582921dba44226e828521ac8d206c41b706c81b6061923e494886a497879638a924106dc18648f81b24609f463f892462789af63f8924624191f236c8a9249287e692ea5e205a923506cc1b606181b2232923d06cc1b245d8df266191a272b91b137cdaca2a481b245d91a26b29d2e56091266b291a266191828f0911a07289d207d8a8609d892a2a788826138ede050a4c2456a56633aa84e4078df23ec584f2f5984e2545987061916506cd1a26b2a56e06c588f2aa87de24d8a9268d41b306c91594b6c2760b148db6228ebd06cdaca468818606c9a1a4b641b300e8b0e0e8804606d81b21c4878e4608b1e013819223285ca1dd9ece7ac85fe7b548cb6b29a1a46841b7236919623291a2280988e6d682f674b915a06d911a449864e07e99868e5917d704ca9227e5b5b71b91a1232daca45d8186459804600e81a62325acb23691951c1c9d68b6900a1c148db23691a167bca0a21c48db061916667b88da1d4a535236d9ee460890a061916672b91b244c88d7453819231b874a23588d967bd18245d99ee44c890a29e8882449827690e914d67bc186459951646c9937389917562bc6fa930578b06498a13f3c1ca96148cb0a488c90a1c1a60bb418706191a23f3828646550f789487053f3d1263f3918227690f66598f6644c914e456948b242929d4d7cd2a97450f738791b116ec5ba1d89c19234ce1e65991b10a1cfce6ea828516ee28643d4287446828616e8fce234897700a804e88c81ee449858e1f581ca7bf87e645f45bb2aa868246082be6bd89763678da644685ba163527b011817527fc36e159a06521ace1e49442871f5802a1f6803a27f8286248886947fce224df49f327c90672c78b222c38b0241950f7083a76d3f3d17606190f644991ba2aa86822a48da63f3a8464a99af67e2911946ed1ba46851fb3178ebd476c8822418a8aa01816a91251bb38891b143dd17606191a238a9195419cd2a5e2486b0438869255c9561769b153f3cab22a48da6907a8450a1c7d61f689fe2488fcd061c28646c81863938f6646e802a01381ee1a0804e2c785ca34585e5061c18645d4287061828645d4707415a1590a1d14e0a1906644c42871c1919646e911a1cd828607d98ad419d1ba37a8b0e2c58c8e4608c6e1cd90662ad911a00a804e089875a704912616381ee0729f39419c70646591ba44691824568d3a60090f6419a17e44951bb46e86820138b1e17d85ca2c0a8e29268d1651a51cb3af91c76b2a08546ed9b24565027922a4c11c1c18645d9baa1c1818645d9c6e234c2fa44c47074608a921f5a0f20af8aaa1a0a8463678da6446958216ec8820a18a9e47f8ede91691b1061c18616e8a021c188d28f991c9234c70616e8aaa66591591c1d1821c1913216e8aaa0a1868287d88d236789772a4a845234c8820a18a9e3b791fe47e86de2a2858e1f589560718f2244945bb16e91951c1c5ba061911a46582f671b45bb16e88d21a08706284878e24d87da389925e350948a9dc470716e88d21c18286389935e40989764dd502764d81f20819b5a67b49771f68936284948a350878e1a0a771234c18616e91ba46087d64d7a0f238991da47b89c63508da623491c516ece2616e937648b935e0a0a4f641690c6a088723a388ebd16ec186446823f0839b59061c72287c8ab606181f225d81fa16e823e4c2988e7048a0a4db90264d8526b1f9894d08fc72287c818607e85ba07c8e2608f887e431905a4d7a4f508fcab64dd8d4291789f64a99301061c23e47e823e1c8a1f27da82821c8a1f24d7a8e289781864169213431a82108fc72287c89d248485f66238a0a16e86de0a090d221f81ca2a1a31a33a8eca431894e198a35a4168d8a08f8bfe49f927a20ca4f516ed22238985ba48b5213460872287c926a4888e26)) (q (ReplayFast.packedGroup 6 0x6da9cb20ce87f63bfa2b23e98f7e1e3893a24f9b822b59b7a3d59b9a35ca7464d89b5d3d5c9322dc4ad70039b1a03a9b9246099ae01883de6da9cb20ce8f0239b9b8a20d88aa2279a066df933e69480ae2b54b4f6da87ae0039b1a03a9b9246099ae2ea832a24e8936266899e26189a63078b262d58b662da9b826e68d926de887235c88366574ad777a984d269ca5a28f8ddd1ffc5f619c822e08d909903ac0ea1ff8c660039b1a296899e2618e0a269a76a2e79b8236583e235d97ed269cc66296899e38299ae0f794491ffc00e6c683a6101840a66b9b8201887fd03acad62d39b6a0039b1a1eb80ea2698b9e102a76a66b83de5e08c6e5ee49a726789866e08d9635d89a663240eb3198a5626680ea23f4b4f37e9b721ef9ac12b5cdfa6dc47ff2ce8783a2f8b823d546f720a88369289b79039c0620f4833a3c08e6e0039b1a79080e66e4a6c669440e702b80e51a8c8365f445a76de88aa6e2407735d87b619f400f0eb893201d8f0239b800e2d48b462d38b3a6de9b8a6e69b82183a02a68199ae01b80b203980e220a82361a89a8d03ad8e26b0400f1bd9a0603a81360039ac20dcc2d68b740eb6b080760dc85fe6d7893a17d893e1729b6a1a08efe3e980ea6d587aa12986ed03ac5a601d80ea6de807e003837217f9b5e24e85f624f85ca6da86823bf8fa61ef878273545a701d80ea6de807e69480b61bd9a063c08e6e16999ad1e0c47a74845a70eb9c2e77280e10dcdb6a1bd9a0601d80ea6de807e3bf8f7e3bca2d20eb87ae19c822e7299a8e951823666b9d3e69480b61e0a2160dc9b926e0852216946f76b087fe0cd86f624f85f2021893273846f70cd83ae1ff9b6a12f8ad66d785d66a382a21eb86f52b5c36a2978a5a24c893e26789a216886421b48ad66a380862f2c1ee0949ac12b5c93e071a1f91ffc07603a9b7a01f8f0239b83ae66b80b2039893260b47f71418ebd03ac0ea681806e0eb87f602380a266b9a8e02c9c2d1fdcf064128f0239b89321ff9b822e18bca20a87f51ffc93280a87fe66b882a02c80e503acf064128f0239b83ae24c809a2b59b8280a87fe66b882a01880b203a9deb4739dcb08b909b7299a8d2b5c9320268b862f28bc620a8d729259b9901dc0760eb8932426400f0eb89320038f0e3bd8ad6426cb522d19b7a6e2860e681a6c212f9b692b5c00e3c38ef601de8ba015806201d99ae6a385ab73d9ac1003db7218083ae24c800e1608ef216aa2160df9b822b5a8ba01f80626dea02a66b45ab0eb893200080b2a2ea8be66b8b526e0a02a6de45a73289b55003db6a6dc860226789a20da86460eb8a5e296893a24f86ce1729b5e1a185a616a800e4265d3f020893624f9d2f04da811748c7ae1bb5cd7167841e7359b8173dc93224f9ce309481ed735cb3a2e183aea2f8f573c1904a3d55cb3130848e6e25ca724c893ea0559cf6a882366735ca36a782366715a9366a82366a259b76a4823666d498b261898970bc3b201882369e0a8b9706cb8a9c29c133c78c756d6e6d23995af71209e696b2daca6bd9dee1279e216bdc4ca128a0cd6b2de32837849a85b5a4f69384aa12e84868035a4f6939dca11f9e0d693c48a12b9da968dc36e2efa0bd685dc2e35d9be9661c03a01181a1638c2d61ef8b5e638891e0c35917272a3bd642c91254658ff283810a74858e30b587be623c5ba0c3584f018833a9de80e944fc31644fa1cd1bccc1a14fa72a1bc844d1adc6ba1ad582301680e5067c0b606751831019181067c55604a819d560de6e81584c687a41bf06f81ed51dde3a789541396494114ecc292933536f60881854d8c6761bb85f6a02533f04d88e693853272cb8b822bca42a2f25303152a8c54bfd4664ec52f7016a6fd090c9ea09052e7052947503cca8203c4dbb36ea8f11b1c9d21b150333569031446c48a4464c7f274a259221c88631f50872d29085046c08a04652d72a4a399491c7de49152bf13da7a54a1c1569f84c3f0558c3d4a0da16061527f8208b0685e525f2a098e1492cdbea0743570d5a739491e7f2061523f96683a2034a30148dcd462e796f1409ca7e4095207020a41947fdde647cc50a3af51db1e9a2f1473c23603a5183031a725112cc1a146862a112513f2d1a1ed446c51604c98cd3c9e03635aa03d3adceb63c99ca20fb83ea72c4f273ad9ca681c83f28264eb73ad8f260ef83c273d4f273ad9cd60f3a1513adc3ba0f283c67384e1b3ad8e1aa2083ba0f2a01d3adceb6a3b83d20f8a0793addfe67f783ee7fb4e1b0ea83b644f4df32d1a6b928aca2a83085327ad4a2b14985227bb497712e89761498522755497777a853274f48d77759e361559d41186e07e86085567b145ef0fb8bc50a1e1fe26e8e1909cd2fe4c08e2638a991a645a29e9218d423198c8a55f990a2428a2a63f41b3064871a0b1418709c9176061998646081b2242879623591b106cd196661827206c91262a491766eaa34a6bd911a33a858e950928109cd98636c91820a18a92) (ReplayFast.packedGroup 6 0x6c6405f6da815a6d59b621ea85aa24c860e6de800e6b792be13d80026a389a22619b9a01789462d295ca01d8265000c00e6b78a5a28fa75200040770e985aa0569b560039ade0c99d3e9e183fe6949b826c68d721fda6ae33e405f6d885aa296893228f805e6de860e378405f6e68a5a28f8de20039ade16a823666b822e13da78630c9b8220aa801000da8e6d786a200083a66d8878e16a815a6d5800e6b7832608d99ae74f83fe1069a526c69b8217f87f63c58f7e35d8675000c6a20e980e66a39b5e06e9b621e3805e6c685fe19c8f723dda2d21608e9a16ba8ae2ba80020df405f1a883a60399b5e6a39b620569b560039ade0ff840266b9b82017a8ae3958f8201d40e71a8800e6b7834e6a39b6a2968a5e1b49b5e6d885aa26889863af86e22b585fe6c683fe10099ae0999b82169823603995b52b5c00e6b7834e0e99b621e39b6a0569b5642485823dc867688b8d7608d9b829e199ad1a8c00e6b785aa2968a3e4af8ddd16acad61a8815a6d59b622da85aa0eea7626c645ab1a889322daa02a6de9b622b59a066da800e6b7899e26885aa6a382a258c89466e685d22f29b5d16ac00e6b786a202285a92f2d28e6c686429d34b6b0039ade1a8808a24c893e2f2815a6d59b626e083ee2b59a066da899e2619a8e0a88d9635d96392b5c6a20569b566da9a0612c800e6b7899e261834e0ff841a6d89b822b59a8e0a88b6a1749b9a3648d725944b6b6c69b6226789a26d7864217f96452b5db826c69b620039ade26789a226185da1739b9a3649b5e1908d7217f98251a8c15a6d59b6a68184b20039ade1a887ef0d38ebd1a8da0666b815a6d586a21e39b6a12c800e6b7899e2618ad61409b620fa8b6a1769b9a1fb9b823648d7251147ef0569b560fa87ed2dad9ae0569b566d883ea6da9a0612c800e6b789a22619a8e09982a208d95291fbc15a6d5800e6b7832632487ee6e49b1a1bd852638e47ef24e89361fb4ad70569b5650883ea6d846a36da9a061a89a8e0a8815a6d584b20039ade0c9893a24d9b621ea945a140834e58983ee0ee9b826c687ef2e78c511a8c00e6b785fb29685da28f8dd9169c93226689863a98871056c00e6b785a613b8a5a28f8de26d8815a66b800e6b785a613a9a060169b6a11e89a226185da6a382660a8823654a85d20f183f66d79b1a6e0a8ae6178ea26948e7e38f45a705699ae0039ade268898617e85da6a386a29959b6a68182a26d8826608d85a654946a305699ae0039ade17e85da6a3805e0e983fa1059b1a6d89b8202c8b861a89b7a20d91ce399a2d20df85fe1749b5d1a8c0b20039ade1769a8e01789328ae882a17491ce6d69b5d17ec15a0039ade24c9b9a17e86a20e983fa1059b1a6d89b822cc8d723a99b822e199ae02c800e6b79b7a20d8bce41fa2d20df85fe1739b5d1a8c00e6b7809e6e699ae266899e261a2820d99b7a6d88b626e08d9221c8d720fd86a117edb6205699ae6a3805e0039ade24c89a2261823609985fa0e983fa1059b1a6e080b22e18b3235c87ee6dea2ba20a9f7517ec15a66b82360039ade24ca2826de894655785a70f183f66c696ea6e0415b0039ade0c984120569d3e68185fa6bfa2822db85a517ec15a02f800e6b7808a104810e2daa36e6389b726a3832674f9a066d88a5e296899e2689b6a1b382a22b585d26d7863e17e868659f4ad70038ad66b74b6b0039ade05680be1049c326b0415b0039ade2968a3e05685da2da9b2a6bf4b6b0039ade05685da2b5ca5a28f84ee378415b6d8800e6b7808a10483262978a5624d893224f899e2689a8e2b584ea13b9a060569b6a6e282a201480c66c68b4e17486426d785fe58783ca6e0a02a22a9b792d3ca5a28f8de12b5da8e6d8800e6b7841224c899e2619afe9e1a2822be8b766e09b7a6e68d922518d725f783ca9da9b191fdcb86a2146f7149a82903acb922d340e724c86f501fca3e261a53d003db620cd800e6c6832a6da80ea6d587aa12983d20398b9e01f8efe3bd8f7e3d085762b59a5214c9b921fd8b4f24e89362d5a4d52b5cb9e6da9b561ea89322c2a08217d840e19c99ae08b82366a39ac272984fa226433f02080c6103a77501fc0ea6d583d26da84a60ce833e01f8b466e240e703a9b566da84a60cd80e61fdc4fe3af40e70399ac101fc93201f806e6de860e68140e703999ae24c87f602385bd1fdc0e666b80ea6d59b6a1299b820cd9b7a1fd87ff13e8ebd1fdc00e6c680c603a9b560f49b6a1298b3a0cf8efe3df808273d9a8e1fd882a044822e01d47f703a9b560f49b6a1298b3a0cf8f023f5800e6c6832a24e8936a0d90866e49b9a2eaa4d9039db8203a9b560f49b6a129833624c80da10d942203984fa20d860e6de40eb0039b1a0ca893a24d80ea6e48baa46099ae1fd8c1e2c98b562d98b6a6e09b9a6de8d7233b47f72d3878e0039b1a03a9b9246099ae0f780626da833672c833a3bf8f7e1fd8ad610287fe6834ad70cd800e6c680ea6e4918266b80620f78b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec858901cc00e073848604b843a158815e24e89366a59bb201ca88a3a08f4e0398c1e3af84fa0d883262c980ea2ea9bba6c8850e0f0857d039dbb62299bbd01cc00e121843a158815e3258451017c9323a9400f01781ce121812e0039bc26ec9b22146815a8aa8f3e6eb87aa0ee8579003c446017848604b843a24c85d201d834e0d7831a0039a9a6f89b266fa815a3ca8f121bd99be01c86a1003c05e111831a01d834e0039ab66d282a214383ba586400f01784460c687aa174848604b843a24c851a056a2aa3cf80e61699b526cf800e2b545a7121805e111831a1ea812e0ee85a90c6c5d2121812e10e89326cb9c0e7059bc60ee831a1bc9bfe671800e80a9bf5111c48610e856205787fd017c1ce0179bb2111844e121812e7039bc66bc815a8bb81d9113c5d27054447017843a24c84461139bfe00385133a99bf5113ccea17c4447121812e0c6cb327039bc6056a52a2e08319017c05e1ea9a9a1ea9be2121812e169405f073848604b805e2e784466ad9aae146815a8aa8f3e0399a99111c48604b851211386821a2851a05684468aa9bba3cf80e66eb468b24e893e2ba444f0a8848604b844d017ca5e073843a296805e1a286821b485b642f851a14583a20339a812badbc29949c1d1a2c48604b84461699bc1111c512121812e24e893e17286221699c1d017c1ce121812e24e893e6a59ab6146815a8aa8f3e11185ca01786221a29aa1111c1ce6a5848616d83960e98575017c12e1219ab6056a2aa3cf8f2a89a851a0739a9610e89326a681da0399a866ab85d21009aba017800e80a9aa5073c48604b843a2978a5a16881ce1a386d21119a9a17787aa2ba9ab6146815a3caa2aa3c48f3e0dd80e66a29aae2e7840216b805d2bac1ce1a38a5e0578a5a10e85a21b484466a6a546179848604b85622ba8b7e2e48baa6ab9a8a0fb850e17fa8652bac31e114c5023af4447121812e10e856205782a259284fa0d39622111856e113e88a69986e9111c48604b844e11141cf073833616885dd0c7c93a24da4d9073c1ce6bc42df3118c1e11441cf6f185a2121843a158815e24e893626889860c981ce0b7831e1799c0e2dd8baa2c985ae3078266728850255b45af0ffa7690c7c4861459c0e69aa6c60d383fe7bd9ca24e542df0b7850e6cb42df6f185a226789a219081ce6cb82de17f848610e856205785025fc42df17f832624e89362db9c0e3078b262df831e3c3a2ae0b79dc22bb85ae06e9a9d073dbc6121812e146815a3ca8f1207383766cb4ad73a99b390ddc3ba17f8b8a0dd431f0ee85fe0dd41cf04b84860568f2e3198ad62ba83620d7831e2e781cd0c7c32604b843a0c789329ed85be6a79bf601a81ba1f38e5202a83992bacad612194220fb83ea6ffa7866714ad70e9a6751a8cea66f445fb0f09b01114c93a24d832a2ea839a2c9835a17a8b666c2444b2ea8b250c6c3ee35c8bc5076c06e0f48339073c486146812e056a2aa3cf87b66ff80e70fb8579017c7aa2688986099805e67a999a14690bd017c4860fa955611282366ad400f003805e03981ce22a99e5073c15e0008486158850250883ea22a9bdd039c0020d380771218ebd017c002121800e2d287ce04b832624c89a226180ea01d83a6100834e039805e0718946099958608d9a9267a999e1438b8a056889a3ca864e3c48375017c4020e98002121812e0178c1a0568f32073999a66a85ce0c68cd666e41cf121812e073405f0d384020008a5e296899e2689ab67039b4a89885ce1b49bc21a3805d073c6f216a87aa6cb40e766f9be21bc9b2501dc32603a8002121800e2d287ce04b8b620c7893a24d81ce0399a9a6f8809e1738c1a056836601d9bad039c00e00084860c980ea073812e07680e61739a9e6ad87aa16a40e7003832603a8002073848607694222d287ce04b8a5e29686d211487aa03944532d8832624e893626789a216a9c0e6f0868e33584523038b262e786426d285fe5e4445316a831e11498069b28f2a1439a8241c9b4a2dfa08116ac51a9bc41db0c98b6224e89360fa83ba66699aa0278b9e3148365073ccea251898626881c6099848604b893217981ce0a8851258c95360769be2169c15a113ce72a2241db24c83ea67383ba19599aa1889685073c986268826624c9bc66719ca20fa955d01cc94601c800204b82a20738fda421882aa228e7a3a781da08b811d073c12e3a18eaa3cc86b2076815a6a0822e99f415b146a70d003c00e317a785039c32603a84ee11e8b4a1f3831e24e89366a79ba270385ce1468c1a6ec844e01dccd63ca90722df8c51003ccea2d340030039ade17e8001017c5fe60440032968a3e37785aa0039ade4af84f60009b6a0569b5626789a26d887aa01785d26d780769e183fe6e09b1a19085fe3458d7663e40776a3800e6b7805e1749b5e06e8a5a29786d200085aa13d9b6a0569b566d887aa51689321839b7a01e92be0e989a226199ae099823656c86e234581ce5748e9635da6d26e08402) (ReplayFast.packedGroup 6 0x12e9c050b7da9a6f89bc669882a212c853259041cf0d380e601c800e000899a26789a226181da2eda2c60ff826607383626f141cf158893207384b235d9bfd073cd66073945a22687c9073c66a450957105bc5260dd40e728f80e62968ddd039c05e003800207684e22f88caa508a28212c9bf62289bf9017c00e000816e01781ce03983aa0ee9ae9017c0e60ea83ba6ba80e60ee9bde01788aa6f4416f03983ba12e9bde11e80e60ef83aa0ee83a66baa67266f40e7039816e12c9b2d05bc16e24c8ea603982de6d188aa6ce42df05b800e00081cf1388ebd05bc0e66b583d26c940eb0cb893a24d80e9039c16e0738b9e0b780e66c042df0f483da6f541cf05b83a69da81ce66883ea6ba41cf0f483d666f41bb14b966105bc1ce16b816e671816e0fa9bc505bc00e00081ce076816e0e9832e06ea88e0b799e601788aa67442df24d893e022a70506ec1da0e983ea0fc8b4e0a884b201a85d26eb9bd60c881baa36805e6989bd204a80ae1ac87ce39241db0cb893a24d8c2a2db8b25073cb9e07383ea0fc9bd5073cb9e07399de0fb99bd073c00e000808a24d893e0cb80c6014814a2e781ce69e83ee69841cf2e7816e01c81da70981ce6ff41db05b80720fb9be26f181cf14c82a24f3416f05b8b9e6ab83ee6a6416f003800205b85ae66683ea6a6416f0cb893a24d89326a183da0f59aae6668b9e80a831a03acc2a8fa407303a80726a640eb01c9bc605b82a21ec81ce00380020cb856226b815e9b8850a03a807201b847a1a082de076831e1ba83363e8431f0ea85f9076c1da6b5833a3bf8fa61ec86e90b7cbaa0c785f1076c3a69b1837d05bc1da0a882de0da81ce0038002158815e111850a05b44470cb80ea17c831e2ea837f6b583da6cf436b12c81ce01b807269886b239e833789aa6c26ba42df01c81ce01b84b200380020cb82de0cd436312c8ebd0cdc4b2158815e69086b239e8f120cd9b020d7c3c21fd433703a91f10b7da620ea85229c68339076c0726f141cf01c9bc601c81ce6f39a9a003800212c82a24f2832e30d835e6f5893a24d834e0d88b262ea9b260f0851e58641cf00380020cb8c360d780726f59a9a24e89366f184b20a881ce0d383622c98baa6c983c24f141cf30d832e24e893626ba02e5909a621ab85221799b262dd844901cc00e0008c360cb899e26880720cd81ce11e84b212e89ae0d781da80b846e1ab802e0499a9e7019a6a6ff9bb20b7806a0fb832206e9b2e190852202d87f617f92d29f341db003800201c81ce11e8a5e29681da17486ca80b435f24e89362e48b622c941db26789a20038002073847a12c81da0da864615889861ed8d8e7059bee1f08d6e18098f9076c5e66cba02e16d8381073c072003800230d832e24e89360738baa2c9835a0d88b7669fa38680b41cf01c800e0008c360cb893a24d81ce2c9835a0d88b621119421073cb9211181ce1a081da6cb84521ea8fa63d28589076c1ce2e48b7e01c8ebe111800e000832e24d893e138834e0d7845a01480aa07680be11385126a79aae6ac999a1ea8b2e016858a3d1a2463c48e6a2f1837e19780e1144c9320a89c0622a8511113c9862688266267961a549851e67386ae190961e17f9a9608d99b9076c68216a85be11382a23e88faa5868f123a0851e0df81da17d86ae16941cf2e4844601c800e000899e268a6e280b834e15d85aa16f82a2586852269e81ce174864216945bf69a8cf26ff45ab68e8cf26ab45a7587961a17f852269745771119b2e6a29a4a1ea806a0a886b239d8589111c3ba0fb9b3d076dbee6a88e3e69c4073003800230d832e158815e05b847a17c850a01c831e2df8baa1098e1a11185de00380021a085b61ab85760769af26a19ad66be82a2180961d15dcef23bfa2d23e9845215d9bee1139aa115dc51e9c744536cb9a8a113c7aa0a886e9111c56200380020cb8c3617c807205b815e142831e2ea8e1a1098b7e11e806e24fa6e287e85f611181da3bc8f028b48e82113a8861ac9b2e0a89a89113da6a69e87aa43244476bc9a866909ad60a88522586434b00b9ce90c6dab222a9aa505bc00e0008c360cb856217785f280b85b60e080720c6807712a84b26bc407324e8936939400f0578072003843a158816e01d431b1098e1a50841cf261899e36483ee58e8d72685416f325850101bc06e01a9a85056c932266898605b40e70fb9ae901cc0720cc800e039815a03a9aaa24c899a26188a26a9816f16fa7ea0238875056c15e121843a1588451039c48610e856205780e6114412f188a321039c072003815e121843a15880e60a887fe0cc80ea6ff8c1e24e89362db844e2c99bc62cc8d722df8baa0fb8bc66cb904a1438f51039c33203a8c1e01a848604b893a24d816e39ea26a89180e66ff834a6bc8b6e1138b266f18b3235c8b7e17b40e704b806a121816e3a08f4e0578ebe0cc80ea307843a158893a24d84fa0d88b262ea80e66f59b3e1ea83ba1438575039c0e60f083ee6c940e7)) (q (ReplayFast.packedGroup 3 0x6be41db14c857d039c56201a8076039815e47c40e701a80726a1805e003800203a8b9e6b59af20a880e6073db121499619039cbe203a407701d806b01c800e000899a267898603981ce01a834e0c884b20c69c0e0768bb661483fe0b79a6a7bd9ca214c8f6a56743231fb806b01c805e03981ce003800201a942213898bd01ac99a267847a12c831a8a09a9e6ff8b6e0769bf601a83662ed808a49f99c63a39a69073c0e601c800e000899a26781ce0c8847a0c68b6e07683663f28bb50c8c00e000805e073942213889a5073c34e073831a3af431f14c86b239d857d0c6c4b2) (ReplayFast.packedGroup 2 0x6a79c0e6fb9ace07381da69a41cf71a82d61a086ae1e1a8d66ec41bb017807601a806e039a37a0ce40e701d806a3af80726c480e66a1806e017800e0008562057850a6bc82a20c79a4207381ba052948661541cf1ec81ce5899ad69c5a4d271a41bb6bc856217784266ba8cd21ea81ba))) (q (ReplayFast.packedGroup 1 0x268863d017d78e1d196d1003c06a01d856205791f201c8a5a2678e0a017806a01b8076039833a3bd8f423bc8582003800206e878e1ec87a6) (ReplayFast.packedGroup 0 0x6f284a37d01ac99e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,3753198971332629061),(3,28358763021),(4,30657317508),(5,7316170302288301060),(12,28494080647),(23,4581579062066830376),(26,28369841842),(27,33484271257),(31,31868692145),(58,16317849118379),(59,18151616032777),(60,7985440267849),(61,1792384318899919327876),(62,984109663875323186975876),(70,13766353039497),(71,26887663753),(72,19662509981209),(75,16449637535366),(78,4511425704489982601),(80,19670830431773),(81,8388201370433167),(86,16317709918405),(91,10351840919839271),(94,45161095),(95,88205),(96,66945726),(97,105667),(99,77428389052765562640192548388381),(103,3912966606691853),(106,54082703),(107,5174290599591316502),(108,10068167992557082),(109,66968793),(111,14592593963652),(112,12252775786643),(116,125164),(117,12885122301066798),(118,10703683565146127),(130,12252776573075),(134,20149464254508),(135,24602292883),(142,19248976242696),(143,17556937981593),(144,19257708261908),(146,13217269045277),(151,21515020424),(154,114353),(155,196383),(156,7471606868771382),(161,17555459489951),(162,25028545501227),(165,6838640511356036),(169,19524392069132),(173,9996490889245716),(174,32125832847),(176,19662099985430),(177,19662099985422),(178,19662099983374),(179,600830489276452890754582),(180,21649759878),(182,1838984329988414986),(184,11016497343630),(185,13078217176214),(186,13081841319566),(187,13078081645710),(197,20075359784997),(207,16039733435017),(208,34279888073),(209,20079519484420),(210,32126883463),(213,14596632305833),(215,20217631886863),(217,15691170269828),(220,13147066669706),(222,10351220965264902),(224,16448427742887),(228,24471752326),(229,30917873831),(230,30914203270),(231,221977),(232,30917873286),(272,4584398364667838522),(277,2003333352067440134),(281,25009673866),(282,16105367230119),(283,31452124810),(284,17273598334602),(285,31455794826),(310,16311526971047),(313,12804953034917),(316,31585291913),(330,24754742676520),(343,1015996246272198065690),(352,199475),(355,108628),(363,30913940105),(364,23130348164),(366,30253613214),(370,16655125669522),(385,6556808622396967),(386,10911423485731878),(387,31865277069),(389,10915271776421398),(390,2199420146695682416687),(393,4456676824486320267),(394,10524531889821736),(397,25549431974),(398,3500503713234621574),(409,4041640382981767737),(420,3810949247288091113011),(421,58531461),(423,11052161512006698),(425,25954172462),(426,8988401584932002),(429,4006951489216804523),(431,34291150495),(432,25550480554),(433,11969020128410137),(444,2001149307240846345),(445,20218437193225),(449,14789418569),(456,127532),(460,1774244517161117179423),(471,8987709012274850),(474,34274635417),(478,4582425770739182734),(480,2003299473230416388),(484,119525),(485,66945723),(487,31854777994),(508,30657319109),(509,10351427526348303),(510,30654171780),(512,31858448013),(515,14327059314675206),(516,15489718126728),(517,4169151857939541654),(518,8741766837915785),(520,18226795024424),(521,15833181032070),(528,11546531981461512),(529,17279518606498),(533,34284602530),(538,7894519037902478),(539,15970888681608),(542,49114783),(543,9998211568384537),(545,31595798217),(547,31461054090),(557,22829382797324),(558,7434744929804),(559,23667754636),(562,28639590047),(563,12425591528131598),(564,15147331848357),(565,2198338929291841003020),(566,59078188),(567,1182643179880373492203151),(570,4602482998240951962),(571,16383207118022),(572,14321487285390),(573,16383207117966),(574,16383207115918),(575,16383071587470),(579,20080727443981),(581,32808217236),(594,11970670340647492),(595,850138489812765391385),(596,11970670340647444),(597,30254925989),(598,34274623127),(599,4601593952324041241),(600,109209),(601,33476151449),(602,16797136160916),(604,17141399108760),(605,2198157940740216610349),(607,17555458446986),(608,7786378383466204182),(610,17209454072986),(613,29175148210),(618,114340),(619,32123213455),(620,66962127),(621,13838965879444),(636,55939779),(638,29579114143),(639,1626381770624710497321),(646,16311525660298),(648,16383205540521),(649,33471153305),(650,4295741783590068783),(651,10915477798539807),(652,66967765),(653,185145),(654,16042700419222),(660,15348110280749),(669,4087236379032089),(687,24202299093072),(690,30256771280),(691,30256771232),(692,30256767136),(695,12806295212199),(696,55939732),(697,13689750181400079),(700,25028816327212),(701,276136600307031751799606276),(706,31320526479),(710,8142874722520726),(714,20280848440360),(726,8319554378892450),(727,27699004047),(732,32939018893),(741,8213862748890262),(756,24755145314344),(757,213845),(759,8530729728574626),(761,8777846451187913),(765,17143950561924),(769,33484804777),(776,8354875116201114),(777,65386683),(783,53303467),(788,8530935482505890),(792,19662508932637),(799,23380213643801),(816,156453),(820,25682597543),(824,33215563924),(825,17212950832818),(828,7222133280271),(829,12674635214932008),(832,33619830459),(838,229),(840,65653461),(841,16867739141282),(843,8635865149816985),(865,1660426739394025480),(866,65399016),(870,32123213453),(875,8847520201530020),(877,17556937735330),(878,17555203658922),(880,8847113526539938),(881,2125489689979423114394),(885,1750639125022396953),(889,16798722586681),(892,10281332988987913),(895,13449173917031486),(898,34291182830),(899,34291182782),(900,34291178686),(901,34288009911),(902,15966584522793),(912,7081983121665035268),(913,4087237056412185),(915,66974421),(916,7298155903778819076),(918,7498148007314492438),(919,208749),(920,65383060),(922,203529),(923,207625),(930,199439),(931,2165426927223706116),(932,1025689331325168799241),(935,203541),(937,55675557),(941,15966584508457),(942,16661983364258),(943,88108),(945,1533796807164049945),(948,219933),(949,221981),(950,2182033334934986783),(954,14868009003144),(955,16655125669509),(957,201509),(958,147229),(962,1659510221278818836),(964,203559),(966,4276885838710477372),(967,188199),(968,1659615777616837140),(969,8600951751733284),(973,221997),(974,10915890115400217),(982,17131724417160),(983,53310635),(984,124599),(985,66945719),(986,65392344),(987,8315629300906029),(990,203577),(991,204601),(994,211771),(995,34274635414),(997,30922330279),(998,164639),(999,1967197832493946920),(1004,7444245549811274778),(1008,34274629791),(1009,222017),(1010,11842745355909),(1011,5047133657292880409),(1012,8262059592213),(1015,7588219999861902358),(1016,115401),(1018,3092013497195602152516),(1019,217929),(1020,10032021148561456),(1022,213837),(1024,217933),(1026,211791),(1028,2995146326817305),(1029,217935),(1030,25953136282),(1032,65399023),(1033,1750498386051349014),(1036,34273581227),(1037,7516303143849202714),(1038,201581),(1039,295536007888346133676176406),(1040,199535),(1041,204673),(1042,208745),(1043,13217941245605),(1044,208769),(1047,17548070436506),(1048,17555327115938),(1049,56732355),(1050,2165429059816541711),(1053,27022487767097),(1054,14595390725148),(1064,27777595396652),(1065,34284613792),(1066,31858448555),(1067,12530075127439),(1068,4185192351450550822),(1069,1750498381620848652),(1072,203637),(1073,213789),(1076,4087236378506265),(1077,4367909821395862690),(1079,1985390081178635332),(1080,6838365632402564),(1081,4439367835569164935),(1082,211839),(1083,15971963998916),(1084,33737496747),(1085,38545961039),(1086,33469329055),(1090,115284),(1091,4602343361617167522),(1094,20493046666767),(1103,2697482933075846384132),(1120,32124522121),(1121,34291184335),(1122,59093200),(1134,34156414529),(1135,16930138055839),(1136,8742729321386152),(1137,16240656586797),(1138,16240926607500),(1142,10703685445507112),(1150,121388),(1151,31721605260),(1153,23123008137),(1156,28664757762586),(1157,13766481484425),(1158,8949636802314815),(1164,19661164658202),(1165,33480855193),(1167,2273100447004601445543),(1169,54625950),(1170,4602343773656676002),(1175,1608671275040430874465348),(1176,3428585057472503337),(1177,45172365),(1178,850138490156362775065),(1179,30659676804),(1182,51190404),(1183,11842745355919),(1184,66953411),(1185,54105771),(1186,8989020462875810),(1188,13480445114424),(1189,44911245),(1190,28494080651),(1191,1750498385116020253),(1192,6415673073930374),(1193,66940575),(1194,8988883288425634),(1195,33476150434),(1196,17553176739999),(1197,12185801661065),(1198,34156364334),(1199,31853726349),(1200,125091),(1201,3176379217596145193),(1202,2272956331818542517910),(1203,1206513735508808806535335),(1205,59088544),(1206,19662099986958),(1209,13148413566601),(1212,61180553),(1213,9291426235685385),(1215,6768205732806190),(1216,3910831337905670),(1225,3912969836582952),(1237,17488084303969),(1239,109229),(1241,8951425934359621),(1243,65389251),(1245,17488218487892),(1249,3537026258733922351),(1260,17549017048223),(1273,16240656597037),(1278,2995146723179033),(1284,6204153852401709),(1295,1626381703966952278029),(1299,25953136288),(1300,31184736931),(1301,25009615885),(1303,2996169743511343652),(1304,12081677),(1305,12806291751487),(1306,16798200715432),(1309,2254039801739206746124),(1313,13286518887561),(1314,1750498316396543517),(1322,11016497345166),(1329,17205419656858),(1335,4474127646628019743),(1339,8597097688388144),(1343,65383074),(1347,2995696884267545),(1348,47270111817),(1349,34290890399),(1364,6415121025106489),(1373,17144231342281),(1374,34290919640),(1375,33484826825),(1376,4295741645883209773),(1379,4403685647635739148),(1397,14595412521561),(1404,8741145934869076),(1427,8600948530538508),(1429,34288004767),(1435,8600953362370608),(1461,4582072343223623208),(1462,34284585113),(1466,16035439791781),(1467,4530145099213014178),(1468,33484820633),(1469,2198339071678865235494),(1470,14871242822297),(1472,32795876009),(1473,57767597),(1474,1108699751950153960966),(1475,4185333223974271023),(1476,34274628767),(1478,22858979853),(1479,8948390297358375),(1488,6351137682297994766),(1490,8953903055929390),(1499,49901219),(1500,8777776389260450),(1501,4494186326662677666),(1506,10071468406488602),(1522,4583551737476186152),(1533,5660817893910927901),(1534,31725287090),(1535,402001789234147294722585),(1536,13449173369910831),(1538,4583551319515628095),(1539,120987),(1541,164637),(1542,4087235848452633),(1543,4087235841634838),(1544,9293627405898246),(1548,8777020206580898),(1549,8777705787065506),(1550,23801450149),(1551,27295045803),(1552,4257390680292219404),(1554,11979542804607061),(1556,31854777999),(1558,66942647),(1559,31319215759),(1560,4265291904989721),(1561,127665),(1562,65372832),(1563,4602273061315110050),(1565,3912961640909321),(1566,25146769038),(1567,17281662946454),(1568,65651373),(1569,14311925769224),(1570,59078317),(1571,27967701662),(1572,31455795371),(1573,127720),(1574,2291247343342467604),(1575,4256187252598905352),(1576,10071464107324430),(1577,7893819194637855),(1579,19679414073878),(1580,7611458537465989),(1587,10492439491008010),(1592,25682068111),(1599,8177095811617433),(1602,17072526500425),(1605,23380215507529),(1613,26222853729),(1625,66945695),(1633,51199119),(1636,8777569684511394),(1637,17140997254809),(1641,4087236386372121),(1644,65367705),(1645,3807240723739467801),(1648,15691170269833),(1653,8989158574228642),(1654,12004201134830612),(1656,29980456631),(1659,8776878598490248),(1660,1750392832666121228),(1662,33474843331),(1664,15348108695597),(1667,31320527015),(1670,65389243),(1674,4403689498477889548),(1676,3176526907431739439),(1677,1097399799597468485443113),(1679,17552508808857),(1681,8105693584379526),(1683,8315216172442157),(1685,8319617181244068),(1686,33481125529),(1693,4185333083704415268),(1695,32125833383),(1711,114241),(1713,8953903055929372),(1714,8315629294608429),(1716,50680480),(1718,17137098116232),(1720,7330053753970733),(1721,600790978725648272820088982),(1725,4256331288622159372),(1727,15691842407049),(1731,13424099674761),(1733,32808217284),(1735,30098125340),(1741,127724),(1744,13483662929933),(1747,16244139915320),(1753,25953123993),(1755,2198916836179791387780),(1757,34289608379),(1761,109243),(1763,65389264),(1765,34284602015),(1770,59081369),(1782,31858451115),(1785,66974433),(1788,25009673871),(1796,10387031881980974),(1798,2003333144297623055),(1800,65389269),(1802,7984500744212),(1815,30654171797),(1816,4294123577359228424),(1819,65389216),(1820,65392839),(1822,20493313791503),(1824,6802425052682781),(1826,174879),(1831,34290107067),(1832,7434091262669337),(1835,34290893499),(1842,174873),(1843,2092913038010362900),(1847,215893),(1850,32126883466),(1852,16383070510219),(1854,65383081),(1861,13081841052814),(1862,8811377389573274),(1865,34288008379),(1866,25146769567),(1867,3500503231391666820),(1879,1626309085565074810892),(1889,23666966573),(1900,8319617181243044),(1913,16241461893165),(1921,13237654550507049),(1953,8530729332986023),(1954,8317831816968240),(1958,65395429),(1961,65398935),(1994,3175747273422289433),(1999,1533514919330460182),(2000,16240655538221),(2001,59078261),(2006,11704364718605),(2007,33733826186),(2010,17141265645652),(2012,32810025081),(2017,17058161252877),(2023,33479295647),(2029,5992344015088137),(2030,6591801360153660),(2037,17484864389192),(2040,1750639124755791386),(2045,4088820295307788),(2049,34276474018),(2058,31328406153),(2059,32126884011),(2075,8315423142515844),(2080,30914203279),(2083,31058927306),(2105,4401717386933198893),(2106,50684557),(2108,65383108),(2109,8316592448919611),(2124,8175853869495859),(2125,12117891959944),(2134,47270113359),(2142,31452124815),(2145,37558921),(2149,45656347156),(2150,4257602202076471341),(2161,7331837231013948),(2169,9998206727893516),(2171,10280714513697284),(2174,12806293366930),(2175,17548607307414),(2176,7894104281219645),(2178,32811104443),(2179,19662106279450),(2180,16383207117454),(2181,10351428197436934),(2182,11687544483514380),(2183,181021),(2184,8600684415003336),(2185,174877),(2186,13833189533832),(2188,59091616),(2189,37031556),(2190,59091477),(2192,65400009),(2193,203625),(2194,65376951),(2195,17486887361703),(2196,211743),(2197,10351220562611727),(2201,22984404278854),(2204,1913118077396995599),(2205,896201130673089572912),(2206,23128775306),(2207,34281456802),(2208,26486067365),(2210,66972910),(2211,181023),(2212,66972879),(2213,59091664),(2214,8988677133927586),(2215,17556951106722),(2216,5522757997423781415),(2217,151333),(2218,199467),(2223,25579378755641),(2224,52529829),(2226,2236207379969595496098),(2227,4402421487757457456),(2228,199463),(2229,31327619716),(2230,44857597513),(2232,66972862),(2233,34291154103),(2237,25550483114),(2238,128213),(2239,65661153),(2241,33065617046),(2242,66968766),(2243,66971873),(2244,6096593885356074),(2245,2995145783654937),(2246,1533514919464677910),(2247,109204),(2248,32125832838),(2249,9893138809500692),(2250,9998692604721684),(2253,4293623424367744527),(2254,22965345094670),(2255,8989294401258658),(2256,33193800340),(2257,9857679023157780),(2258,64075963),(2259,64078523),(2260,16243745968780),(2261,8777913827689634),(2262,215833),(2263,1750392832129249814),(2264,215863),(2265,5174288396266005526),(2266,64075931),(2268,64083676),(2269,4494185913276007586),(2272,566865534806481813436712090),(2274,33616415452),(2275,65653468),(2276,29712021170),(2277,2995695673160214),(2278,30256766624),(2279,59093152),(2280,1803695023932328452),(2281,59095241),(2282,8989020060222626),(2283,7444104398663094806),(2284,30256742041),(2285,211767),(2286,23122482313),(2289,66944183),(2290,2093088959872381460),(2291,65399961),(2292,65657045),(2293,59089056),(2294,31998186126),(2295,5588936221332884502),(2296,17143955555490),(2297,65384631),(2299,8314938057848870),(2300,9857472864203286),(2301,66974361),(2302,17074032578728),(2303,33484826777),(2304,11263473901919785),(2305,33476936866),(2307,10913279717174822),(2308,5766898775356103197),(2309,19532855917076),(2310,23123008132),(2311,59063961),(2312,11757088458445326),(2313,4602484099642393762),(2315,31595798214),(2316,33618519735),(2318,458919543002286356446746),(2319,31847160452),(2320,34290103967),(2321,2254563516436630747660),(2323,30256763552),(2324,65398953),(2325,12528158519831),(2328,9859950664497689),(2329,61978811),(2330,10104240880494604),(2331,59085472),(2332,38401764895),(2333,8989294794986146),(2334,13041439252),(2335,26749511816),(2336,34291184366),(2337,66974446),(2339,17556679805061),(2340,33484788377),(2342,127657),(2343,41492101),(2345,2995146320525849),(2346,7444245549811277338),(2347,17556680574114),(2348,31998186697),(2349,31862131332),(2350,2092772303757412364),(2352,19662099986966),(2353,8738252460667415),(2356,25953136276),(2359,17144362927266),(2362,7331829841433148),(2363,17556945863842),(2364,2898338867443280927258),(2365,47270111824),(2366,50691241),(2368,22588495497),(2369,4602484650471949474),(2370,4584398361429312040),(2372,159513),(2374,31452124813),(2379,17557071953058),(2380,4602378543027544226),(2381,65372862),(2382,33470901919),(2385,83604),(2386,32123213450),(2387,13288005785759),(2388,13766487773828),(2389,15421656855129),(2390,25953136304),(2392,31452124805),(2393,33484292791),(2394,72237),(2395,65389239),(2396,13764332950150),(2398,34276210352),(2399,10104591994860564),(2400,34276204703),(2401,9857680237408788),(2402,65399015),(2403,29712807607),(2405,34139075191),(2407,31846634628),(2408,8736602387934743),(2409,30657317525),(2410,33317476877),(2411,23667758244),(2412,4583130069123508305),(2413,8988263876497584),(2414,12117487982637),(2415,34276208304),(2416,16240626391589),(2418,23667755148),(2419,3175535755409776159),(2420,125101),(2421,19662099986969),(2423,25550480538),(2424,65648813),(2425,37033097),(2426,185097),(2427,970295055908100901892),(2428,2165429058339360262),(2429,8947292136814616),(2430,23380216818244),(2431,10317281478887464),(2432,23127422988),(2433,8986266843046050),(2434,27686410886),(2435,8319347952026786),(2436,20412903437),(2438,29712021162),(2439,16655124866103),(2440,4512130080474487458),(2441,61950613),(2442,16248989376655),(2443,44898948),(2444,37558916),(2445,8988400770710690),(2446,2994940296313369),(2447,66967772),(2448,28664082475020),(2449,17552105897122),(2450,3068228997557279244),(2453,16860072462989),(2454,11698578946090),(2455,9636994643980),(2456,17554119163042),(2457,50691245),(2459,4583130072620763672),(2462,17556679805063),(2463,11565310743172),(2464,8316591367289901),(2465,51206285),(2466,6203733590430247),(2467,16800081865892),(2468,2995324287117447692),(2469,50682528),(2470,8174891000975405),(2471,8174891812573229),(2472,117445),(2473,28103232137),(2474,8178469260583081),(2476,31856088719),(2477,14321487269511),(2481,32122162831),(2483,14178786255400),(2484,7009610039469812233),(2485,4583551327031819807),(2486,2994939759442457),(2487,8777776390046882),(2488,32126883471),(2489,17486879217319),(2490,7825802244214951),(2493,55677125),(2494,10351839440555526),(2496,34156429340),(2498,20218434833935),(2500,10351222039006729),(2501,24471752335),(2505,32122162822),(2506,10351839440555529),(2507,17484862279720),(2508,17557085608657),(2509,8952246238990364),(2512,6415673073933960),(2514,3826102565609973824),(2517,7892861297381404),(2518,114349),(2519,31316856454),(2521,24471752329),(2522,30914203273),(2524,8988945692585118),(2527,10313974195424260),(2529,31317904009),(2530,22859012653),(2531,15348108646925),(2532,15691170269837),(2533,16034767653517),(2534,25009673869),(2535,8425038898352776),(2536,16172206606980),(2538,3356741605425482884),(2539,31049471626),(2540,11567326368388),(2542,33603536538),(2543,62215821),(2544,7297070828166278),(2545,4265295268322889),(2546,66959533),(2548,23667757708),(2549,14680279575993882),(2550,34291178679),(2553,59091663),(2554,31865278661),(2555,22994557572),(2558,22455852682),(2559,8808967500543115),(2561,19524396268058),(2563,11300513693053964),(2566,16317309628629),(2568,19525067356698),(2569,49903267),(2571,34284600480),(2572,59091604),(2574,5916083403532569668),(2575,4041639283470139961),(2577,8811378325157022),(2578,19524262050330),(2580,13217241003549),(2581,8417395577495113),(2582,13833189533831),(2583,25809954880),(2584,4185544539601449621),(2586,2143431396337603644548),(2587,34290916539),(2588,8738247345995295),(2589,65383095),(2590,16449637537418),(2591,34290130107),(2595,30914203275),(2596,66974415),(2597,25952075935),(2598,10033602097852948),(2599,17548610459295),(2600,8178604278108836),(2601,31455794831),(2602,16386830994574),(2603,9714395154229764),(2604,27686410889),(2610,3537025986808805417),(2611,16317833628297),(2612,26887657097),(2614,31316856463),(2615,34273317031),(2616,127661),(2618,600638190021158911517),(2622,130773)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33671,get4 s33671 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33671 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc298166044e3b609991d1ebd422250837e2a187ae57e91ea47992a656a959e38e876e56f86de615a28a92b8cc62408abe416906e4318fc6590a402559585750895be1b7828247991ea57e89420df8c8a31e8c8257a8d2624f98439748ebd38ecda650891e647aa52d1ebd4221eb86fa1db877238e933719394b138ed422613933263a98aa0a086de21f90d24318cea3eea5d238e533350881fa615a31a8d7a29232293324cd890294c47af4a9984261b87ae1ed87a2857586f508984e369a30a3228186615930e94b585750881fa8c6a35e2429941613d94e404991d610cdbe0a497ca5318c8a061982f36fa52d3e3c2263e358278c59761605c7b61e89f99604df921e99fa9601ca868fc9cca1b1444f02f844d5fcc7021bf98a95f7defa7ef89467f446b31ac8e095f4dec28cda0cd5f2c76e749431b0c69ec15ecca42310579f7a59f1214e9f091b5c76e0a486d55e5cb360cd579386b977b868889e8695267603a7b917ec32e0c9824a49985f95d7dfa61ed9f955c2d70a56943631f783615cdcd8a2f68bea675a33e90c573332281855c2c64a55856e30cc8026012832617ac1ee17a56d7a1b8c8a0618dbe3508d163098d1a292a7ba49256d376c81b95a1c64a1ee56537618ebd592d6e25c5973a1c0878e1dd9726192836e6f3a6ea8254fd320e8fd138ee4123af41b338e81b136ee28a8ea845e36e56470c489593bee8063be8c61590ca8a3ca961e3af815e9f4561f0a086de0ac486b1db8869584d8160a955f31b98ebd574c30291348eb36c8a9223a427309c9911561c3aa81255772848d166cd989695190228f88caa12d5573071a22955bc34e8d4955f98b84fd556c2f2a255557275929d554e08e34955374a8874b006a2350b3cd321d282cd54ac2760a09735537c4d605f543f2988a661b25423345902292153cb2908a6237653b304f817600680824a853971d687c1039c0e693c5363193a41109cc27263c410304084214cfce265d752ff23f81854b4c3061f152cb07d871a93052b32689d151a8e3562908a4682397721a88b254a3e35689052630c19869256c95a87f48eb0a48ab623a51f36208ebd473c2f64aca3b1450d142473a04e1329dc5473c4c21319e65450de8e81784be87750cb4a186b518bc62e18c92c9234e2c2234403700980362848a0a04450bf0eda09142cdd6e7cd84a27c6509b5dc81d1424e0fa14e9ed1421c5a63af50735dc9835358cd629424fdb3f68e2a38998dd3f6d8da38898d5169c5a68429842124a0393f5d7ca5f14d6338a8e225fa46ab61b86a9336ce063368d611fdc5222ca87f53f4c0b22e1a5ed3eae12614c9ebd3e9dd6671282367874fa336c86d13a3c0663a34f832c383a13dde162789849a8344f7335a8fd13dbdcbe84986f681a4f577149e6e1bd9ddd3d4c49a83588a28344f4f1b897a912dc7da1f788ee061449f3db8f4e127848212da00d127e0221279ff13d3cf6e97084c28664bcb2f28ebd3d2cf4a3d39e1e12d9e513d3c4ca12ca1553d2e14a79184ba86b480304f880211cc4723774f2f9b597265ce872e5d94f2b0a0a8493c0cdb243c4eab23b89ae30f88f13a8e5620d94e9b07d8c7e40787c289498ad3a5ca826454e873208d253a0cdae9784e7f42a90f23774e7b3318b923334d072a58daa3418dd9115cc1a1154e7797d953d39cc02601281ee9514e578a392d9392d94a5a68c7e56f4e3f1b899a538ecede380ca9e9f54de32449025364cd169624d738398cee79c848684a4cef12c84827854c332f888452f3ca6282388452f2daca2f28bce1219af52f3cbca84884b27834bcb12d84ba1229df92dac52281a4b6755a8e1e5594b4f24c9d192bbca123da9772937a3fd27fe8de27f4aeb195926117eda4e17e4ad74bc8d8925aca9625a49a70858266264863d17ec5fa26984c650f49a776b849677b499b2e58c0924fe806245e21e85648e73879671226ce1e5a5487738796111ffd4ca1fbce1e53447b31ec90b27d847b31ec9fae0eb9f511ecc3b60f29f491eac1b68e7478719ba6d91cfdfa672183f67f147330a486cd1bac6ea5de977e1cb978d1bac6ea1cd87265e846eb5e487425ec405f5b5805e5de4213084a8591acca6238088fd1a8c5c233945138a785111a2cc0263f45fb693a022837849278c45efa0387b916fd4de5ca86fe5cf429b11b8c3e624829a29b45ab1e5989114bd4664bf852e1c9873e5cc452f1cc9721112c44a554852d169d84212884c67fe45778438d6a841452f198864a56a45132828d4255d44fb6c59c5e245445b1db93b1114c0be239844f05281a5112c44a5569552559444b112979619797c5112c64e554979d111cb3a0f9a1ed0dfd5f295589c627495f90dddcfe72f869a739436b33a90d101cc07272a43631f681866618c8a23f433b0b59ed10cdc0b62e185225c243232e7864101cc07282b431f14e854a82d431b81d855685c42df13e81cf96e8ebd06ec4fe3db8ebd039cf8a3ed407773683ce85a40730f99fe9) (ReplayFast.packedGroup 6 0x53294420a0864a09f46a31e3a49aa388a128f99896683859e51294b652580ee4b146171648ebd13fc4fe1ab926503bd47215a949502ecbd297a80ed005c5be02e8016686a56e6e3891e4ef939e4e893ae4a282821b78da2380a8e29268fba3af92124e4401702ea56e16f8016185468b1a890121a294bd1a8c9d22a194a249a9499005cfe2a38a49a57c80161a8461795b8fe218547172fe90ed1a8d4a25439429185d4b61a294f909ec1ca2a1827a05a82a63b2a35a7378fce4b286c509ed82a1a2987102ec5be02e8616389861609e95ba368870a56e8282a38958aa088ec23e2a4f2566461709e95c257f82821b78d161858d4a55f95e2244a8e267c816a56446171b782822a195ae1bf82afa38a452564956a4c3827f05a861509ec27a389827a09f82260ab86de1b9a8e261142af35289d20728a86250878e345a8e28f9a4523d8957e263824a364a3063628bea0ab828221f894e43193664168b262af890290ba47a24f99790abe47a64f427f1c889d22a186e609f8282404894e1f887e624f99060ab990d09fc1ca22e98ed09ec27a09f8d4a0728a861e38d16a38a45255fa20209293363b29cde05aa19664e97ce0a0870a198861715c85ed0abcbfa28290ed09fc78e345a8e2914a202092827e639979a1c2887e19885723fc427f3f390121c5a35a47b97a909ed9520a086de40490d26488cea3528ec502ec5be1a880ba38991de47889421e38d16a38a4525628d1a07495621b98c4e15ca35655f95da9bd87e6167a16102ec5be4c286a1005c9d20728aa22a1892a39181fa3f3864e34e87161a298063ab8eb20e789821f38b4a1faa3b643a90c6184a3de18582ae9058cd602e8b8e09f827a37f80162bd8c6a203530b0a48db21e38d16a38887a91481d2346a7ba0928c4e38986e6072816a0a98eca8d69cde3f3a1964c2977664051ef3ef921122ec1fa3f3864e601a35e3ac88a299046a30a48db2250878e345a8e221ea45234681d29ee824a31386e61a891ee8d5816a55fa6f699b817e79746a31e3a8e2345a45209286e60748c4e3118d1a3098a8607289d24cc93622af890205a88ba0a98eca8d68fce4c686a2643536307286e641690c64cdc16a0a953334df99228d5868a55f99814c4c71e1c298b53b1d57e9148ec54c3c64e1929569190cf961904c532058c514b2c7e6641479b4fe879a09d8a860ab8eca8d689d23c287a28d1528b1c5870a5264d0336c8d01499c34e5c0925761285dd3e5c9be2c68f95438d4b6318941d3b1d95257f99823b197e908ac22a43882969ff524b676a195473cd3a2a8814240ec20606b4fcf2748fcd1a2c1fa193a39516fc5be1e3868a0858d5a8c1903a2819a3e4738f625b6988e479cda63828a929418c968e2503b16f868a1da8d5a5088a86369951a53382821afa29250694925418882242a4391a2c68a508919a46888551a2d4221e3868a479903a2718da636e8776492930e4c4a52d492cda6384836294b8c8a49592ea522936936eca6a36983629f28c5e3468a42499a29a36e521315c9685479cebe1a286e61e3816a0c3a601392c2763188e3b4848edd29acd0a6dd468b16f94221a2903a4798c5e29a91eaa378e3a1b794cd38ed42238e949253382822a194b25118e4a0dba27617b88a682c51eb317834e16491e929acc5e1588a6a0d391eb96ba5ca695813e05d8b0600683a204051e71dba82641bd82e417d7328c2503b5089519245d03a312468b16f94222a18ebe1b9951a2718fc238e8916417828296a99f217b89021b98e4a244893e53d868a541505f50894cd392d4b2192944538ed7f263a870e62e4a6b524856e5114917524856a51b47af07898b116fd42224591e647a85be35687ae3698a923d8a38e941491727485be1eb94221e38a862458e3a2a4a3c657486fa29aa63a5cf926a5d34a6b1eb942225086de8c3973e33a8a6a7228e4938ed85a16f4a6b92992ca62e49174a985bf1eb942216f91ea479885516fc7ae29a8e3a508a4c616f891698e905d38eca6a1eb942238e972a62a92ca3b78bd68c38cea31f4e3b1939f466064a6b5088a6a52c81fa193a31a5334a6b23a87ad245d4221b798ea193895d1ebd4224ee8a6a1eb9422250837e2458e39417d72a7cf973d38ed4220d88e3a5caa8724fe4e3b508a316193981a4958cea41881d129ad4221e38a6a38e93b929acd5a1dc8e0e29a83124174e3b5089336508878e1eb96466138562250837e2a1986e1be8e3a63a82821b7894e89d88a217b4e3b07289420df81fa606a5868c68cea8d698ba9748fbe4d88ebd1ebd4222a187ae38e95fa55382764928d5a567a29257a906e220a439492d42238e87ae55395fa250837e56aa5a21c4902641bd1e647a890a24495ea98195dd38ec7ae50889420df8e3a245cd5a616906e8b886fa4fe973e8a4887e245975541bd94e929976138ec7ae5088e3a41b85be4fe972a193933141bc7ae508836241b86fa4fe92565ca864e6068cea34681d24a2924941bc78e)) (q (ReplayFast.packedGroup 6 0x19a86be2579499314c9b20618da62a492a69f685ba3208c7a3258dd233a90d246d8d25309cc5226189ee1638cda57c80ee00594d25258c264ef4cdb26189ee163a5d233a94d24ef86de6694987261988a33649872618a069078c524628db22a4988a26c836257c81aa2158dde0ca832e48e8cb268c4c53907941d261d88a09e88eb57c8db22a4878e21e8dde0c085ba32c9f9509ed88a3af8a921e3827a23a830216ea82e42987aa2618aaa26c8ca64329d8509ecc5262295f23af89ee3f8a6f605f816a09ea66e7974cdb3af80ee15a93fe4518c6b1db906d314c9ee1634c271c0866a5ff49ef25889ed2b2ce3a4384a8f8b286cd27bc9ee2a380169f98aca2408c2619a8d2a9748ebe57ca61291193ad309c9ee2a3a3a634a9b86234a372888a5d26248c5605f908513ecd2a13e4bf712d9b6d2e8cba2336444b1e384491b5cdbe1b5444701884451b1ca861b14beb026a2d5221c91a2214be738a8015028cd660284b8f3208c7a32281862c94b4b9218c7a320a89206197712bdcb7634b4ad70529485292c3ce3a448df2ab88dd259c47a720464f4c498090b6c3c69b4413304c82d9051ca6605142a78229eca155a19108ac8c61559c1906cce22005c1b2005858d07ac2068d98c6106cc64e3f89b8606c80a252c94f65338a8a258a8324ee81c6279a89a8ca41b3005858e25982a619389ee258906624c8a922aa80a21e381b21b795f234aa8323d881ea2929b164e0995616d822a88241b325982a6258864e028878ea0c81c6292976a2a2960206c98dd292cd2a6c5a83207a8a9228c95d292d49670a992a6028952108ae4b636c822a31442a7193a23a259864e9f98fe2028950652494f62a28c6e8b6900e43182a68ca816a23694cd259d35e57c48cb0a48dbe1db94c6232a64521fc88225947eb36f876e531906d039c282039a411193c0a219387ea38995211fac016028858e1938d2a9748ebe6e1998e653870a368887e3f6477f356a28a3698d224aaa4328a647136e1858d193c016a3e858d0abd06232c928109cc7da1f792fd092e1b283e854a7b440a300582ae02841b31c68f09028c0a209c89f68f9871206c8a7e83c87d639881c61e3a8e292687ea09286e63c88e26193471306c8e4e53f8e2649641b325887121e3830a73e9b861fa81b29b5877e7ea471383c87d649392ad09cc016028878e345a8e2926824a09c8d4a8f999b255f879a5b889c254a8a8aa088ec2431a25241687122928abe389a5b1292d75a57b81226514713345a892061973509cc78ea38a49a09287121fa933e09da8223b0a25231882711facd425b5a7711c4c6e65d699125f687121fa49d31c4a8e9259c90690848bb34788b906cc1b25c248bb7a988b923cd77291440a300580a20abdc2216340a300580a23899f6a163918e4ab423b7b4855686c40a3005823a16389620288e4e83c87d60ab40a339380a265448bb34788b908ec016198823922ec1e62598ad63d6423b545998a545823a20395f508eca8a5458239198c8ca198464b05a961290442af39881c634489f629fa3e619282821b7a32a3b2a35a19386fe0ab89de961464f3448a9627d931660d464b3448a9627d933a60d423b4dc937621e8d16926991a34681d25f88c4e192a35655f997d028ca8a39881c68ca90c63ee8eca8d68ec28ed86de83c80a234489f657fa3e6648a5861bf864e90387ba08e83be2fd97e9198cdb20a4a7ba2ad8a960a48932398a0f20288d1227d8d02882a4b6308a81a8d58be62c9464b2448dd516fc8f206141b319386625e64017274864a005878e16e891e29288ba16f941a52494ce5418da206c4a4b192878e274801616e8a9262295f23af817e96a8a4921fc87e5fd4a9f2a19249274c64a2a7a41e005864a3f893ba27480162a194f649a94cd2a7c64a907864a005988a3afa5aa4ee864a62295f207282a63b29cde7d18c7d063c6de2a1892a25c818e3b08f29292cdb23778cb278887b6791498331798821648dad25cca9e92a494f292a369250c91a221955124fd25617848bb09d82825cf487f3e48ed23ca47e31f9a161192c5be389801654645bf16f8016548457328396f9005c7e21e380162848f6a345a8e2625a49a19240171f899b215c878e005a49aa38824a3928e2652b4017005887e1f885729269abe2848e26592487f20387e115cc5be00587e22038a121e38d16a3898969268d928f98bfa4868572192db8e2a4891e32a8cb68dc818617e907115cc78e926a8e209286e68f9857209da8063b090c6894905a3189922544990515cc78e926a8e209286e68f997665d4972e5b9864a15c891289d480f36c8d168f398963098bea40881d22928c4e32aa7ba12da3551facc623e692111f8c0161e389720c2878ea38a49a09298661b9975d1e6cd16a3885b6346946909fc1ca1e6401716f827e00546a31319d8d09fca861a88a128f9878e1f8a49aa38824a907827d1f8d8963458db20a49022074a7ba32a84b6289427f4a28e261b994ae) (ReplayFast.packedGroup 6 0x580ee3888ebe09f995238e81210c2c27e03b81ea08b878e02882be0c2801619a94661dd9fa909fc1ea028827e1c440a32f9844a028810207a801619a80ee5bf925249397161b98e225d9985a1df973a16387020da444b028810207a801619a80ee38a8ebe5c597261b984ce1c39b86163836b0728649039e14a12aa031028c10207a801619a80ee0288e2a3888ebe039887a4a9844a3f640e70408ebe0058e2a03b836a03944cf0408ebe0058e2a03b862218484ce1c098e5184c1ea005866a03ba4123ed8fba3efa3b6431a35a1848f2a639461336981ea00589ea19a8d3607ea462961861216381c61688a963488d2a2b8896a8dc87d61fe80261aa46230408ebe0058e2238a81ea19a80ee112c64e22c99510dac10207a80ee0289b8616381ca3f08fda0408ebe1b980163888e2a07a866a03b99221c38649040cbe607a810209f8449040c1023d8836a03b80164938e225d981b33468da606c45fb7f3853e7df436b2f9810221e92a607a80ee0058e22974995233a8d2a1b78282434858d06ccb8e9f641030058e2a07a810206c82821b780ee17e99223178a32974836a16345fb07a8102404844b4d7858d040c1ea005866a03b8e2a388844a369a2fa163827e9748cea60698e60409725112c0163888e2a07a866a03b9952648a5d25c18cea2a58387606858d0d6c3127d941eb2f9801638885fa07a86de11280ee0d6876a532435b17e81ea1b7835a03b838607a85fa1b9835a157cdba3af41eb07a85fa3568da611282169f68f628c18d1a2e3427b847a1ba14da0ad07ac62211280ee629896200594ae1638d361948c6209e81ea2738a863b7855e1ee85a22f592663af46230d680ee50543874cb932a1e38776801435b0058e220d640f70d38c5e164850a96b813e0d380f6188838618e85dd0d6cbe60d6428f0a382ed169c37a3c78c71133c6fe1c398b50d6c5fa133835a4a985a517be65e79945a703b80e71ee86e6005816a52394ae53287ea19482820398a1e17b435b17e876e3e380ee13387ba1128016199835a52b865223a435b1db8dbe3e3847a38389921e380ee21a820e1eba41a005835a19481010d6c76e36f8e0e3538292531847a5f2a89e3268b8e0d685a5199c76e3e380ee005866611e878e16787ba23ae14e1fad48e1c394ad1eec56a52344cf2f984cd03dc34e03da135133c4ce4a985f90cee19e0ce9fa51afe7c63faa2d9133c6be11280ee17e94ae3af80ee31791ea258a5d2a37948e03b84ce1b794c9133c0ee133870e33a8a8a00586521ee8fba4318bd65329442163961e0db89ce25288aa82c460b0db86091f8cd2607446bf0a487ea17ec0ee5474103648930631a40f704080f5157d48e133c56e510444b0058e222f980ee57f80ee133954a3698276112958a17e959a356985a9f6856a1c6a29256e8c66579843e15744cf0058e2203b86be2f984ce1f880ee5698016a0f80ee56e959a1bf88b39048fba4318f29133c0ee2f984cd1f8c44a3af46bf2f992a657f45fb11280ee56295a6566954a1b9856a09e444b0058e2200585fa1af87e238a8da603b91de47895ba112a7da3208c7a349a5d1112c6de03b878e0af830a00580a25698c623b68ede15890c659084491f8c0ee0058e2a57f46bf2f985fa03b82be36e95fd17ec0ee0058e2a57f954a17e80ee0058e2a56e86de4a995a634da83e5668c5e36991de028a3d29748d1a0df8cea3428b8e1af8cbe2ee8d7e43390da4318fc6590a40255846bf1e385920c4844917ec01638a80ee55284cf57f878e591444b1129fa503bc01638880ed063c91e16e40ef03b84ce0af8a922aa818e369a8461af8d5a9f684ce0af878e16e8da62a485f91afc4ce0af878e16e890227b858e2a48fe226ca7ca3af95f209d86be3be94a51afca8609da80605a88823b08ece894900231888b21f994a1063c9ee1638016273892a03b84ce09d82be2a4878e46991ae5348fe21b7a4a616e94fa4ef89022478a065428882202818e2a787e636781c61af8eea03688423f98ffa2f5925d1afcaa60af801696590e240e94b517ee7323208c7a17e427b005865227440ef36c84ce0af8a9227b80161e3827a16386be6168fe262285ba37794fa9bd95f203b8cb21f846bf19494b64569152215427b27b858e09e985a3f8988a9bd94fa57c929109ec27a2818db213382760af8a922aa988a4628dde3af817e2478c9632c8aca061a28a8c2885626790ca0c9a5b909ec78e13382be0c08db22a4a39e2b48dde264988a9cc827a03b88e9133c1b2133468b3498eba37444cf30989863698a922aa84ce907a846281918a1a28d5a0858f628c191e51a2c4ce907878e9dc8d562818da62a48aaaa11918a1dd8e1231e8c9617ecc9e3298dd29f28d2651485f9133c6be13382821b789ee163878e31444cf1af86de27b858e2a180162738fe21a289b23f88da62a4939a4ea93ae9f28ebe1f98906984856a10fa21a92e900633a8f363748c4613346bf27b858e36980164e89406))) (q (q (ReplayFast.packedGroup 6 0x3028fe29c048e759d88e659e4d2f58e8cdb9d5963d298c79201e8b922ff8cda0cb9126298a701336c1ba1408402025a6323364c7315b8bfe31c8da63778a9228c4d2306e8c365b44d1f22a9ddd15bd3da4f3856e4f14d134e59a5a0c14be70258be605d81362b34cdb2b393cd330d676388967931cd3ee4fc8e224f64c6352184310f6c3da0ea83c281343db7fa83da82b4c533f6974930ee0aa227a0a5309c47a6244bf330d9a7ea23a55a11d4be71378d992f2cc8e2498a023da4bb740c83812accc8a0618c8231e8ab22e3a3aa8cf893a4b34b8b06aa4429b84b6b2ea85ad2b3cace7af850e7ab4acf1458b692b2c4262eaa8a12a3d7be5ed97c69f197b91d9c08a9ec46b322a88a685886b2859466791f8305028c5564f3407b1998cbe331a16e028807a788876622a885285847678b086f322aa16101ec66685286f232f8cc685ba17202892969e58bea833847a8588b42074828a17685d2425909e7cba1468aa8e9e01e9c7a1d99ec28619cd9298ca9298346f319980a232f8c028b0a162100a0761069cda0e9a17285b8a3a049c0964a5817e05da0ce11e81261bc4a3b22a9e21261d3564df934e3889379169cb8a16946671998cbd1eec14a1ee495f79b852677748d326389922ed910d21ac14a9fe40c3030810e09387c91edc8621b98272045811e1f280ca030825a0bf8926a2a88fe29590e68d58999199c0a226186661068cc6022a7862d888621b9a75a04580ca0309b36218811e30287b6281899a28e9a1e2b3825200347b724988fe2908a6237747af1eba0b61489ee9199c6661ed885233147b72a389862b24667028a2c21ed8a8e26187ca2578cc619989262808ac26d393c64f788d20fa886a163466726185022a387b61f08bda199a8da683839a1d380d63d788fd257e2c22d88c0a2e786674f186662574b0b511944a38794412b8e0ba82989467c34ad33a988528a547b72a380a226187b63314a334fb93da38a93e91edc7b62148a311ede2c22a79b4e0fa87b650c4acb2a793c6199c3ea6d3464b9988e0a199a87e1924a8f2ff8a8d2a7dc5274388aa7404a8f0288b6226183263318c022f8a2c26d38a8e2a7891e2a481869834a9f24093ee4fa8d7a29e8e1e2af93f241587963d9996689493d64f4a4724f04a8f26180a2300a2c228cdb4e1ed93d9140c5022f24a1f6279c5127bd7728d589d3365898e2ed499f045811e28490e5261c0a2025a7ee05d81361fa93cd0fcc3f20efa0ad257dcaa252c3ba73b49170faa09123ac8364c9416f7449cee72a816e73948b322c9d0a0faa1a922cc3f20fb9ced21ac7e674047eb3ea851a1459ee9028d1fe16c87ea80680a273683de85247fb0eea0311fac71e1fa43d70f59c9a0fca04d0f5c3da0f59d091fac0a21fa9c9a0faa0311fac0a20f583d273b421b51783d60ea9ca9028d1fe028821a16c9cd91eec2d69fe471f47f85b3020871d086c0a206e91fe04f821a9799d11086c0a206e91fe04f85b211e817601580820269c9a743913e3048b4608645b33af85b202084af72684ae74347af14985327ab47a72e08b8a82b477f2fa833e7409c660c585323bd8f4215e87b673b476b20a87f9028ccbe47f80a2331451f227a161028c0a2147817d15fcb8a704a729147c0b22fa81ba11e81da806a172018913e3bca2d29c2a6fa7b0855285783727e541db11e876a14781da7baa056148857e0188cc244f41db1bd8f0e8b48ef63cf8df20769ea11dae1ea81486f6018a2a644f451f11e851e811a0562d08c121bd89163c3451f11e81ba018913e3bc8ef68b48f421bd851e87083727f3451f1e9851e15e47131c49fe91d9c236a2b40a3028817d1c4e07612ba0b1028c47a02887121d9a0767faa0b282d9eae37c8cc207647672e7839a006871f98b81b91c4c47a06ea8da81d9fea82ca0b637c8ef63d091da8289f660dcc13e0dc40a303684222f8847a2fa81ba04f80a2171c5c6806a046815a0327a8806607680ae3d18e6a03882367c1809205d45c711e871211e83163c18e5e2d481ba1c787663038c4a171a16d1d9c1d204f832e05d802a349471f7ba98767b94713018a1ce868a1622d187b68e845c70c58ef63d08b5201881da8e887b686c40a32fc8bfe2f8847a06e813e0338b0a98281a225f891e028845e4e5817602485de1718cd286fa1c261da041028c32e76c876602887c22c99356488470f42a8db20a6470b1348c363a8470330d86ff135a5191b9c0be04546df8be8ea51acc8528b046a32db84ee6bf466b59a8906599466732286b1171c5c619987021c7969d199d65e1c29679193ca9298f464b30ea8a518ed4820379425188c10a24946134f881924f345c759896921cd96ad133c7e653d444b7569d922519da10dae78a7f2430b791a032124a0f909fdfca1a89f4d07ae05679b8492849412322aa1c9040d43203794d503bcdc22a340a335485c646f40172f981ea02881f609d81020c280163698d5a3af8e0e1be8e3a9304017028827604081ea) (ReplayFast.packedGroup 6 0x679fc1083c0521658ebe01c85063b4820e3298cb65608f1e3c28e12154971e239816a3f6420f014859601c8ebe0838f1e060420f01c85060148596370a6a2083a54a80b801e49ba465083c07201485963af8ed256083b25c78f21014c05208384d2167420f07480520cb85fa0838a8e17ec5fa3288e4917ec0720ec8cb639243b332e8dc24bc8b528fb85fa0eca0522299db917edd0e2299c51014c072141805209ec3260748a8e083cb4a355820b0059431014cd4a01c85060c981d26038b722dd85da09e808a99f80be174820a0458d0a3e880522e3a28a8c298e28d040532838d1634a85060c98d9a26180160148442053894206a820e09898e238ea0f63298ea628e427b01c85060748b762dc8d4a0c9906a17e8ca23299282998827a41cd8e27d945fb17ea30941ac1d23458fa93fccc864264fab366801614dd4e653a8e1e538427b3ea98e214d83ce09e4fab7f183ce7214d4b01c85060c981d22dd8b720c78ca25c38ff23428d1635d8b8e2fbcd9a00594e52dcc1d20c98b722d28d4a005947d2dcc1d23458c512a3db3635843170c39f4101cd4de01ca656074407383a859e0c58bee3198ca23298c7a3228c8201c92824268042009817501cd2829f281d22a58cea2dc807202081760108d2501cc07221b8d560058a8d2fbdb360c58ca23928d610c5e0ea6cd859e11e8bee32e8faa9f281d22a58b720c58e920c78d4a0058e4a5e04fab3148faa3584bef1678cb612d906a41b8bee9f28da68a28a42310a3aa923804205d506f8a28792470506b3d78c51418c862a34500f2ea9a7e403839940ed236408cd96282811d404d182385a765403c02e6169ce9401e18e78f84c68094f9b7289bc53b1c082954460772f9caa73f8606739449783ea1ae125a0312d4cb52741453772f853673f4e4b3928f9a86a83ae8134b5381283b282a4af387aa0b2154a1bd292cd7641a463b18e939923acec6744431701c88ea0c5a1ce8749876740431701c83162d48f063978af2401a1de20d8a49401ce0e0a2a1253f5cfd67265003877a11e1289e653fcd0928244feb4608ca20f74fdb76e83b67994fd30168fd12cecb2e2cea0513f5c49672f4fcf8908aee0474f9b3e68e4930cc79230c4fbb847854686e4af37439d122bc9d0923ae052815a04e72688ea81143df0f7a04e72683f680c43df3ee83de0f89d093f1d7825e38e265e14fbf4bb92e238992dd3eee1aa0f99ced3ede1e2847854a7b84a4f2938a5a4ada7669da80c6045821621788153eac0723a4831d3e6c3ca0eda031358cd623f54c173059ddd3e4e17a927a7a13e3e0829278afa0d943970e583922be801a0d94eaf79b9dde14f9df93a7ce9e3ab8d1e82c4f5f0c78f4338e85fb63885f9370ca3a8768dc279a4f378739e5e128a1153abce9e2a783ce87788aa7994adf82c9dde22aa0a5117cade0e48396117a87e2bea67901cceae01c4f2b87885567b84f233c28f1f1ef827d3c3dee675284c67a84f0b810a1be3bec4c67964ef70e4839600ba7ad36bcc1636b84c687a85567b94e0b382a87e43c4e1374990f23844edb638827d3b4ccc282c4ecf81384968474eaf3ab83b60f39c99292e1ea877a0528489d0e82c8b3a2924ecb2ce83e697f84453b1dcbe71e9c653acdcbe744854a7194eaf8139d0a0eca0ad3a7e1ca74083ce82945fb17e9f6538ece9e38ea0b614da1253a7e112870853e8284e93485891aa2c4e4b82b9fea0f8a091391e716595a7f938ec552151a069383cc123128af22d1a04d380c8fe67b8925370c8a28734daf81585567a84cc377784c67fa4c1779b8556752450714191c92dae04a1319e6128ee1c6229889e79748c76178b9e9da9ee674380ae23193010c7c31e82da06a1529ead0c7ca3a0c7853e7ba4a3b84985567af456f8468496812407b3708a923778db2074856e85b8d7a01e8fe2330a16a333891e0618d222dda2c2211a1622df8baa81d8a3a2da8c1528eca3a85b4c17025929605f8176833847a04d8c1689c9ec1330c07a15b8dc22a48dde36aa16e35e8c9e1e496ee85987d61474b6b85283ca0fda0762da9cd9301cc0624681868d54c2f7b0a07668c80b697c4bcb0ec9cd9298e16a0f2a14926fe14a81d85fe851456f370856e6e38a923778da601e8c2e3f8891e2f2456f3708a623f889be15b9baa04788b24f149bf3708a62333891e2a48dde369807a33089be36b8502025956e05f4daf2a48dad330c1ba47fa6e604fa5e610a49bf3708a623338a923778da62478db201e8c2e3488c8e2ea89be1408be63309661370c1d23458dc137ce7365894dd348b8e264834dc30748d7a01ea70231e8c8a32081863494dbb1d4830536bcdde91989bf0d390f1093c25a09389bd366dac63668e2a38996cd366d6c638896c935ec3260cb81b9355d63a5898e2a58d47071c196b9352d6765988e2a59c4c730d3817d298c07a2e481d23278c722988c7a1e5928234883263494a631e4807a2e481d22988d163524d4f0cb8c364264d4b)) (q (ReplayFast.packedGroup 6 0x9c485fe0a985d207445fb7429c6673b9d122cb80b635d855697c43ef1648ebe0e991420ef836b3af8f0e02d8b3a2e18d7697c8bc601c8dae41f8f0a80ba2d21aba21617f900504cc5a601485923af859a08a83a6141900210481328489d0e79aa1ae02c8d760daa1ea329a1da20e8822608436b14f84ad04cc13216980521648ebe08a90022e1850610483a62cb86062f1907e8b482da9c48316180a6826389f410c5c5fa79142db71484a272f413301485923af859a16983160af822a4008b860e982da84881327b942db01485a614184121648ebe08a900216683a62cb82da02c860697c831e32983ee20e836a13180b9181cd7699785fb128a0f90b6dd0a72f9c660b69ced08ac05208a84161648ebe05f8ed108ac05208a8615134c4d22bc419b04a83120c3822e0af819a4bd422b01485a608a9e6a1668bfe05a8a31169c052147e56a18544d36389fc908ac22a014419b0668e8a39944c708b831112bd47e00593cd107d8e272143ef7b7853a84643c311e85a90efe0321319e450ebe1b2026a19d08ac41e10583a61648cb63288ebe05f8b6a5608c1208a8f0e030c0c202c809a049ceda3c240c372684c671440572b39a31014db36014805632f80c23228c7a320818604940c30308b090d1e16e81da16a8529ec283382db2cb8a49049cd7a1f8405701582da2e4881a32780521c783460498dc10d1cb922068c9e7a242db0158052331886241b80560148cc60308d7a358879241882da022a7869d687b50b6e5e647f428b6e99ba21ba40576cd8055083e62a2d7405701480c2015807a35e81d20838b0a31e99663208362349420f00592763588c7a3a14057015805232f40576cd805203080560838c9e82a8b9235e8792302944244e8b0a981a6cd083db36015a0b60149caa03081d208385da8249f0e08d8b0a4e4a28a41b89ba88a420f82c871261d9fe9015db3601541db8a28d61015c0c2014807a005805650c8b0a51094461f0a5be1d88c8a276942a4fd94265229439049c0c22f99425015c1260158b62030805235e807a0058cc6076850250c87c21f2820e0b58b5e661891a23891c21928b09083c7ae50941db04980569e584de02580c205d81362b39425049c052736a16e01580c20498c9e85984d2025a796137a63268c9425049e17204981c378886b285b409b3048dfa15485a5015c052030820e0159d0e07087c247f81ba04f817e98b81da024a87a177405701480c208381c21f0805203081c206e91fe98b8056026828a05f81da30d9db21d58b09076d1fe02681d90a2dc9a12b9d022d1a1ee3c18e5e312889e3049d063279d11083c1ba47f9cda85281c21f081d285ba01a2d1807a005a62e01880220249f2e08d83463bc8efe0b68f7e851867233786ae98741c3082807901dc0760f083be74240cb81d891672a40c30eb851e17e9caa0229b326cb805281da0b235ea0920fba0ae2d8a78611e80c23598bfa047811626788ba00e8d828d5a02a82e8c0e2cf8c4a42790c28af8cfa3358ae2173a089030c1d201483ae14785fa72aa09281d83ee82b80ca02280c217685d29e1a07682c8d7a6038d2a070a02a8298b42347847a02284de49ea06a0a290968aa911a74b9ead032c05282c80ca0838e7a2068c39032cb620229b326cb80521b9886204781164709f66032824d17ec052147891681d451f0eb805217e851e0f486060f083ba02287ca6f19bca86a8bfa047899e22e8252360858e80a870b7cca1b6251a1a1181dba26e983d202287ca85283ca85a8bfa047899e22e8252360858e80aa2cd147c5fa0eb80521fe851e1c283c20eea1aa140808a0308b629e1a75a1f087ca791a1ae6f18ad67b485221a98306096899a2169b41147c5fa1fe80520eb851e0f083ba86a805202280c29e58b62137a75a1f087ca86b9bc683e850e1a983060968b96266881a2189779147ca6285ba14a1818e7a859881a14747fb01483d117edb360eb80520f485fa1b987fa0f083ba86a808a2d8a786218a75a047811647080ca6f1824e7e947fb0f4870b1b98a626e89ba60228b62218811e04591c203286eb0939f951b9ce7a333881a37045fb01483ae0f485fa1b983c20eea1aa083e796137820e2dc46e717e83d2852860702283ca85a906205d45fb0f48e7a333881a7a283ba5e444d32299e210f4c3d20ef89490f4dcda0f1a1490ebc0520eba0767fa83d282443af01483ae1fea0190ebc3ae0eaa1490f3c21a2f2a0190ecc0b2608420f0228c9e21886e60c7419f34a8ea501cc552153958226b8f0d014db3607480521658072083a2822dd9afe0ec819e32d8e9e2c243b30748b760d9802a34283261e5a63e3698b8e1398a42310a425067c072014859608381d22dd9afe174980e3af819e328870a4008fa27d087be18da68218186ea0fd83ce824419f083805216581d22dd9afe174a2823af807206797fa18d84e69a086061ba8ade0f19b4d067c07201485960838ebe1ef9f4213987523e49f667f29d8e7f39e9e) (ReplayFast.packedGroup 6 0xca9b0e6bf8afa0fbcafe1f840bb002985e09c80721418b622e7832a0748b5a21197b2349407305f859201ca12205f84ea814847a00280ba3288baa4608ca6877839a743a1da02a844601883e620ea77d02ec59613aa05211e9c06702800a87a80ba8778cba2e083b274392b63b1a76a9d982162178b190ecc3e63b28d6635881da0ebcd5aa3740bb32d88c6876407383a8071020c74a0e840730208ca6002918201c83ae0e983fa1648ebe3b38fd6125856e20e8d7602e84c64f943af020800a0d6cbaa1d2839902dda5a48d83a1026dcbe02d9d11020c51e01c8cba002808204d8e92391809a049c3de2a340b71518125020c07232e8562002859e13a80b64ad8ec69daa7660208a4e085885e9d6834b3778a3e2c640b700280b61d2834700283920e68d5e8a240b71d2847a02d839a2df81320d1a1e28158eca0f98d66358434711e83467b89ea20f998750d1c47a1529ffe8478eca35da31104cc3de3f140b723a9d123cc80a73978e0d01cc00a10280531d2a75d002c132359800a82c807281d807a00580520e980a647f9dde12e834602da0ad04cc00a82c807281d807a00580520e9813247f9dde12e834a82ba09235d80b71628f468918bd220a80b50d2e0b277791fe8fb88aa02da0aa214a0a504cc34a002a0b201c807a00580520e981320ec92960fb835904cc13201c83ae014435b81da06a1229eae015862a446434b002807201e80160d1a0ae8248d76539434701c80520d1841a1c7434701c805210c800a82c8072014813247f9dde30080b722aa2c282940b349b8ddd002c05201c8d7a02d800a14080b20d191fe022841a3628b761f28d121f0807a3338cbe2408c36301834a0c1a4928d5914e456919644c955645f434b0bc87520d281110d1c0b60149ada02c43371a993fd02cc072002850202c8cbe33380520cd845210c433702c8072333800a47f80b601483a610ca6a60d683361f087ca08a85221a981c20c1810a96d422b7b988aa7b641c3524948e387949502cc07200280b202d91fe01487ca1f082d60628c021be841a01ea2c2070822a149841201e801601483a6030a1ea22aa1d108ad49252394824ff8a8a24489da08a41c307091fd08ace562af40b30148c0201c800a47f841a01e80160e9a2c208a83461628f463c480b21eb85223279ee67b6889e7b740b3002805201c91fe300a2c201e80163708c9e10680b10d1c3461489ee612e9d490d1c5863d18f120d184133278dc108ae16e7369ec27a28c9e249a172230855608a43ef04d8c61002c13201c807a00580520e983ae00283b301c805204c84260ebc41a16c437b2758de105bca6e1ad815273a400b05f9296861847a0024133014807284d817d030c95e2ca813102cc3a607485d205b80b21bd80c287a434704c8a1e12e86f687a413371486f679b40b701c80a601481320d180b50dac01653893a616381ca70a434747f836a9148b7632f850230d807a0058d7a0d191768d5434789083450dac36a33343377999e6a752a65e2cb83350dad1fe01e80169a981210d7de66752a65e5e541235399b4e35da1de0489e650d6e16e1bc9e2102dc07204c80b50d1c50232f8c36333807a0058d7a24991763fc423b1f994d504cc072029805247f834e014807202991fe1068c0201e83a63af8132327816a2499e2279a9c5279b88c2257822b304857d04cd1fe01e801635e917630c86de37040c33e78379002c0560d1857a3d18f3e3c4a2aa0308ae67b99ee26338b860028379030e11e0d79ebd02dc43201440a70298c7201440a701c871e014842201cc052166807282c822a82b8b2e01483a61648ebe1698cc277784121289caa824a06a35d80b60299eae26ba0b61e98bc64228f7e19f87a241ca0a1029ce8e82980a62de876a02e40b708b8359026c4ea89e407308a805216485a604c80728779e6a02689ae13480c1026dc06702859230f859a0e99ee60268412743a1ae35d84ae3a38556153a1ce87aa1be0298b7a80b926e1ad409b16483a60daa1ad01cc0521648132169859a08a83a602d89ae6fc8072104823a02c83b22e18b2e026805a0eb8d762f1907e423a2d239ba71218085fe038822e0c49fba7e843af02c83ae6389fa5026cb2e2e19e6e791a65e0268bc617e907e17fa2d288543b302ca1e2026a1ba0a9d8e27f1423b26b9c5274480c215481271079cfd030d4623af407326b8ebe0e9914256080c22ce8b863af89ae560a17a303814a0e980be0ef81a635d88c22f1907e4108c7601c812502dc1321698052166859208a83a60fb841208e8ca680b80b602c84ae0a98b862cb845a35d8bc641f908e8b48e6e9c4860217f85fa01683b220e80e208b83127f045fb78f86ae796445b7918fd286942a77b8a1aa153a1ba7f186ae0c3a18a116987a17f94ae5278e2652d40b77429c6673b8b862cb80b635d84ae2f1854e41f9cfe8b486ae88585fe739423b014822a16981320fb841216683a617e84ae3ca8b862cb823a35d8bc641fa2d2)))) (q (q (q (ReplayFast.packedGroup 6 0x66df5a763417b9868dd901cc00a317807205f82dd04ccd620388bfa5f089125ed41273af856a50c41238a2a4ae045d2e24b78e2a4ba40ef81da0ce14fa171038c01637c40ab317817d029e166561a0a9023c3da81da68a85a40830f3821a81d407b317859d01cccae392406f69f80671fa97d1018c8b285aa14a0fd9cd9014c3d68069cda0f9a169002c06e020800a023805201887c20298502034835201c8cce2ea832a01987d69aa8356213891a24ca6e61d5875e381923d019c00a01b808202983fe2a7806201e801602083a601b800a0ff807202387c201487ca08380a614080d211e80b21628f4639a8baa01980ee0e8802e02a9cea038875208b830503bc06601887ca4e5830608b80e202b822a7524067019805a79740d30e0874e80b40a701b8096020817e023806255b408300280522ea808e01880822fc8501020c00a0d6805101cc06e00280522ea808e01884022fc8062140807201bc00a014808e01891fe3488baa1f0874e0204053002806232f8cc601480a60238b621008b9e1f2a75e68380d24e5830603b8c0a01b85da3d640ef9898211024d4ae5478142505405301881ba023800a01487ca1f087ba32f83a606e91fe04f8cc62fa8b9e024817d014c06232f800a01491fd035c55a85740b30359cd9023c00a02380b2322818631e8baa0ca87e1035dec2852a16285a8d763a3409b8d596f1023c0620028cbe02391fe1008b6202680b3018807a0059b3614d40a71008862022a551024c47a171833e7369c9a1df9d11023c08e04f800a0188cbe331833e4a5809202980b225fa74102cc00a0188cbe029808e4a58cc60cf80920ca827291da7da54d40a7024800a0188cbe1e4809ba3682722e7832a8cfa7da6834093023929604f843a002806232f8cc60cf815e2408b9e01e80160ca87920268bfe300817e26181d2603a75a2d6817633a8a3e2908a722a5892602480a621aa7422388c5202c83120dc8eea26989c21688cde03b84420a082b23b090c63e2905a1a78abe1cd997502cc2260b9825e18c9ae5029c8fe91f8369026c06232f8052002408f0188cbe06e8073025800a100a2369d74063023800a01c983a164859a3af80621c0838226ba02e61e80b1018c08e002840610283a601c983a026a052877a1ae743a1ea0188b3a1e0409b0028072023859202690321028ebe166983a03591420ef8d762fb9a5a02940d7147808d026c08e1648ebe166800a01c983a0268e0a2eb83a200b817a11997ca02cc30e09f409b023859201c800a42b8c3e101840a04583a2006802e035817a119846e7d78afe0268cba02c8e01045c072002808e1648ebe166983a2be8b062eb86fe11a846e007809a92480a70c4827d026c08e002840a1668d9a36c80b2048408f023800a01c983a02687023fa8baa460900e9b9a6c6329819e79a839a74388c21659ee69ad80aa03480a6299819a0b8409b04585960264117023a1ea002807260ea0527019c0a167847a135827a8778cba2e083b27438132031a76a13c8bb22eb80a608981163e5801e2178476047824e74a40a70c39fc9023c00a01c983a02685960238fea2ea900e358839a00e8d4d023c09a02380da0298072049897e00b8345049c0da01c84d6165827a002983a04940a701c84d6165827a002983a1178125023c07202684d6165827a0028132023886a8208b0621ea8a5023c09a01c84d609e847a002983a023a76a029408f026859601c84d609e813232e800a2c18bb22eb838e0a98116007808e11d987a0c39d8e22a9fbd045c116043885e085987e377a75a28f88150a9c09a01c84d609e847a002983a029dc527269d120a980a63c142a701c809a135827a002983a0f7890d04cc00a01c983a9c5a7660e4845e6729d126719c66034a6ea04c855a73f877a0c48a120f78d6109ec00a0ca8b9e6178cb69d7827200687922d6926e370419f2eaa88e952409b00280721678ef6603809a0e6802e4068465026d80e2c1901a11a4073026a1220028072141827a0a9859606742a7002807214183fa0a98baa11142a7002807214183fa0e5809a848827a32ea1ea3afa2823cda1de79a859e1048e1674388360a99ee6033a0823e38afa1d683669a0801e1518dfa069891a63442a7152946109ec3fa3288cb687aa1da5ba847a231409b09e8072141809a1658ca2067c1d26cd8a320678123005812109ec00a01c85060fe809a2ea839a00e801a0ca83ee0d940bb6bf8afa16b409b00282da01c85060fe80ba02685960c5818a036827a2dc82a60fda1b283e85461cf833a0c342a787882a63ee4317141827a2dc8fb60fd8249026c0ba002807214183fa32e809a0318766022811616ba76628382162128bae61f826a0d2409b0b6807214185960c5809a2dc43173ac8b710b6c0723af800a14180ba10482da40083fa10783960c584470e6801a34683650c5c5f61e38ebe141a2823cd88362cb8afa2df836602790b20c5860608d867a28d8bc1107c072002904e1414413) (ReplayFast.packedGroup 6 0x26c00e0c9800a00d8c964a08b6e998809a3228b5e307a3aa2e28c9a0849651026c00a2db807602283460028036326800e0268c5e12b835a015409b0e98c9a32583264a08b6e307a3aa324878e7278c5e3afa02e0264077003800a00d8c964a08c8a3248c9a307807609e842a0b791360498b8a26b8c5a8ea412700380365098c8a50e94420028c963248c9a307828a80b8fc216a812697393f50a2c47a242828909ec00a00d8c9a325800e4a08c8a30783262dba3aa998833a2e281aa2d7876209e84ad0cec00a2db80363268c9201d8c1e0ce942601584e23a8435b30798920cb8c964a08c8229a8eb90d5c08a0d1cc5e0d9433b00280363248c9a10c428b8599ede8758cf282a410b042921d09edf667e5850e7df416f573865e63d41178459f1a251a12902fdcbe1249c99003c00a317800d026c09a02fa0767b0a16a833a14a2e1a25635d8f1630b8f7e2cc867685d85d226f40bf0d2848681a87f67af409b7889dde0459e65003c27a0028036326809a2db83461f087ca0c98c9600389ae02f82d62d782d249190d63d8878a1708fa1003c00a0268346022821a09e817e00d8c9a2db83661f287c20e983261e38c963248c1e01c835611b80ee055989236c87521ab86de0ce8306a1885e63738d262e88ba60a2800e05b9b3270087f669b435700280360268346022821a3268056070409b00280363268ebe05fa5ba324808e0d184260028c560cb8c923078b0a026879d0d4cc9a32484250d2e11e1219e650d1c00a00d8c9a324807610c98962c2431f5ed97d638997cd09ec00a00d8c926258fa9042c0164d240cb11fa11501cc7da1f785bd00dc00a00d80720cb822a31780461e740c330a870d01cc0720c780c209e834600d800a1388b6e30a832e11b8046032803600284e210c83a64a58cca9a987ca1f092e60ce8ebe0428dba42a410b0028c2a1f0846e01184321f292e60cb810aa188962249858e96a9cf22078d2637987090d1c03600280c21388faa086833f007879d0cede22777835e797431f0028cb212d80360308b6e01c8c2a0cb827a1668faa8d589d223c427b002803603084e2029cb6e02940e300ba571030c072030842603841171fd9d49038c072030808e0028c5e3af8c5600d8c2a0cb80e2045827a11b809b011809a940427b00280aa1e3831d045c0c201c808e2c240e301c80c2023a72d030c00a315807200d8c2a0cb8cb212d80c2032c9ee36240c39ac8c5e3af8c2a030859a1bf811609e8c15030ce4a2c240a730a8ea101cc00a01c803613880a6a3380c203280e1030c00a00d807202984e232a84b64a5833a1e3a8ce3af833e0e980c205aa7010cfc0ca2c2433b0ce8bfe3ea433b1388b5630a832e0d9801e2868faa2f68d022c940a700d800a01c84e22d58c2a1058ea101cc00a317800a32a84b632b833a01c803630a832e0298be23008ad611b802e007803e2fd88260028c2a32b846e007802e3afa7be680832e2d58b2603a87ca0448252338824d04fc7c203bc74e62440a70028caa12d807200d8c2a0cb833e2bb800a32b80ee4bc8caa2c2a8ca04f88a2029433f30aa50211b433b3ea807200d800a30a832e2d58caa12da3562ff800a30a832e3f3413f7889dde0ea9db903bc13e8ee40836bc9ba212a9a1d01cc00a317807203b8082038cebe00d80e21e38bfe05f831f030813305a93c5038cbfa0028caa2ff832e53f80e204ca7ea5efa4ea5ed40ef32b800901cc00a32b84220028cae0208b0900dc00a00d807203b808a08640ef01c989600280360ce807232b9ada4af8caa12d878e0c98c4e53f8c5e086a6de3a9858e3af809e8b382da03b84860c7421b2db8c5e926836501dc076086a0750cec0726258072921833a00280362ff8c5e32a92be3afa78603280e204c80ee859433b6198071086c076086431f81a83ba83e421b0fc9ca901cc00a00d832601c821a0c5d9660d882290b6dd6e797894679c40ef03b85863d18f123d584863db40cb0f480c9086c2da0028c5e3af821a03b81c10b9cd7696a42e385988a285842db0028036048c4f605f4073002803608682da01c80960c98c5e8a28ebe92b80ee45340730b6821a09c807103bc0ee3ab848604840c378880c277742db0028c5e3af821a31480ee15a8535025c09690f427b05a8d99086c00a086800a00d8cb212d84ee2db83260d9801a007827a0b681a20b8876298d42e309e8f4207042db00282b313b859d09ec00a00d83260c782ae070421b1668f5e045412381a85268494073002805604840370868072002859a32b8cb212d82da0b880360b68f420028072166827a1648ebe32c82da0b884b60ac42e33d081150b6c072164800a32c827a12d8cae166831e04580360c78ebe01c800a0accfbe3138c568d5a4920a9c312066411731481160ab427b147807100dcd4210b9e9a3658036234422b92ba289086c20e0024213317800901cc00a01c820f02a82dd06ee04e7998492847419f810a1121249e5901cc0723d79425)) (q (ReplayFast.packedGroup 6 0x53342431f282d6346875a6259b36345824205f8bfa68390aa0ce946a163811e96e86e207285ce50b9456757428f3af8aba00186e24e8428b61996010a1c28694d94cd0a1cebe2ae81f509ee5364ee40770a180765c440d724180d505be83e05b425b622898102cc90602c424f2b4a2c1092e49a1e6424796e8a1a77942433458d062a589f6419a68e0c9a375088c65a182421b53486e251c42139c583920889d15083c7521f041f71b88005076c43e59d40d328380d104bca7e04b8abe070c91253541af48880164d3415b63d80165a2414f6fc828e119413b38793b904bc9c69d241270cc832e1b5931d048e326090410f31f858d041c01a022a32210c40d71f989ca20286bd02cc7e62a080b1034c216078810609940cf8a5858d032ccaa36240c719580de3cea5120914053272805102fccea3a540bb24189723fda21902dc7e607286c688982b502cc80a437409b2a9820634d81ae91c406329d8d6e018409752e80164f5408f50280164f0407b53580164f7407726b82e9018c1f609d8a86072a3268fc40532a08d8500dcb1a820402f53d80de4ee400f5ac80de54f400b02b8455001c00a0038036014840601e800e00d805210180069da8bb29d9800a1a891829ac985e404802e32c85960188ebe1d6920606781ba07a8dfa0c28d76548406306aa7fa05388ed014c00a00d800e0ca82ae0188faa00d800e0028c9a32c84b6313832a317806201480069ac8aee05f82a63af4063014800600280369ac800e617832a32c859a16582ae9c58ebe02a809a06e9ae220e80620f78b09018e24a0f79435014c00e001803600280520fe82b1014c3fa13b83968208bae2db83661a5809e007a28261780ce0498cb23e381a621ba31e089955a8238a162958f9500dc00a003800600d805201880ce9d7a6c63328c5e49f8e920b740638208afa0d540530038036001a0822eb80ce9d780969b1832a002812201892be9ef80520768c5e53f8cca3af860e01da60a246831d018c00e00d80069b181228208b0e033a75e002806202382dd018c09600d800a3178061025c036001800e0028c5e49fa71605f82de4e58f8d00dc0060028036083808f317985100dc0060028096926800e00180ce0ca800a00d808e3ea8da608aa7da3e0408f0ae8faa32292a606a40373138c5e00d84022db80ce0ca87ca1f082d22d782d60689986053808e0c5a4b28b080b20e28f623ae40b33af878a36c9b861b485d2173858e35ca2ce0b69f860d2408f0ca8baa0ae90d62118d2690c4037138985100be76a2eb80c69d780b640840070038006031800a00b840646086a29da84f29d9a75e09c81222ec8bae3178cb23af859e023817e00d84da3f2944e954810e0968866056824e7009a220b99bc900dcebe06e81ea167830a35d819a1ef819e37e98de02e97ed00bc00e001832a002802e00da76a2c38baa31782129da8afa67084f205f82de03287c100dc02e003832a002803609c821200380061038036332800a3138c5e1f087ca02a83fe03182de42a80ee30f87529f086220c140370028c4e3178c56001800e0ff840e00b832a2ea8aca32580723ae884600d8faa2ed820d00dcd5224e8ebe03187c204b80ee33982de2948dce04e402f0038006031800a00ba76a13ca75e2c3808d00bc006003840e62540070028c5e05f800a003832a00b82ae0018c5e3268cae3af821a2c281c20f7983a02e402f00b80060028c4e315821a00380be0488fa900bc0060028c5e3af8c4e315821a00380be0488b0a07085660199ec285c80ca03540070028c5e05f821a003832a00280060ab859a3ea4007086800e0ca800a00b8faa09e821a00b8faa36983a60028c5e3af800e3248c962eda5ba12b86de00d886e02c938615a8006535402f0028c5e086800e0ca80d20c581c201990aa1e78c3e00b828a332a55a0e8a7c22ec892636c87c21f284361d486de09288710a2cb9e69140d30e9800a3178ebe3138c56086800e0ca8baa3248c9601c8eba2118d06163a4fa1f2843603486de21b80b20d283462ac8a160958d260a28d710d1c1c24e1800653c94fa38794f5092ca0e0c1403700da169086c00a317817e926800a317800e0ca94fe313821a32b8c9a32c812616382720f79c72092943623e8f1a50e421b926800a003821a9d79895086cc5e006802e086879e0b7433b1a98c92019428b7e182d909ec27208a424b7a6928d023c32a7a698328d5903901dc08e9a7883601d421308a8fa9023c08e736413764294f5018c00e0ca800a2db836602280623588d92313983102ecfb609283f60f88eb202e81ea7a8854a7ff41275ba9895048c3ae8a240cb03b8ef502fcbaa69f8f627a1409b02f9c51023dcbe11f9c9901de046032a16100ddee2145a11d003c00e00d8c8a01d808e002a60a04d801a967408f00d800a3248c9a026808e01da7be015942602680360d48009026c00a04880770038036322800a326807602682de113800a00d8c9a02682de324808e1098125) (ReplayFast.packedGroup 6 0xa98a2e510434b5858876583434748b80124df425b0d382590cfc846988433b4f4806e52b410f33a8d2a043421b57e954e086953d0cad5fe08695410c7d3ee01b95190c5c74a137a5e64a8430b4e393b608693890bad3f2004951d0b9ccea0a442c74fc8e1e4fb429b0bc821a55840c74e293f24f493de91589e603193cd09ec66e19594b1092e85658b40f34ea80f24eb4223387953d05dd69e2269699010c042009817622f42131ce872e58241df04d965a1cd968d04dc1361c987425a74137597872e59e41235f9806e58e40d37f8a265022d9b2345a3ce34fa68e3519ea64b085e63d685ca9e1804e6644013004858e01b80d204881361e581aa38794b609d89c64ae808a4a78ee295f8912242a36207294fa5428a2e4ef8572512413701b8012034812216389c624a8aba468919a1e5952206a94b2081874605091ce34e989a4098ee220181c6072890224281368d893ba5418a0e15c88862c292ba0db861e16885e61778d0a3a98bde21941ab36c85b61d399e2963a2f601a97fa9998c4e0a641235068e1e1e5941d022d4b648c9495021c1e2097808a02185f1034c012163806e2ae9cae03491b246a8121034c06e06a89c629f8aba09281de08181421d190263b789022f592460348121077caba454915a04841ab2ae913244a81232899261034c3320c9893d004c1221638012034827627181de5339166457a0063d986fa51e949a883929e3b8a57e244890a8d881ca52f94c228b93a215c942d048c012077824103ec13a49840d301b9405004c58e2718a7e2ae812206a8d1a0048f6606086fa09e81f61ef8ebe9748c5e33a8d0a034a4720818ede4098bd6240895233181c69518b8d034d1522e382928a28cc632f94a226e8902218957270a401306a81220888282163806e29f8aba07d8ebe999878a99986fa317980e97489c608792ba0848e1e004950a06490f60b1401346c91aa33a8d1a0a494fa0348942246801222280f9084ccea24a8a9a5488da20848ede8948bd640d905697e889293d4213468919a33a98a25e2818a541829253d88868f68c8634941ab01b8aba0c18279048c222163806e2ae8d1a44a941a0488e1e5078f6606093fe500827a07d87be3afa5d2317a7ca47a8cea342821229093f60a48b8e196836e503a4b281ca09e06a85327aa41230a0806e29f938e0728e1e5078f66500865e07e812273386e20b4ccea61042930a49511077c2d204ed57634599b26cda3cea38a49a0778d3e17281390b4c06e2ae9261088caba049c1f61c8406f088821a00582d201b812631a406f005821a01b94e90b4c222086801652e406f2ae821a37a8faa086806e088880e02542a7317834e16484fd088c21a2ae82a6088804200983260cb8c5e81b42b706192822378271088c06e25882210acca122d295790a9e85200142934168bd63a542230a489da359821a2ae8006a14868201b8a7e2a68016346a5d234282b20a992a69f28b8e290a30aa17949e51f91ea0d086fa24a9432536888285690568ed869208842b32ae806e0868682001a8520a48d669748d0a34680161fc82b24a98b8e8a2a85e01e949e51f91ea1f99432a3791c268d42b335982a72ae8fa90a4c21a2ae8006a148016086a8e2539428f5578509086d966086428b1669d85086c06e0bc9b6661a821909ee69609e42431fb94cd086caba9a580063af821a1b8824106fc48e760413b9a38b6e51a406f2ae801604e806e06fa8e2369a7ca974a2fa2908cea0df858e0a28c7e2f5905a04ba15a0d094d90a2c13a00593a506fcabaa388fa901bc06e3f0801604e945a2ae80061b8809501bc13a2ae8faa01b813a06f89de43e8292005a49a36c86629ee828a65b98c24d198f25efa40607e80c628299590a2c1ca0a48db29ee80162aea47a45da4062829fd506fc06e005813a51691d24758d16198a40607495ca2828c4605a95c61f9891222d8ffa416951101bc01604e945a2ae806e00186e2110406f01b801604e945a2ae80061b893224c78d160748d1a53f8c4e64aa356072957e91e992501bc01604e945a2ae81bd015c06e015428742aa3d106fc1f656c413b04e859a06f834e972a5ae4e593b106fc13a166a5821f0875206f8aba086800506fe49a06f427b07d8ebd06fc1be090ce1e53341bf2ae8e1e07d946d04ec1be165813a659a8e2974939633a8d2a16393be31f952240b839e91894b504ec1be04e8752999413b06fa5d234a858e24a8ceaa388a7e2a6813a0728c7e3879c2a407902e3b594ce0a08da287988963ec413b06fa8e204e421369f9a0e32f41bf09082921d4a54e3f082123af827a94d8db26e187c205f816a1b286ce1638286072952206f9d6a19b865e5e841bf17581be0cf81d10a1c28a56b956a9a495a109ece1e0908752953821209ea53651194b22ba9491090cebe2ae8242387996607d94d1090cebe0a1875a090828e1ef8aba259986600186e25eb865663a428f3af8aba61981f656f42433af828e0a18aba09081f6))) (q (q (ReplayFast.packedGroup 6 0x8d542cf00a85110b0c02a80142bb00a8eb90adc02a89f429b00a8d250a5c02a289428f00a88550a1c02a2f7427f00aa38109cc02a93b426f00a8295099c02a36d425b00aa4ad091c02a211424300a977108fc02a371422700a8b25088c3ca76941df0f883b677641cf07383e242f41cf7fa83ca80c41af0108ebe12684be8029b02030418701081de3af417f13084ca76d417380484be784411305f827d021ccb214140730cb832622f81cd013c4be80240479a3946a3bb836500ec02a0749e9a2a48a028dd402b08880862c789362c88b022a5802a0898da62e3905e0ad836100ac0862a5802a0118b0200e80423afa686013811205c8c96324807249189fa0918366258939627c82baa1a417309c811202189621f287c20b58305013c0429a180862a5802a01380462c0803a919a7aa140859a0d9850504bc6fa8b9852d021c1861f78b1e2c88b02088812e0d08b8e369a30a9f686fa08f81ae021801601b92fa4d081724904087021922a38a920d08fd9660d8412f0888086089834604b922a387922104bc22208980429a18b16011801208f8db2090846e04b42430108b16011846e1d4873108fc0420998ebd088c18626c92d608f82220be917508fc08646e4227021898504bc1861f787da04b41730818379021c08605c936e06b417305c8086061a8924d6801648b417364d8087010802a011817206187de2c587da11b808604bd246661823e23f40872c58042011846e00a81722c0808604b85021668366089412f1f0811332c8c9a12d40872c58042011846e00a81723af80862c38b0200e875a0e8812e08f807267e82d60449ada0d982423269411090c042089423f3258ca6140412f1d4804200a804605c8ebe02181861f78b0200e84b692c81126b68366011824632c8225021c24271b812e0108ebe0908b16011800611b808504bc24271b87d683c8a120618aae66581ae08f825a00592424be826e4d6814289490561c5812d09be892061425b0909c6e06b81864838e26a24922d08fc24271b81ae08f8259090c24208f82f60bc81ae096c06e374424320382420bf80423af825a488826707d932d096c7d683c80124494243088830d089cb16011846e1414223061891e491421f3938011085c962004421364c80165a6420f49c801647d41a75b78016581413b5e08016586403300c89622ae8f6606a813a0698e1e0ba41a72ae809105fc17e13084be767417f75e84ca7d540871f2859a010817e31580aa5c69d821239d7a0d98af6021417f0748af64f940fb05f9de500cc1aa2ae803294e80f9053c4827588946780403712c849a7c4894683440330848f6206a8f660108ebe2ae8d1a00c875a08993965db814e93e817e00d8cae32c8c9a12d8eba357864618f838e08381a60888329083c5d201a894e0bb41a72ae80064f181a606f84be96a866e7fe41bf76a9df60f89e09069c49a1239db67739dbe19b8dfa5b3406b17483664f2801e82381a500dc2262ad980e07491c60bb85d201a899600d863500ccaba34680060108ebe0d283061f2859a0838e763af817e00c81be5c684ca12f9bda1399f5506fdd5a762823670f9afe9409d7a11981bd00cc17e3af929a00ca5a611981a27d0971a74d8cae32c8c9a7629d921849d9a765a21235d882e5ac420f0108d2a083946a05fa31e5c685ce992421306a8f660108ebe2ae801207da876090420f43c8285077dde69e6849d066df5a992819904dc1de04d967d07cc2125a3872a585418b09da46a9754043a3880420629baa165a6960bea5d2078ccea34a858e4fb941a3a693b9062e5d234a8042024d3ee0049519010e75a1658c5e9a5a666346a5d233a8d2a34280426ea8a9262082fa39ca63e1638092096820e17481e206280f5078c91e4918bcd062cfe2096811e57598822968a9231781860cf8e7a3578ac618b86423ad81f22ee80f219b981e4f393f24f093de0b393e1024c0423178a9298fa6960bea666024878903dd3f64f18e9a4e44043317859602480424e580f60d3a35296b9a56118831503dc59601093969748d2a16381e233aa69603d8cda01b829a618979903dc59601093969a5a5d234a81e233a82f20af858e0ba830a09e833a387981a4fa404316580420788c5e603a6669a580920c1878a087818a03d802a55b418b0788b0a9a5830602481e2999878a085a5d234a858e27385960108cea1be82ea3878d3250593ea523919653282763688266540826e290894253c8bbe3a587e6407902a89490ea3fb92da0b08dfe062897a319a83a23d426f9748d0a3468c5e165833e0838c8635785d20c88cbd099d80209b9789078e5d23428d1a9a58c5e16580926598f660c1804247a8b8e8a28cbe331899226e91c2218826607885da0a342c759b8d6a53b42a78528d7685a420f3a0809311e878e1a0879636c9b86024988200186ee3eb905238d80120b140936e1858e273970629c8596083a66636c988206a87969c08012523941652b80923b78ee22f5a362) (ReplayFast.packedGroup 6 0x3c00e006c09e12c8482711400f00384b212680a5003cfa61208179000c04200b8b769e499c2176800e000802200687be7629c3e08d9d59006c01a015804600b8d2a34585d206086c203c402300680560008046010802e2dda7926708d1617485da00881821f186c201a82f2269814e0d283967929c560f19de101ac0423af92d20af832a0868e1e0d040230068002011800e010802e2dda79267085da0c98ebe1ef9f420979d8a70f9d5a0ab8cae03183f6766401b011800e010802e2dda7923af8022015800201187c60be804200b8d2a17486c22a49baa1638b760d9801e006a79267085da8a08ebe8e981a201a80de18e817605eddf608d9d6105dc43e4f581ca74c854275c40df7119c3a7159c3671681ca150907901ad3a21b89389015c002011800e010802e2dda79267085d217680067639dfa78f9e4675b9c526ea87be08d86c2796869a4e84003011800e010802e2dda7923af80020018022010802e34a85d21b08a926ea858e2dd99c233a8ebe8e9a61251599a60dd93c603793dd000c0560108ebe011800e00b8b769e48002008c7be7d08cb28f540030158a9201180423af849a00084ca00b800e09a8b760d9802200785d21f186c20be829e515a0f637283463088a6e007801a32c8c9a068888e20788f9015c0423af849a011800e00b8b766708d1617485da0159c7e71d9cba1ef82a20609cc21b0868605d40570108ebe1268046003802e34a8d1617485da015817a1ef81821b0806905edfb67bc40570108ebe126804600b8b766708d1617680560979ef27de82a254f953a549865a00c952d015c046003804200b8d2a1748ebe1ef86c2015801205e4057010802e34585d21ef86c20608ebe12684ca2dd99c21768d2e05da0f632ba6120d382f2269834a83b4047010802e2dd836600780462a480561e7a465011c00e60e804200b8b760d9801e67085d21768ebe00180461e58216132879e5fe87be0979fb27239f0207c9f6d085c04200b80461e5800e60e826a17482161efa5de8e497fa29780c1085c04200b8b769e499c2176825e7629c3e7569d7e07cc3c6031404701084e5003c04608581f2011804200b8b760d9801e2a4800e015ca1a11c400f2a4a3a60118056010802e34a8b760d9801e006a7926708d1633a800d029e0ca08d9f11003c5021f282fe16381a20038c929c980a5003c7c2163800e019939a0cd8e9a4f3400f16380423af80f600386e205a822a159947908ac09e78d9dee750854a18e400f08a800e4f5422b15993cd003c09e18e800e10fa0ca19b9389085c04200b8b769e48d0a0c98b8e139802a14041f3001804600b8d2a34580f1053c0423af82163d38d2d045de2e126a0d9027c09e71240f30108ebe01ac0929c086e21ff405701187ca1f0804200b8b769e499c234585da3af99661d686a60be82f20b583961398056140806a5e780c63ad8c925bd836e0ce40c700b8d2a1638d161768d2e0728229029ceb61f282fe03d409f1269cb5011c04200b8b76011a4662a4a79234a8d163af8f4a176a4d21e5808b024a702004944219694ad011c04200b85da93487c20e587521e58db22dd8366007801a9e499c234a8d161748d0a33a83263af8dce1e78fa22998c4e0cf81a2011800601a80423af80920baa702387816a5239dee775853a750406b12c84827119df677483c62c240471f086fa1f2858e0108ebe0bfa3a60118eb62ee8c922e688fe01a85660cd939a4f38786524406b03180f209e9f29011c0f6163402f010a2823af81d22db92be0d9946a007809e25a802e1f0858e00d86ae286402f01081d22db836600780a6286a282027896a51a85a200699c24af83263af858e05387be4f298660228a4609180460bfa3a632c8cae326a08e01a811607c9c620b6802e51142db0108ebe0b6849a515a61215d86e219b93c50b6da2a0b69d6a2519e550b6cd6e56341f30108ebe18e988619a86e2515977e62e959619b9c4d045c0423af82da045945696a843e379863a73b404701081d22db80a6001808a36a804600c81f1022c1d22db80420298ebe8a092be0d9809e0078a1a25a858e05387be06099c28bf8006326808a07c801200c8cae04d9e7a75c9e767159e8220d8f7107cc0423af93ea05ec6e2532408b1ef818225a80423af849a0229f1e7c99f227c58dfa35b817a00481f6654417b61996cd022c96a16380423af849a06082a2022a10e734a13a850823637e96ca5a7954200c82f207c408b060894684b9cc6840a13e08d8d6e37e96ce550808a62540a7010a2820748b6e0d9809e25a92be3af8db216380a605387be05e40a701080a607442170c1821634b414f5f7844a1269f827bc89467e3403735c80368b382da1219f1a251a11500dc03605394750d3c68684c83f683f434b3cb821607c81750d1c3262db8366091801e0088dda0a78c220a6434354e81f656e422b5588012398a8fa2d9402b00a82290cfc02a1a2432300a8bcd0c5c02a1aa430b00a8aed0bdc02a)) (q (ReplayFast.packedGroup 6 0xc1832e0c2815203780aa00180e60318dce03a84be0528d766c181ad052daee6ba8a6d03ac04208d80f203a814a76d8d76771414b010823603c89aa06a8a6e08a81de68b40eb26a81aa29b805e68940e796a833e7549d5674e9d467538dfa0f897ed022cc2a0d681a235980aa01080e66808c2a1f0814a35d80ee0d1a69a05581523728dce2d38a6e03a8be202241a302a804268080560c18c2a0cb80060d18156054814a0c28dca373a5aa29b9a0a12999fd052c7c20d181560528c2a03b804202a80e6015830617c825209585e20798cd218984223638089031c35e03184be3c98d6e35da061039c1a203984be12ca015068de1e79184a676d40e3010875203740570388c2a0158152055835a02a80426b487ca1f1804632b807e03b9bda1ab86ba08a87b226a98661788d2e373816a67d8a6d038c0420a280aa038804105cc1ea05c849a1239dcd05ec04e0f7811705e83e2123811505ec17a126814e0fd9c4105ec1160fd9c9105dd4f200493dd053c36279141478169e7e12fa1bd046c1ce04684be12681160f29fd9046c3620778221038c002066404f06e804e12680e1045dffa77d84be83e40f78d280dd020c0420208d7606e408301080820d940e31239dc5020c04212f849a69d400b00287ca010a56a02080e27dc8cae04440e3020800a1f280e232b9f71038c00a1f28082010a56a91b859a3599f728fe8b620859f41031c0c67a48d6e79340c735a964d020c00a1f2859a000800a0204087010a56a1414083010a3d695a808202182dd020e39e4b58a9201f928606883463728152262406777d9e1e1209e45002c13205387c20be8042019800a05d928608680de05486ba2a4898a462400b01980ce8a58132053804295a82fa0bf82de3a980a2324800a02082e2121a116228a119020c2de01080a20319e467889e5e79b9dfa7989c5235b83ea20c851a03d8c02520400b010a56a04c82de02880c60538c92019a2963a98b6e03387c20be82fe00680e2002848277d9e0235b83ea33b80f61768c020038341002c2de031801a3a9807277b8f767879e3678a883235b8d72174832a008868e0029d422d78146927881202095b62f8823d038c4b23d440a3028817a12c849a0458d7683240a30a985ee121a65a847406704c814e1f0804295a82fe2b089222478caa3258b5e03882de8b08956163827e176806695a817a028a612046800d09fc35e0b184b205e4067019946217b40a395a817a12c849a984a0667c49eba83881ca028417b05e9e1e1209df505ec17a35d82471209e2d038e56a2aa928608680de03886b624c929a091827e6848d7668b427f12ca61266d9b9d091e56a6878f9a984414f010a56a140814e32f8cce30d8ac29198c25053c04295a91fe2d882fa14081764a180722aa814e2b082462d880420158c2608581522f8827d053c0423318e7a30d80a695e8c8d04cc14e04c436b166800105fc17e79484be80e417b35d9e0904cc59a010a56a0bf8aaa2a48fe2000807e141813205e83620d9cd76771848e782436377d848e76d417b01081ae12f849a35d9ff904cc11e95a83de06e8132997407f2a480422aa817a919807e030414f166804295a8cae2a48002377a46605385050d7cde686a8d6a86d404f0139e090d1cc2a01542cb3228029068c04291981a247f42472c182450a1cdda0d181d1091cb120914193220890a1c681920a182ca5d0897a23340b331180b1014c9e601440ef03b80410d6c3c2010405701580410d5ca024628d161c8803a074a56a32c80710d4c0160d38a024478a9200e8cfe3438f6a091434f388834b00593ed0d1cdaa0ae434316387e64ea42470ae8246377433f541941a0649491040c1024e9433b23b88fa0b5943d05dc91e063804203c8176263918909bc26e1b443375aa806e65c432b17680c63e940771db80750b6c01658d8e2a58e42a363d806e5a0429f538806e4f6428789490563b99016856896e8ce423b08e858d070c1c2538427b31980b109ad92e0059695097cbe29e7423711e8f0103ec47a03e40430108ebd01dc47a01d423311e8e11030c47a03040ef11e80ed08ac47a3bd421b11e879d085c47a3a841f347a8ebd068c47a200417b11e8e7d05dc47a3aa415f11e8fc1053c47a43c413f11e9bf103cc47a30f40df11e90a9031c47a9e140a711ea02d027c47a60f408311e836501ac47a119405711e846d014c9061f98a8224a80528868ff63ffa3ae7378232865402f00b804204c8ebd00bc0423af8002057a5ba7798c2a04f800200b8e1a0108ebe000815e3bda5b900bda0e0108ebe000815e96e9de630a8072015806a2fe828634180423af802e12f84b2000815e96e9de630a85aa022a01501ac0423af802e12f800212c9fde0108ebe00b84be12c80020579de696e8c2a805846e0f1a8d272540570108ebe00b84be00084b27f79baa3f8811e72583c6805402f05780423af800296e9de600180829e38a9203040230089e1a1209df1008c4b2126a0c5) (ReplayFast.packedGroup 6 0x1f865e5278f6206c407f07282d28f240675388e1ea3e94e9017c16a4f640576f98055016c016015c35258f4053051805213284c276f40533bea041013c30e044404700694e900eca92003a63d00dc01600693f100bc02e00693be36980364ed8a920038ddd00dc01a4efa8fa004938900bd3a60059389006c01a00b801638993e900bc02245b8dea0068faa0a58d169268d1a53f81d231382f655f81c2047810208ea6f60329d1d006c352008916a45b802e3598aba0069b8e3f8803a53f8e36240891e5358cea163823a43f910253689ca3a5a4ba24a8e8a407902a4028fee21fa2da21080ae04a8df631b805a390819607fa3ad00bc0222a4834e3f8802e4e994e68ec93da02385ba063890253689620088882535880a09d8a8a2788d3245a8aa2006858e08e892a0358dee40f90363ec80ba07f82023f98ff605a81620598e5220f90a222b402f008835253993da34c8fe201e802e47c88da02582823678a8a45b8d1a00d858e24a81ca865901e25c94da247832100bcfe201e93da45b8a9295a816a00b8c4631380461b894ba6e1a34e163a7ea08e8cea0a681ca0149d767fd94da17589028e6818e321881e0ce404731593da05aa56a3f880369fa823a79740373f884f900bd3da3f8807a2a481d23778db202586e20a080b6039402300380220109b360748cea34a858e00b80362a4a46600293ba38f94cd00dcd2a004858e01093b654681f604394ca40b81aa0e7a46252b402f4fb9b1e00293ed008c9620089baa0248e1e008804237a93ea54681f600194ca6d981aa52b800e95a80c6074802e2c28002196817d00bc04295a800e16691fe3a985d202f40230039b35006d112006802245c802e46794fe004912100bc02e46b8e1e006402f00b801a24b87d2448801645c821e00c919e45589da0268796458402f44b801a01b9121006c01a45c80230059121006d12200691564648022002919d008c0226ea91169599f9ea1d8cea44b8a76163402301086e206a9161006d192448801a46b8aa234e9baa445802227089e6462892245e402307e87ce24b87d23968bd61b19109006c01a6ea9115006d122008919e27a8019008d11209c401b6e5912e09d82062a9892e1f48d363f78ee248c9149003c00e0158022010801a32c81326e3a5a9008c042003802202a80460068056001849a12f87be0608c9a1668cae000804e05ca00237e80e1008c16a4fa401b003802e02a80460b78b6e01c8042313a49a96a800a02880062f884b212682268328d06046400f01180aa0108c5601783260038c9a3078c9632480ea019801a00d85da1738d720c593ca2cc8022335a2be42ea2d2160a2a2022a3229ada24d008c02278f4037010800e307805e0008c9a32480aa01580461f0801a041a49a02883268c7858e3a98036174829a3728c82097807e03f80f2133811501fc26e1e282fa0c7401b0038c9a010804602a805e00080660e98c92028878e17d803238d91063de8675003c04202a8046020807e015805e03080660e9878e03b80ce03d814232a80a203a8b82003801a9a983fe045808a2cd8bc641f908a8b48f7e9c2867e08b83061a982d61499d41003c042019878e036814a008814e35c85da003867e3e1904a2f4882a20da2c2045414f2cc852a3359076420414b010878e1748d7214a908a3df85ce003867d050c08201780c20c98cca2f8814234182b9022c08a774414301080aa011808201780c23328be22ff80f6019811b0108c4e0468d7235b8091046c3260a640f7020805e030832603d8cca2f88c4e2a4829a0a140f70028aba033808202a8046010807e03083a6017878e32a892203aa2c22e080f6045cf761209e0103dcb3603d407f01f9e1103dc0f62f140cf02080aa011804203083a6017878e79b80062ae800a0338caa24880ea8b09e5e2cd8cf603dd08a4118e35033c00a3328a220338bfe09380f31339e5d03bc0821f040eb782824679940c3000805d022ddd61209ddd01fc07e78d40830da805d01fc48279b405f01f859a01f80561ef8c9a8c2804202a8046015807e32681721ef80c237e814e1e38cae01380822e08e2e441a246038805e17d808a2b68c1a06f8bc5017c042013805e046a76605e405f01782fa5fa40e30108aba00c8006038963e01b805d038c11a9d98115030c19e77f848e76f408b37e8e3244190fe3de9042075854606f867501fc0aa0b7804701f80e21f08056022894e01f80e20bc8ab6010a6b20bb89a20118a960304047010859a011821a4a685f1022c07e0388ab60108dce022a6b203792b2030408b01f80e21f0407f0228c2a01f8a020cb803a3da824101fc08a002808a0108a9203d805602282fe01f81e1039cd2a163408b015830630a832e010808a0d6830a01189623a9a4fa03b80de1ab80e602fc58e9c082ea2a2801252b941605082763b790c62f582aa07189b617980be05d40e79c080c705a8041022c0420228c2a015859a9ac8cae32687be08c8cb203c88f60868236))))) (q (q (ReplayFast.packedGroup 5 0x32f403f00c801a005800e00f876e01088ca8c2815e6108c6632288da33a96b69f196bd010c01a38a800d00fc002025401b0008019004c00201c96a1003c01600493ee0009be6545800e09a4013000801600c801200f82121dba30a3198c8a1c1403f005803254592020ac803e926953259f8a7a2448dd6009401300480320008da6005967601386820ad96c2244829233a81d26108092096a732076856a037a0d500fc77209940330008079009c02600080320058df2000813a000803e0698032005802601f81920b6a89258b403f0008032009807e083800638a812200795161b6806500cc00250c4027000820a0009626009805658e4027000962601680023f8962a083a30e19382b600a82ca33a824a58c402300098c601b9661007d1fa2d281d1004caba003c0061b68721002c0023698332009804a0c9804e8fd8d168be85e9000c00a00380029198a96000879600882e9000c0024f5800e0748d2a00494c9000c08201d800200180421b8800e074980e03e801e00c93e9007c1360038042021a56a01a813e014801e00f87be1e2a1fa52a805d020c0760008182010800e061a56a1ef811101de4fa00381d20109ad2166a56a03e8502176809e029813e32f8cc61068402300892602288fe1a9866501cc01601b9961019d7a60059621017cd2a07b404f4d48016489403b002805e26c8fe2193807a00e8016006804e32585b900ecc4644793e20ad802a09e858d002c00a00e405f0118016020404f013800a011916e00a864d013c03a0119be6539403b00e8356008952100bc05e00b815e95a830e29a8d1a0198b8e06d804d019c3260cb8199013cd1a0c3a56a2e3802a8a2804e07489ba1768261017c02e2818a92462a63e95a8c9632c807200a402f00b805e0af83022a485ba1ea8c9698f405f00b9be60058dbe616a2fe0578cea0c095465d1972288c865e0e1402f00b809a00594e2277916e0c4807602382760ad8066163805e53981ca42d82ce070409b1e5831202693d9028c78e0c480a2026c95a00593ea02a8099028c78e028809502ac78e02380164fa8dbe12b918606493e1028c0061b6872200593ea026ce2a4fb40930ab81d1022c08a25d831a13288d5022ca2a18640830d493f101fd7c20059635006c046006829e4f69be6539a41e019401b00694ea0a78d2a8c3406700b858e0728a8645b82c20a386fa0a78062502855e0178189018c02e52e93da45b94e20a7940a38794ea019858e01886e2) (ReplayFast.packedGroup 3 0x23402b000916d009c00252e402300094e1007c002536401300093d9003c0021dd400b0d28002539400700e80024a98da600f8682001800e0cd800a00882a2920801e2d280a610fa49a02489fe0094007a3e800600c858e38a800201b920a00a8c663208c7a322829a00480b2074402b000806e482802a0b981d1001c00200c89e24a9803e1a0810a05682b634d80425a9996a00186e234691fa6108cea3428e962e38bd64339e065f0861632f8bba35f81f205b40430008d3604282b6278801619496be34680061b691fa6108cea3428e962e38bd64338d7e7818bba0098616)) (q (ReplayFast.packedGroup 2 0xac800a0058022004802a001803200682c20038002157401b276801209d8a7e356a29200b801d005c01644793ea0ac803d001c01a00593ea44780060b3803f38a800900bc2be356a15a2429056402985a369a28a00f80d1000c00200b40470008045010c002018403f000812d00cc002) (ReplayFast.packedGroup 1 0xe800200d8045000c00e02880120028002001855d002c01200380260108126002400f005802a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2331:=zu 45 0 [44,47,37] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3289:=zl 63 0 [62,59,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3534:=zb 21 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  intro h8 h16 h38 h64 h72 h78 h87 h90 h92 h94 h102 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33671 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 37 3 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1019,(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),Z1019,Z1019⟩,⟨(R Z1782 u102 102),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2673 120),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z181,(zb 63 1 (by decide)),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z181⟩,⟨(R Z1145 u94 94),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2049,(zp true [26,35,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u90 Z2976 90),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1365,(zp true [11,59,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3252,(zp false [5,20,33] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1574,(zp true [14,21,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3495,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 0 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1057,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z1057,Z1057⟩,⟨Z1859,(zp true [21,28,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2731,(zp false [3,5,17] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [20,54,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1162,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2155,(zp true [28,38,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,6,23] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z588 u16 16),(zp true [14,31] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3319,(zp false [5,24,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z906,(zp true [31,35] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1590,(zp true [14,28,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3546,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 1 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1097,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1097,Z1097⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp true [21,38,62] [] 0 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u120 Z2818 120),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [23,53,54] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1225 u8 8) u56 56),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u43 Z2225 43),(zp true [35,47,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3080,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [19,59] [16] 1 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1466,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1466,Z1466⟩,⟨(R u45 (R u38 Z2334 38) 45),(zp false [6,54] [40] 1 0 (by decide)),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3378,(zp false [5,30,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z962,(zp true [59,62] [16] 1 0 (by decide)),Z962,Z962⟩,⟨(R Z1622 u87 87),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3586,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 2 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1113,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),Z1113,Z1113⟩,⟨Z1996,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1996,Z1996⟩,⟨(R u120 Z2889 120),(zp false [3,20,30] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z455,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z455⟩,⟨(R u90 Z1287 90),(zp true [11,28,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2242,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z2242,Z2242⟩,⟨bk109.2.2.1.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [21,59] [16] 1 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u94 94),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2476,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2476,Z2476⟩,⟨Z3451,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3451,Z3451⟩⟩,⟨⟨Z996,(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z996,Z996⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp true [19,31,47] [] 0 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R Z2649 u56 56),(zp false [24,54] [40] 1 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3618,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 38 2 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1027,(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),Z1027,Z1027⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,26,28] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z189 u72 72),(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z189 u72 72)⟩,⟨Z1150,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),Z1150,Z1150⟩,⟨(R u38 Z2060 38),(zp true [26,41,47] [] 0 0 (by decide)),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u126 Z2984 126),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1383,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3261 u128 128),(zp false [5,20,54] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(zp true [26,59] [32] 0 1 (by decide)),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1578,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk113.1.2.1.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3501,(zp false [9,20,23] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 4 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z1067,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),Z1067,Z1067⟩,⟨Z1875,(zp true [21,31,41] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u126 Z2769 126),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1166,(zp true [11,19,26] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2178,(zp true [28,47,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z602,(zp true [14,47] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1420,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk109.2.1.1.1.2,(zp false [6,20] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3325,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z922,(zp true [31,59] [16] 1 0 (by decide)),Z922,Z922⟩,⟨Z1601,(zp true [14,35,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3551,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 5 (by decide)),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.2.2.1.2.1⟩,⟨Z1101,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1101,Z1101⟩,⟨(R u38 Z1944 38),(zp true [21,47,59] [] 0 0 (by decide)),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 Z2867 120),(zp false [3,17,20] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z320,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z320⟩,⟨(R u120 Z1240 120),(zp true [11,21,62] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk107.2.1.1.1.1,(zp false [3,5] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3102 u92 92),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [21,26] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1472,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1472,Z1472⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [9,23] [40] 1 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3390,(zp false [5,51,57] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨(R Z983 u87 87),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1626,(zp true [19,26,28] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3595,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 8 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1122,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),Z1122,Z1122⟩,⟨Z2020,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z2020,Z2020⟩,⟨Z2893,(zp false [3,20,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z483 u26 26),(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z483 u26 26)⟩,⟨(R u90 Z1342 90),(zp true [11,31,59] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.2.1.1,(zp false [3,33] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [5,18,20] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z752,(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),Z752,Z752⟩,⟨(R Z1517 u94 94),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2485 u128 128),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z1000,(R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1000,Z1000⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,35,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2653 u56 56),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3637,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 41 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z1036 u92 92),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨bk107.1.1.2.2.2.1,(zp true [21,26,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R (zp true [7,13] [32] 0 0 (by decide)) u8 8) u72 72) u78 78),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z193 u72 72)⟩,⟨Z1154,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),Z1154,Z1154⟩,⟨(R u120 Z2092 120),(zp true [26,47,62] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u126 Z2989 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1397,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3271 64),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,31] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1582,(zp true [14,26,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.1.1,(zp false [18,24] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3517,(zp false [9,20,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 3 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1078,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z1078,Z1078⟩,⟨Z1882,(zp true [21,35,38] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u126 Z2778 126),(zp false [3,6,20] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u38 Z256 38),(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u38 Z256 38)⟩,⟨Z1201,(zp true [11,19,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2204,(zp true [31,38,47] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3047,(zp false [5,9,20] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1430,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1430,Z1430⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3339,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z927 90),(zp true [35,47] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1608,(zp true [14,47,59] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3572,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 4 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1105,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1105,Z1105⟩,⟨(R u38 Z1956 38),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u120 Z2873 120),(zp false [3,18,23] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨Z1254,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨bk107.1.2.2.1.1,(zp false [3,17] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z688,(zp true [21,31] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1488,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,30] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3417,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1632 64),(zp true [19,26,62] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3601,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(m.conC 1 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1128,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z1128,Z1128⟩,⟨Z2029,(zp true [26,28,31] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u90 Z499 90),(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u90 Z499 90)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(zp true [11,35,62] [] 0 0 (by decide)),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u126 (R Z3209 u94 94) 126),(zp false [5,18,30] [] 0 0 (by decide)),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z772,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z772,Z772⟩,⟨Z1527,(zp true [14,19,47] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.1.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3463,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1004,(R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1004,Z1004⟩,⟨Z1731,(zp true [19,41,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u120 Z2661 120),(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3652,(zp false [17,18,24] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 0 (by decide)),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R Z1040 u92 92),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1850,(zp true [21,28,35] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [20,30,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1158,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,31,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,6,9] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z567,(zp true [14,21] [16] 1 0 (by decide)),Z567,Z567⟩,⟨Z1404,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,51] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u64 (R Z3289 u56 56) 64),(zp false [5,23,53] [] 0 0 (by decide)),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [28,59] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1586,(zp true [14,28,31] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.2.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3525,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 2 (by decide)),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.1⟩,⟨Z1093,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),Z1093,Z1093⟩,⟨Z1887,(zp true [21,35,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2809 u56 56),(zp false [3,6,54] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R (R Z294 u72 72) u78 78)⟩,⟨Z1212,(zp true [11,21,26] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk43.2.1.1.1.1,(zp true [31,47,59] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3067,(zp false [5,9,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z618,(zp true [19,31] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R Z1434 u26 26),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2329,(zp false [6,30] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3372,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z957,(zp true [41,62] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1617,(zp true [19,21,28] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.1.1,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3581,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1109,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72),Z1109,Z1109⟩,⟨(R u38 Z1965 38),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u120 Z2882 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R Z352 u87 87)⟩,⟨(R Z1279 u26 26),(zp true [11,28,31] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,20] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [5,17,24] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [21,41] [16] 1 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1504,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1504,Z1504⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3433,(zp false [6,18,30] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z992,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z992,Z992⟩,⟨(R u64 Z1640 64),(zp true [19,28,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3613,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 62 3 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1137,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),Z1137,Z1137⟩,⟨Z2044,(zp true [26,31,41] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R Z2970 u26 26),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z512,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z512,Z512⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [11,41,59] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,6] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 Z3215 64),(zp false [5,20,24] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z809,(zp true [26,28] [16] 1 0 (by decide)),Z809,Z809⟩,⟨(R (R Z1542 u26 26) u62 62),(zp true [14,21,28] [] 0 0 (by decide)),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3488,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3488,Z3488⟩⟩,⟨⟨Z1008,(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1008,Z1008⟩,⟨(R Z1778 u102 102),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2667 120),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3660,(zp false [17,20,23] [] 0 0 (by decide)),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 37 5 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1021,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z1021,Z1021⟩,⟨Z1784,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1784,Z1784⟩,⟨Z2674,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2674,Z2674⟩⟩,⟨⟨Z182,(zb 63 2 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z182⟩,⟨(R Z1146 u94 94),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u38 Z2050 38),(zp true [26,35,62] [] 0 0 (by decide)),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u126 Z2978 126),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1371,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,20] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3255,(zp false [5,20,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(zp true [26,47] [16] 1 0 (by decide)),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1575,(zp true [14,21,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3496,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 1 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1063,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72),Z1063,Z1063⟩,⟨Z1862,(zp true [21,28,62] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2734,(zp false [3,5,20] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u72 72) u87 87),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1163,(zp true [11,14,31] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2175,(zp true [28,41,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z590 u16 16),(zp true [14,35] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1411 u92 92),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.2.1.1.1.1,(zp false [6,17] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3320,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z907 u26 26),(zp true [31,41] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1591,(zp true [14,31,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3547,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 2 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z1098,(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1098,Z1098⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2819 120),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1226 u8 8) u56 56),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨bk107.1.2.2.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3099 u128 128),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1467,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3380,(zp false [5,33,51] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨Z970,(zp true [59,62] [32] 0 1 (by decide)),Z970,Z970⟩,⟨(R Z1623 u87 87),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3587,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3587,Z3587⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 3 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1114,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1114,Z1114⟩,⟨Z2006,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z2006,Z2006⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [3,20,33] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z459,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z459⟩,⟨Z1293,(zp true [11,31,35] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [21,59] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u94 94),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2479,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3452,(zp false [6,23,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z997,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z997,Z997⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(zp true [19,31,59] [] 0 0 (by decide)),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R Z2650 u56 56),(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3619,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 3 (by decide)),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨Z1028,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),Z1028,Z1028⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,26,31] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z190 u72 72),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z190 u72 72)⟩,⟨Z1151,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1151,Z1151⟩,⟨Z2080,(zp true [26,41,59] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u126 (R u90 Z2985 90) 126),(zp false [3,30,39] [] 0 0 (by decide)),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1384,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨Z2294,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2294,Z2294⟩,⟨(R Z3262 u128 128),(zp false [5,20,57] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [26,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1579,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1579,Z1579⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3503,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,(zb 47 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1068,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z1068,Z1068⟩,⟨Z1876,(zp true [21,31,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [3,5,30] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨Z1167,(zp true [11,19,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2201,(zp true [28,59,62] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z604,(zp true [14,59] [16] 1 0 (by decide)),Z604,Z604⟩,⟨Z1421,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3326,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z923 90),(zp true [31,59] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1602,(zp true [14,38,59] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.2.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3553,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 0 (by decide)),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z1102,(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1102,Z1102⟩,⟨(R u38 Z1947 38),(zp true [21,47,62] [] 0 0 (by decide)),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u120 Z2869 120),(zp false [3,17,23] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [24,30,51] [] 0 0 (by decide)),(R Z321 u8 8)⟩,⟨(R u120 Z1242 120),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,28] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1473,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1473,Z1473⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp false [9,24] [40] 1 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3412,(zp false [6,9,23] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R Z984 u87 87),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1627,(zp true [19,26,31] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3596,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1124,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),Z1124,Z1124⟩,⟨Z2021,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2021,Z2021⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z484 u26 26),(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z484 u26 26)⟩,⟨(R u90 Z1343 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(zp false [5,18,23] [] 0 0 (by decide)),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z758,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z758,Z758⟩,⟨Z1518,(zp true [14,19,26] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,18] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3458,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z1001,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,35,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2654 u56 56),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3639,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 2 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R Z1037 u92 92),(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1833,(zp true [21,26,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.2.1.1.2.1,(zp false [51,54] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z194,(R (R (R (zp true [7,13] [32] 0 1 (by decide)) u8 8) u72 72) u78 78),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1155,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R (R Z2097 u72 72) u102 102),(zp true [28,31,35] [] 0 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1399,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1399,Z1399⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u64 Z3274 64),(zp false [5,23,33] [] 0 0 (by decide)),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1583,(zp true [14,26,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,(zp false [9,20,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 4 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z1089 u87 87),(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1884,(zp true [21,35,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2787,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u38 Z265 38),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u38 Z265 38)⟩,⟨Z1202,(zp true [11,19,59] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z2205,(zp true [31,38,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3052,(zp false [5,9,23] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z615 u92 92),(zp true [19,26] [16] 1 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1431,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1431,Z1431⟩,⟨bk109.1.2.1.1.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3351,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z932,(zp true [35,62] [32] 0 1 (by decide)),Z932,Z932⟩,⟨Z1610,(zp true [14,47,62] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3574,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 5 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨Z1106,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1106,Z1106⟩,⟨(R u38 Z1959 38),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u120 Z2876 120),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (zp true [7,62] [16] 0 0 (by decide)) u8 8) u72 72),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1275 u26 26),(zp true [11,26,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [5,17,18] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [21,35] [16] 1 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1489,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,33] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3418,(zp false [6,18,23] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z989,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨(R u64 Z1634 64),(zp true [19,28,31] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3602,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(m.conC 7 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1131,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),Z1131,Z1131⟩,⟨Z2032,(zp true [26,28,47] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2942,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),(zp true [11,59] [16] 1 0 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u90 Z501 90)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [11,38,47] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(zp false [5,18,53] [] 0 0 (by decide)),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z773,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z773,Z773⟩,⟨Z1533,(zp true [14,19,62] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3464,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1005,(R (R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1005,Z1005⟩,⟨(R u38 Z1742 38),(zp true [19,47,59] [] 0 0 (by decide)),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2662,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2662,Z2662⟩,⟨Z3653,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 1 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R Z1041 u92 92),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,(zp true [21,28,38] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [20,30,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1159,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z579,(zp true [14,21] [32] 0 1 (by decide)),Z579,Z579⟩,⟨(R Z1407 u92 92),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(zp false [5,54] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(zp false [5,23,54] [] 0 0 (by decide)),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z883,(zp true [28,59] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1587,(zp true [14,28,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3534,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 4 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R Z1094 u87 87),(R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1888,(zp true [21,38,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2810 u56 56),(zp false [3,9,20] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1222 u8 8),(zp true [11,21,28] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨bk43.1.2.2.2.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3070 64),(zp false [5,9,33] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1435 u26 26),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3373,(zp false [5,30,33] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z958,(zp true [41,62] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R Z1619 u87 87),(zp true [19,21,31] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3582,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 9 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨Z1110,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),Z1110,Z1110⟩,⟨(R u38 Z1966 38),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u120 Z2885 120),(zp false [3,20,23] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,14] [16] 1 0 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk1.2.2.2.2.2.1⟩,⟨(R u90 Z1281 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,23] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z696,(zp true [21,41] [32] 0 1 (by decide)),Z696,Z696⟩,⟨Z1506,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,54] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3434,(zp false [6,18,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z993,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z993,Z993⟩,⟨(R u64 Z1643 64),(zp true [19,31,35] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2626,(zp false [24,39] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3614,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,(zb 62 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z175⟩,⟨Z1140,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72),Z1140,Z1140⟩,⟨Z2046,(zp true [26,31,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R (R Z2971 u26 26) u62 62),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(zp true [11,41,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3216 64),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z810,(zp true [26,28] [32] 0 1 (by decide)),Z810,Z810⟩,⟨(R (R Z1545 u26 26) u62 62),(zp true [14,21,31] [] 0 0 (by decide)),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2505 49),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z1009,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1779 u102 102),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2669,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2669,Z2669⟩,⟨Z3671,(zp false [17,20,24] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 38 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1022,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z1022,Z1022⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2678,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2678,Z2678⟩⟩,⟨⟨Z187,(zb 63 3 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z187⟩,⟨(R Z1147 u94 94),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u38 Z2051 38),(zp true [26,38,41] [] 0 0 (by decide)),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1381,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1381,Z1381⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,23] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3258 u128 128),(zp false [5,20,51] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),(zp true [26,47] [32] 0 1 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1576,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1576,Z1576⟩,⟨bk113.1.1.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3498,(zp false [9,18,23] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 2 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z1064,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z1064,Z1064⟩,⟨Z1870,(zp true [21,31,35] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [3,5,23] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72) u87 87),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1164,(zp true [11,14,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2176,(zp true [28,41,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [14,41] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1418,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨bk109.1.2.2.1.2,(zp false [6,18] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3321,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z908 u26 26),(zp true [31,47] [16] 1 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1592,(zp true [14,31,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,54] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3548,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 3 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z1099,(R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1099,Z1099⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,41,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2821 120),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z300,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z300⟩,⟨(R (R Z1227 u8 8) u56 56),(zp true [11,21,47] [] 0 0 (by decide)),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk107.1.2.2.2.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1468,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [9,18] [40] 1 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3382,(zp false [5,33,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z971,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z971,Z971⟩,⟨(R Z1624 u87 87),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3589,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 2 (by decide)),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1115,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1115,Z1115⟩,⟨Z2017,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z2017,Z2017⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [3,20,39] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z472,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z472⟩,⟨Z1306,(zp true [11,31,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u126 Z3189 126),(zp false [5,17,53] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [21,62] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u94 94),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2482 u128 128),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3454,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z3454,Z3454⟩⟩,⟨⟨Z998,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z998,Z998⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(zp true [19,31,62] [] 0 0 (by decide)),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R Z2651 u56 56),(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3620,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 5 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1031,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,26,35] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z191,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z191⟩,⟨Z1152,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72),Z1152,Z1152⟩,⟨(R u120 Z2081 120),(zp true [26,41,62] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u90 Z2987 90),(zp false [3,30,54] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1385,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1385,Z1385⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3263,(zp false [5,23,24] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1580,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3505,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 1 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1076,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z1076,Z1076⟩,⟨Z1879,(zp true [21,31,59] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2773 120),(zp false [3,5,33] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z244,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z244⟩,⟨Z1168,(zp true [11,19,31] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2202,(zp true [31,35,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z609,(zp true [14,62] [16] 1 0 (by decide)),Z609,Z609⟩,⟨Z1422,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1422,Z1422⟩,⟨bk109.1.2.2.1.1,(zp false [6,23] [40] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3327,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z924 90),(zp true [31,62] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1604,(zp true [14,41,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3555,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 1 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.1⟩,⟨Z1103,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),Z1103,Z1103⟩,⟨(R u38 Z1950 38),(zp true [21,59,62] [] 0 0 (by decide)),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2870 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z322 u8 8),(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [24,30,53] [] 0 0 (by decide)),(R Z322 u8 8)⟩,⟨(R u120 Z1245 120),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [21,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1477,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3413,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1629 64),(zp true [19,26,47] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3598,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z141,(zb 59 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z141⟩,⟨Z1125,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),Z1125,Z1125⟩,⟨Z2022,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z2022,Z2022⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z485 u26 26),(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z485 u26 26)⟩,⟨(R u90 Z1353 90),(zp true [11,35,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z764,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z764,Z764⟩,⟨Z1521,(zp true [14,19,28] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.1.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3460,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1002,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1002,Z1002⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 Z2659 120),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3641,(zp false [17,18,20] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 3 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1038,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z1038,Z1038⟩,⟨Z1837,(zp true [21,26,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.2.1.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1156,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,31,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u126 (R u90 Z2991 90) 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1400,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1400,Z1400⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,30] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u64 Z3283 64),(zp false [5,23,39] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,47] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1584,(zp true [14,26,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2522,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2522,Z2522⟩,⟨Z3521,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 10 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨(R Z1090 u87 87),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1885,(zp true [21,35,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2801,(zp false [3,6,30] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u38 Z267 38),(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u72 72),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u38 Z267 38)⟩,⟨Z1203,(zp true [11,19,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z2206,(zp true [31,41,47] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u64 Z3063 64),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [19,26] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1432,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1432,Z1432⟩,⟨bk109.2.1.2.1.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3353,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z936,(zp true [38,59] [16] 1 0 (by decide)),Z936,Z936⟩,⟨Z1611,(zp true [14,59,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.2.2.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3575,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,(zb 54 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1107,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z1107,Z1107⟩,⟨(R u38 Z1962 38),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u120 Z2878 120),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1276 u26 26),(zp true [11,26,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [5,17,20] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R Z693 u16 16),(zp true [21,35] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1490,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,39] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3420,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),Z3420,Z3420⟩⟩,⟨⟨Z990,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),Z990,Z990⟩,⟨Z1636,(zp true [19,28,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3603,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z165,(zb 62 0 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z165⟩,⟨Z1133,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z1133,Z1133⟩,⟨Z2038,(zp true [26,28,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2946,(zp false [3,24,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z505 90),(zp true [11,59] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u90 Z505 90)⟩,⟨(R (R u90 Z1357 90) u92 92),(zp true [11,38,59] [] 0 0 (by decide)),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk43.2.2.1.1.1,(zp false [3,54] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3211,(zp false [5,18,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z774,(R (zp true [22,59] [16] 1 0 (by decide)) u87 87),Z774,Z774⟩,⟨(R Z1540 u26 26),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3465,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1006,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1006,Z1006⟩,⟨(R u38 Z1749 38),(zp true [19,47,62] [] 0 0 (by decide)),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u120 Z2665 120),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3654,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 2 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z1042,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z1042,Z1042⟩,⟨Z1856,(zp true [21,28,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [20,30,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1160,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,35,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [14,22] [16] 1 0 (by decide)) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1408 u92 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,9] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3317,(zp false [5,23,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z904 u26 26),(zp true [28,62] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1588,(zp true [14,28,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.1.2.1,(zp false [18,33] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3540,(zp false [9,30,54] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 5 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1095,(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1095,Z1095⟩,⟨Z1889,(zp true [21,38,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2815 120),(zp false [3,9,39] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [23,33,39] [] 0 0 (by decide)),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1223 u56 56),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3071 64),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R Z1436 u26 26),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 (R u38 Z2331 38) 45),(zp false [6,51] [40] 1 0 (by decide)),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3375,(zp false [5,30,51] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z959,(zp true [47,59] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R Z1620 u87 87),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨bk113.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3583,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 57 0 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.2⟩,⟨Z1111,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1111,Z1111⟩,⟨(R u38 Z1967 38),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [3,20,24] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1283 90),(zp true [11,28,47] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,24] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z697 u16 16),(zp true [21,47] [16] 1 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1507,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨Z2435,(zp false [9,57] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3437,(zp false [6,20,23] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z994,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),Z994,Z994⟩,⟨(R Z1646 u16 16),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2628,(zp false [24,51] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3615,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z176,(zb 62 5 (by decide)),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z176⟩,⟨(R Z1142 u94 94),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2047,(zp true [26,31,59] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R (R Z2972 u26 26) u62 62),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1361,(zp true [11,47,59] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3220 64),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z813,(zp true [26,31] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1572,(zp true [14,21,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3491,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1016,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1780 u102 102),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2671 120),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3672,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 38 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1025,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z1025,Z1025⟩,⟨Z1807,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1807,Z1807⟩,⟨Z2681,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z188 u72 72),(zb 63 5 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z188 u72 72)⟩,⟨Z1149,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1149,Z1149⟩,⟨Z2054,(zp true [26,38,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u126 Z2983 126),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1382,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,23] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3260 u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(zp true [26,59] [16] 1 0 (by decide)),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1577,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3500,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 5 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z1065,(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1065,Z1065⟩,⟨Z1874,(zp true [21,31,38] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72) u87 87),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk65.2.2.2.1.1⟩,⟨Z1165,(zp true [11,14,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2177,(zp true [28,47,59] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.1.1,(zp false [5,6,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z596,(zp true [14,47] [16] 1 0 (by decide)),Z596,Z596⟩,⟨Z1419,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3322,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z920 90),(zp true [31,47] [32] 0 1 (by decide)),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1599,(zp true [14,35,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3550,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 4 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1100,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1100,Z1100⟩,⟨(R Z1939 u102 102),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2839 u87 87),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z318,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z318⟩,⟨Z1238,(zp true [11,21,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk107.1.2.2.2.1.2,(zp true [47,59,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [21,26] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1471,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨bk109.2.2.1.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3388,(zp false [5,51,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z982,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z982,Z982⟩,⟨Z1625,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨bk49.2.1.1.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3591,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 59 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1119,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),Z1119,Z1119⟩,⟨Z2018,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z2018,Z2018⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [3,20,54] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z480 u26 26),(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z480 u26 26)⟩,⟨(R u90 Z1341 90),(zp true [11,31,47] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,30] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u126 Z3201 126),(zp false [5,17,54] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z750,(zp true [21,62] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R Z1516 u94 94),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2484 u128 128),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3455,(zp false [6,24,30] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨Z999,(R (R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u72 72) u78 78) u87 87),Z999,Z999⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,35,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2652,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2652,Z2652⟩,⟨Z3633,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1034,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z1034,Z1034⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,26,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z192 u72 72),(R (R (R (zp true [7,13] [16] 1 0 (by decide)) u8 8) u72 72) u78 78),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z192 u72 72)⟩,⟨Z1153,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1153,Z1153⟩,⟨(R u120 Z2083 120),(zp true [26,47,59] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u90 Z2988 90),(zp false [3,33,39] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1386,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1386,Z1386⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u64 Z3270 64),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,31] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1581,(zp true [14,26,28] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3506,(zp false [9,20,30] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 47 2 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1077,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z1077,Z1077⟩,⟨Z1881,(zp true [21,31,62] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [3,5,39] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z247,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z247⟩,⟨Z1172,(zp true [11,19,41] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2203,(zp true [31,35,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z612 u92 92),(zp true [14,62] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1423,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1423,Z1423⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3328,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z926 90),(zp true [35,38] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1605,(zp true [14,41,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3557,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 2 (by decide)),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z1104,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),Z1104,Z1104⟩,⟨(R u38 Z1955 38),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u120 Z2872 120),(zp false [3,17,39] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R Z323 u8 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3105,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u78 78),(zp true [21,31] [16] 1 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1487,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3415,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z986,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z986,Z986⟩,⟨Z1630,(zp true [19,26,59] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.2.1.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3599,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z161,(m.conC 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z161⟩,⟨Z1127,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1127,Z1127⟩,⟨Z2026,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z2026,Z2026⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,47] [16] 1 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [11,35,59] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,51] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z767,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Z767,Z767⟩,⟨Z1522,(zp true [14,19,31] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3462,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z1003,(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,41,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2660 120),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3651,(zp false [17,18,23] [] 0 0 (by decide)),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 5 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1849,(zp true [21,28,31] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.2.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [20,30,33] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1157,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [28,31,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2999,(zp false [3,39,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z565,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z565,Z565⟩,⟨Z1403,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk45.1.2.1.2.1,(zp false [5,51] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(zp false [5,23,51] [] 0 0 (by decide)),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1585,(zp true [14,26,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3524,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 5 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z1091 u87 87),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,(zp true [21,35,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2807,(zp false [3,6,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z268 u8 8),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z268 u8 8)⟩,⟨Z1206,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1206,Z1206⟩,⟨bk43.1.2.2.2.1.2,(zp true [31,41,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 Z3065 64),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [19,28] [16] 1 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1433,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1433,Z1433⟩,⟨(R u109 Z2328 109),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z941,(zp true [41,47] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1614,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1614,Z1614⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3578,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 3 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨Z1108,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),Z1108,Z1108⟩,⟨(R u38 Z1964 38),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u120 Z2879 120),(zp false [3,18,39] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1278 u26 26),(zp true [11,26,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [5,17,23] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [21,38] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1503,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3432,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z991,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨(R u64 Z1638 64),(zp true [19,28,59] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3604,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(m.conC 6 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1134,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1134,Z1134⟩,⟨Z2043,(zp true [26,28,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [11,41,47] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,54] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 Z3213 64),(zp false [5,20,23] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z776,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),Z776,Z776⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [14,21,26] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3467,(zp false [6,53,54] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z1007,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u72 72) u78 78),Z1007,Z1007⟩,⟨Z1755,(zp true [19,59,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u120 Z2666 120),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3656,(zp false [17,18,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 5 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z1044,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z1044,Z1044⟩,⟨Z1858,(zp true [21,28,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [20,33,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1161,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,35,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,6,18] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z587 u16 16),(zp true [14,28] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3318,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z905 u26 26),(zp true [28,62] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1589,(zp true [14,28,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3545,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 0 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1096,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1096,Z1096⟩,⟨Z1890,(zp true [21,38,59] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u120 Z2816 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [23,51,57] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),(zp true [11,21,35] [] 0 0 (by decide)),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨bk43.2.1.1.2.1.2,(zp true [35,41,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3076,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R Z1439 u26 26),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.2.1.2.2.2.2,(zp false [6,51] [46] 0 1 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3376,(zp false [5,30,53] [] 0 0 (by decide)),Z3376,Z3376⟩⟩,⟨⟨Z960,(zp true [47,62] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1621,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1621,Z1621⟩,⟨Z2575,(zp false [20,39] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨Z3585,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 57 1 (by decide)),(zp false [18,33,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1112,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),Z1112,Z1112⟩,⟨(R u38 Z1969 38),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1284 90),(zp true [11,28,59] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2241 107),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z724,(zp true [21,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1510,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1510,Z1510⟩,⟨(R Z2457 u16 16),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z995,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z995,Z995⟩,⟨Z1659,(zp true [19,31,41] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨Z2648,(zp false [24,53] [40] 1 0 (by decide)),Z2648,Z2648⟩,⟨Z3616,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z177,(zb 63 0 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z177⟩,⟨(R Z1143 u94 94),(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2048,(zp true [26,35,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u126 Z2973 126),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1362,(zp true [11,47,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3237,(zp false [5,20,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z822,(zp true [26,41] [16] 1 0 (by decide)),Z822,Z822⟩,⟨Z1573,(zp true [14,21,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3493,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3493,Z3493⟩⟩,⟨⟨Z1018,(R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72) u87 87),Z1018,Z1018⟩,⟨Z1781,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1781,Z1781⟩,⟨(R u120 Z2672 120),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3674,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
