import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30941 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 15419375140888) (lf 3589) (lf 3589)) (node (lf 14645746219) (lf 14591099689000) (lf 14645746219) (lf 14645746219)) (node (lf 5840188786643076100) (lf 28355622920) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 122479) (lf 14315683870756) (lf 122479) (lf 122479))) (node (node (lf 27824823943) (lf 13426116558906) (lf 27824823943) (lf 27824823943)) (node (lf 50684591) (lf 31483948) (lf 50684591) (lf 50684591)) (node (lf 11759150178274318) (lf 17620554285112) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 17345860153) (lf 13079533877290) (lf 17345860153) (lf 17345860153))) (node (node (lf 14868143221896) (lf 6767377047903256) (lf 14868143221896) (lf 14868143221896)) (node (lf 7664855577) (lf 13767269191726) (lf 7664855577) (lf 7664855577)) (node (lf 8670640303869078) (lf 7330599735944200) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 213273) (lf 8597655094587442) (lf 213273) (lf 213273))) (node (node (lf 86569) (lf 12528165345310) (lf 86569) (lf 86569)) (node (lf 17071675) (lf 15417615620150) (lf 17071675) (lf 17071675)) (node (lf 117349) (lf 12114507882516) (lf 117349) (lf 117349)) (node (lf 218447) (lf 8177093504442430) (lf 218447) (lf 218447)))) (node (node (node (lf 10228231) (lf 13423695911976) (lf 10228231) (lf 10228231)) (node (lf 6319525391) (lf 14591099693096) (lf 6319525391) (lf 6319525391)) (node (lf 60657287) (lf 28362962980) (lf 60657287) (lf 60657287)) (node (lf 33873517) (lf 8599302482993188) (lf 33873517) (lf 33873517))) (node (node (lf 4938833749578622995) (lf 26894725192) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8201201189) (lf 13769684058156) (lf 8201201189) (lf 8201201189)) (node (lf 25469519) (lf 15971289976900) (lf 25469519) (lf 25469519)) (node (lf 67499757) (lf 8599303288299562) (lf 67499757) (lf 67499757))) (node (node (lf 25677346447) (lf 6556820569615384) (lf 25677346447) (lf 25677346447)) (node (lf 5622748059043647512) (lf 24447577140) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 59093657) (lf 9020274242518024) (lf 59093657) (lf 59093657)) (node (lf 197927) (lf 9023990731434034) (lf 197927) (lf 197927))) (node (node (lf 14103628297) (lf 12528165349406) (lf 14103628297) (lf 14103628297)) (node (lf 16539167) (lf 7895068232945722) (lf 16539167) (lf 16539167)) (node (lf 62245541) (lf 17612083853332) (lf 62245541) (lf 62245541)) (node (lf 213345) (lf 9023445002147920) (lf 213345) (lf 213345)))) (node (node (node (lf 9291426234108932) (lf 26894700588) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 32124526247) (lf 7894516061208616) (lf 32124526247) (lf 32124526247)) (node (lf 31327621831) (lf 14524550246442) (lf 31327621831) (lf 31327621831)) (node (lf 33870385) (lf 8315628749348902) (lf 33870385) (lf 33870385))) (node (node (lf 55913107) (lf 6414433812757528) (lf 55913107) (lf 55913107)) (node (lf 5552520258781471780) (lf 15420836846636) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 109141) (lf 7328538151626760) (lf 109141) (lf 109141)) (node (lf 33878593) (lf 9019867294363696) (lf 33878593) (lf 33878593))) (node (node (lf 22051) (lf 7261195211407384) (lf 22051) (lf 22051)) (node (lf 8471737899) (lf 25801293876) (lf 8471737899) (lf 8471737899)) (node (lf 128715) (lf 11289068849166) (lf 128715) (lf 128715)) (node (lf 214327) (lf 8600954434801720) (lf 214327) (lf 214327))) (node (node (lf 23800924809) (lf 12803049026590) (lf 23800924809) (lf 23800924809)) (node (lf 13219822918814) (lf 14182002497600) (lf 13219822918814) (lf 13219822918814)) (node (lf 119401) (lf 8174478674646052) (lf 119401) (lf 119401)) (lf 216433))) (node (node (node (lf 13766483841670) (lf 25787400244) (lf 13766483841670) (lf 13766483841670)) (node (lf 8385998717799566) (lf 12530312829996) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 61710027) (lf 28366108720) (lf 61710027) (lf 61710027)) (node (lf 16271067733) (lf 6908254392180778) (lf 16271067733) (lf 16271067733))) (node (node (lf 6414433838244998) (lf 7892864646271000) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33201943223) (lf 7049404735319086) (lf 33201943223) (lf 33201943223)) (node (lf 36375) (lf 8174200038640648) (lf 36375) (lf 36375)) (node (lf 222127) (lf 8317829114798128) (lf 222127) (lf 222127))) (node (node (lf 5298136284355380230) (lf 14588961663000) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17205419664554) (lf 6768205708162102) (lf 17205419664554) (lf 17205419664554)) (node (lf 17622443339984) (lf 9021511998414862) (lf 17622443339984) (lf 17622443339984)) (node (lf 200005) (lf 17618526308412) (lf 200005) (lf 200005))) (node (node (lf 5370334616419582986) (lf 14177439094814) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954185905) (lf 14183087250504) (lf 25954185905) (lf 25954185905)) (node (lf 28628523) (lf 12254094320676) (lf 28628523) (lf 28628523)) (lf 210303)))) (node (node (node (node (lf 4650039322884967428) (lf 13423693290526) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14645746213) (lf 6556272961281064) (lf 14645746213) (lf 14645746213)) (node (lf 15696547384002) (lf 15352396292104) (lf 15696547384002) (lf 15696547384002)) (node (lf 56879) (lf 16789594470436) (lf 56879) (lf 56879))) (node (node (lf 73353) (lf 14594750326842) (lf 73353) (lf 73353)) (node (lf 7933291059) (lf 24447577132) (lf 7933291059) (lf 7933291059)) (node (lf 32132402831) (lf 29981968444) (lf 32132402831) (lf 32132402831)) (node (lf 6777679273082794040) (lf 16240641865770) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 81563) (lf 7471064494922776) (lf 81563) (lf 81563)) (node (lf 16257413687) (lf 14591905011758) (lf 16257413687) (lf 16257413687)) (node (lf 31765077) (lf 8316174478635016) (lf 31765077) (lf 31765077)) (node (lf 210207) (lf 14317562918962) (lf 210207) (lf 210207))) (node (node (lf 14103629349) (lf 21226346526) (lf 14103629349) (lf 14103629349)) (node (lf 8740691487) (lf 7895892329801782) (lf 8740691487) (lf 8740691487)) (node (lf 27576869) (lf 7330601346556948) (lf 27576869) (lf 27576869)) (node (lf 217429) (lf 8601230118017086) (lf 217429) (lf 217429)))) (node (node (node (lf 39654023) (lf 13425306530856) (lf 39654023) (lf 39654023)) (node (lf 14910510607) (lf 7471616398224424) (lf 14910510607) (lf 14910510607)) (node (lf 9816541705) (lf 15971281588260) (lf 9816541705) (lf 9816541705)) (node (lf 29151825) (lf 9023164218658852) (lf 29151825) (lf 29151825))) (node (node (lf 47001235) (lf 51179596) (lf 47001235) (lf 47001235)) (node (lf 15717393957) (lf 15418957791276) (lf 15717393957) (lf 15717393957)) (node (lf 25469513) (lf 16386402865235) (lf 25469513) (lf 25469513)) (node (lf 67237100) (lf 9023165023965226) (lf 67237100) (lf 67237100))) (node (node (lf 15281266963598) (lf 7471614250740760) (lf 15281266963598) (lf 15281266963598)) (node (lf 25952612009) (lf 13219120837684) (lf 25952612009) (lf 25952612009)) (node (lf 47643) (lf 8177086256685064) (lf 47643) (lf 47643)) (node (lf 197931) (lf 16242520913976) (lf 197931) (lf 197931))) (node (node (lf 14107824649) (lf 21226350622) (lf 14107824649) (lf 14107824649)) (node (lf 25954186911) (lf 15418152491066) (lf 25954186911) (lf 25954186911)) (node (lf 8601235784829092) (lf 6203878945082404) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 220075) (lf 9023585662327912) (lf 220075) (lf 220075)))) (node (node (node (lf 9293627408781830) (lf 30115938348) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 25681548967) (lf 7472853348814888) (lf 25681548967) (lf 25681548967)) (node (lf 31325522569) (lf 14525355555882) (lf 31325522569) (lf 31325522569)) (node (lf 12956659814027312) (lf 15965226039334) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 8139287) (lf 7469964983286808) (lf 8139287) (lf 8139287)) (node (lf 7664854567) (lf 30096277548) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523092) (lf 6485212726839304) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33878625) (lf 15966568216624) (lf 33878625) (lf 33878625))) (node (node (lf 13569907237) (lf 13764316401688) (lf 13569907237) (lf 13569907237)) (node (lf 8471205403) (lf 15420031537204) (lf 8471205403) (lf 8471205403)) (node (lf 25475669) (lf 11426507803662) (lf 25475669) (lf 25475669)) (node (lf 205113) (lf 9023441780922424) (lf 205113) (lf 205113))) (node (node (lf 31317117577) (lf 12803060560926) (lf 31317117577) (lf 31317117577)) (node (lf 8740698673) (lf 7473268886903872) (lf 8740698673) (lf 8740698673)) (node (lf 27562537) (lf 6274934884556836) (lf 27562537) (lf 27562537)) (lf 207221))) (node (node (node (lf 10615537167) (lf 26894700596) (lf 10615537167) (lf 10615537167)) (node (lf 90673) (lf 14179586563116) (lf 90673) (lf 90673)) (node (lf 14654151237) (lf 15972895346736) (lf 14654151237) (lf 14654151237)) (node (lf 13096641922902068) (lf 8385998030921770) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 6564361) (lf 12527360038936) (lf 6564361) (lf 6564361)) (node (lf 24608853655) (lf 7893829671742510) (lf 24608853655) (lf 24608853655)) (node (lf 114393) (lf 6907837511914504) (lf 114393) (lf 114393)) (node (lf 204041) (lf 8389847126954032) (lf 204041) (lf 204041))) (node (node (lf 5299825684776764422) (lf 11566092144670) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740173365) (lf 7894105623393334) (lf 8740173365) (lf 8740173365)) (node (lf 6381115388755739682) (lf 6274108103346196) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 211273) (lf 16795500060732) (lf 211273) (lf 211273))) (node (node (lf 5372024291182003210) (lf 7473264323501086) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25953923248) (lf 14596199980108) (lf 25953923248) (lf 25953923248)) (node (lf 65919723) (lf 8597240898675748) (lf 65919723) (lf 65919723)) (lf 217471)))) (node (node (node (node (lf 50930822) (lf 13426109218846) (lf 50930822) (lf 50930822)) (node (lf 6589011471) (lf 7471066642406440) (lf 6589011471) (lf 6589011471)) (node (lf 27038279) (lf 14522665423892) (lf 27038279) (lf 27038279)) (node (lf 32138698415) (lf 8598065532402724) (lf 32138698415) (lf 32138698415))) (node (node (lf 54878863) (lf 26222827584) (lf 54878863) (lf 54878863)) (node (lf 32529542323) (lf 24459111468) (lf 32529542323) (lf 32529542323)) (node (lf 8389164252630158) (lf 31197024316) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 63083) (lf 8316591358901290) (lf 63083) (lf 63083))) (node (node (lf 49102491) (lf 12802238998552) (lf 49102491) (lf 49102491)) (node (lf 8739121689) (lf 7895478939196462) (lf 8739121689) (lf 8739121689)) (node (lf 25473561) (lf 14311925774344) (lf 25473561) (lf 25473561)) (node (lf 205089) (lf 16791473518642) (lf 205089) (lf 205089))) (node (node (lf 7661178377) (lf 21237880862) (lf 7661178377) (lf 7661178377)) (node (lf 8471211551) (lf 13219123986490) (lf 8471211551) (lf 8471211551)) (node (lf 30722597) (lf 6697694961102868) (lf 30722597) (lf 30722597)) (node (lf 217431) (lf 8319481066606660) (lf 217431) (lf 217431)))) (node (node (node (lf 43851399) (lf 26216558632) (lf 43851399) (lf 43851399)) (node (lf 14914706959) (lf 7049678807921704) (lf 14914706959) (lf 14914706959)) (node (lf 11964549641) (lf 16797525927972) (lf 11964549641) (lf 11964549641)) (node (lf 29139505) (lf 9023988852385828) (lf 29139505) (lf 29139505))) (node (node (lf 11415071251) (lf 27680349251) (lf 11415071251) (lf 11415071251)) (node (lf 15719494197) (lf 14595394670636) (lf 15719494197) (lf 15719494197)) (node (lf 59089609) (lf 16386969361516) (lf 59089609) (lf 59089609)) (node (lf 26268052024430) (lf 9023577340828714) (lf 26268052024430) (lf 26268052024430))) (node (node (lf 25443865) (lf 7049676660438040) (lf 25443865) (lf 25443865)) (node (lf 13219017609368) (lf 14593515615284) (lf 13219017609368) (lf 13219017609368)) (node (lf 38427) (lf 9021511193108488) (lf 38427) (lf 38427)) (node (lf 216367) (lf 8175855748545592) (lf 216367) (lf 216367))) (node (node (lf 31317118629) (lf 21237884958) (lf 31317118629) (lf 31317118629)) (node (lf 25684700847) (lf 7895892866672698) (lf 25684700847) (lf 25684700847)) (node (lf 29150759) (lf 8174203796737060) (lf 29150759) (lf 29150759)) (lf 199017))) (node (node (node (lf 52761223) (lf 13425308103726) (lf 52761223) (lf 52761223)) (node (lf 32128196267) (lf 14591099705384) (lf 32128196267) (lf 32128196267)) (node (lf 8177095005538440) (lf 15965762922026) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 124531) (lf 8177090283216934) (lf 124531) (lf 124531))) (node (node (lf 41759383) (lf 6133646028722200) (lf 41759383) (lf 41759383)) (node (lf 5588619149531696150) (lf 13767268132910) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 16796599297220) (lf 7329637663262728) (lf 16796599297220) (lf 16796599297220)) (node (lf 67486401) (lf 17615841949744) (lf 67486401) (lf 67486401))) (node (node (lf 5263726380768838660) (lf 13764327936024) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 5660817894048289818) (lf 30089975860) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114383) (lf 8174888038719502) (lf 114383) (lf 114383)) (node (lf 201023) (lf 16243326221372) (lf 201023) (lf 201023))) (node (node (lf 31321313929) (lf 7472302250819614) (lf 31321313929) (lf 31321313929)) (node (lf 17071665) (lf 14594330372160) (lf 17071665) (lf 17071665)) (node (lf 31332864681) (lf 6908253586874404) (lf 31332864681) (lf 31332864681)) (lf 214393))) (node (node (node (lf 9505146765057542) (lf 30115938356) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 17064495) (lf 24441808940) (lf 17064495) (lf 17064495)) (node (lf 11688645606021706) (lf 16797529598002) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62071) (lf 7330604299346986) (lf 62071) (lf 62071))) (node (node (lf 5047131659050690568) (lf 20421040152) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 6697699689188502) (lf 12805196510254) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108231) (lf 8385581150655496) (lf 108231) (lf 108231)) (node (lf 203023) (lf 8601228238968880) (lf 203023) (lf 203023))) (node (node (lf 31048683143) (lf 7048440515153950) (lf 31048683143) (lf 31048683143)) (node (lf 11122667829094444) (lf 7472305472045110) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 117443) (lf 7329639273875476) (lf 117443) (lf 117443)) (node (lf 211277) (lf 17623358165052) (lf 211277) (lf 211277))) (node (node (lf 61430955) (lf 11979749611560) (lf 61430955) (lf 61430955)) (node (lf 34410426544) (lf 28485658700) (lf 34410426544) (lf 34410426544)) (node (lf 62772939) (lf 7331015810904100) (lf 62772939) (lf 62772939)) (lf 26212325400)))) (node (node (node (node (lf 18098693) (lf 14594742986782) (lf 18098693) (lf 18098693)) (node (lf 14911036967) (lf 13216704915496) (lf 14911036967) (lf 14911036967)) (node (lf 54366919) (lf 14523474927652) (lf 54366919) (lf 54366919)) (node (lf 32139484334) (lf 8317002870458404) (lf 32139484334) (lf 32139484334))) (node (node (lf 54878857) (lf 26222850112) (lf 54878857) (lf 54878857)) (node (lf 8202250803) (lf 14181197181996) (lf 8202250803) (lf 8202250803)) (node (lf 13040393805) (lf 34393335356) (lf 13040393805) (lf 13040393805)) (node (lf 128699) (lf 8317003675764778) (lf 128699) (lf 128699))) (node (node (lf 8140303) (lf 14176633776152) (lf 8140303) (lf 8140303)) (node (lf 8739115545) (lf 15416548180014) (lf 8739115545) (lf 8739115545)) (node (lf 59093717) (lf 17610473240584) (lf 59093717) (lf 59093717)) (node (lf 202021) (lf 8598067411450930) (lf 202021) (lf 202021))) (node (node (lf 6587435529) (lf 6767377853209630) (lf 6587435529) (lf 6587435529)) (node (lf 16545311) (lf 13219135520826) (lf 16545311) (lf 16545311)) (node (lf 61196997) (lf 13076581087252) (lf 61196997) (lf 61196997)) (node (lf 212315) (lf 8319482677219408) (lf 212315) (lf 212315)))) (node (node (node (lf 6977933276680327) (lf 24979724323) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23802500751) (lf 7050091124785192) (lf 23802500751) (lf 23802500751)) (node (lf 5911824443228325896) (lf 15972892725286) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33872465) (lf 6486041387098150) (lf 33872465) (lf 33872465))) (node (node (lf 9714463336047620) (lf 30115950688) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8201194005) (lf 28476217388) (lf 8201194005) (lf 8201194005)) (node (lf 109267) (lf 5991119685426184) (lf 109267) (lf 109267)) (node (lf 26267245665342) (lf 12668021796912) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 38679904286) (lf 7894101596861464) (lf 38679904286) (lf 38679904286)) (node (lf 13219017609368) (lf 25789759540) (lf 13219017609368) (lf 13219017609368)) (node (lf 114331) (lf 9023572777425928) (lf 114331) (lf 114331)) (node (lf 207153) (lf 9020280684969016) (lf 207153) (lf 207153))) (node (node (lf 24874667657) (lf 7893827524258846) (lf 24874667657) (lf 24874667657)) (node (lf 6768549873409182) (lf 7261750335934528) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 61197991) (lf 11704338502692) (lf 61197991) (lf 61197991)) (lf 205711))) (node (node (node (lf 44380809) (lf 26218131502) (lf 44380809) (lf 44380809)) (node (lf 32123997839) (lf 7895890450753576) (lf 32123997839) (lf 32123997839)) (node (lf 104011) (lf 16383600024618) (lf 104011) (lf 104011)) (node (lf 65922739) (lf 6274935689863210) (lf 65922739) (lf 65922739))) (node (node (lf 48049811) (lf 7048439709847576) (lf 48049811) (lf 48049811)) (node (lf 24878343831) (lf 15416541866030) (lf 24878343831) (lf 24878343831)) (node (lf 45639) (lf 6203875186985992) (lf 45639) (lf 45639)) (node (lf 206083) (lf 8598067143015472) (lf 206083) (lf 206083))) (node (node (lf 59855013) (lf 20432590872) (lf 59855013) (lf 59855013)) (node (lf 33738815147) (lf 27680349236) (lf 33738815147) (lf 33738815147)) (node (lf 34553049809) (lf 15962004813838) (lf 34553049809) (lf 34553049809)) (node (lf 211265) (lf 14319978842172) (lf 211265) (lf 211265))) (node (node (lf 8175441434724488) (lf 7261745772531742) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 17070641) (lf 15420031539272) (lf 17070641) (lf 17070641)) (node (lf 16042568028328) (lf 8385997225615396) (lf 16042568028328) (lf 16042568028328)) (lf 221561))) (node (node (node (lf 45956751) (lf 14182432414774) (lf 45956751) (lf 45956751)) (node (lf 17064489) (lf 19949612) (lf 17064489) (lf 17064489)) (node (lf 14918913551) (lf 15967641970232) (lf 14918913551) (lf 14918913551)) (node (lf 64868023) (lf 8175441552633898) (lf 64868023) (lf 64868023))) (node (node (lf 12664958429320) (lf 20432574488) (lf 12664958429320) (lf 12664958429320)) (node (lf 8668436978551958) (lf 7050091930091566) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 114327) (lf 7330462296989704) (lf 114327) (lf 114327)) (node (lf 198933) (lf 6697698987634738) (lf 198933) (lf 198933))) (node (node (lf 15829952975015) (lf 7892865451577374) (lf 15829952975015) (lf 15829952975015)) (node (lf 97855) (lf 7472855227863094) (lf 97855) (lf 97855)) (node (lf 124651) (lf 6274520420209684) (lf 124651) (lf 124651)) (node (lf 210255) (lf 17624163474492) (lf 210255) (lf 210255))) (node (node (lf 8200149547) (lf 13216704911400) (lf 8200149547) (lf 8200149547)) (node (lf 102083) (lf 15421648453716) (lf 102083) (lf 102083)) (node (lf 121453) (lf 8597653215539236) (lf 121453) (lf 121453)) (lf 13425302336536))))) (node (node (node (node (node (lf 5637) (lf 26212364312) (lf 5637) (lf 5637)) (node (lf 8200149541) (lf 15415736555560) (lf 8200149541) (lf 8200149541)) (node (lf 30791799493) (lf 29966235656) (lf 30791799493) (lf 30791799493)) (node (lf 56939) (lf 15964957603876) (lf 56939) (lf 56939))) (node (node (lf 27829018247) (lf 13770116599866) (lf 27829018247) (lf 27829018247)) (node (lf 50684585) (lf 12806265531436) (lf 50684585) (lf 50684585)) (node (lf 28105873095) (lf 17622164897848) (lf 28105873095) (lf 28105873095)) (node (lf 6777925770117435480) (lf 13491852310570) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14868143220872) (lf 7048852026711064) (lf 14868143220872) (lf 14868143220872)) (node (lf 16255315509) (lf 7261747920015406) (lf 16255315509) (lf 16255315509)) (node (lf 111193) (lf 6697693350490120) (lf 111193) (lf 111193)) (node (lf 214297) (lf 9019867562799154) (lf 214297) (lf 214297))) (node (node (lf 6587436581) (lf 12803044300830) (lf 6587436581) (lf 6587436581)) (node (lf 8740695599) (lf 24459122742) (lf 8740695599) (lf 8740695599)) (node (lf 28627557) (lf 6486176410133524) (lf 28627557) (lf 28627557)) (node (lf 211285) (lf 9021518440865854) (lf 211285) (lf 211285)))) (node (node (node (lf 10231303) (lf 22566168616) (lf 10231303) (lf 10231303)) (node (lf 14910510631) (lf 15415736559656) (lf 14910510631) (lf 14910510631)) (node (lf 8106588688450694) (lf 29973575716) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29153873) (lf 9021514951204900) (lf 29153873) (lf 29153873))) (node (node (lf 39660179) (lf 27700010060) (lf 39660179) (lf 39660179)) (node (lf 8201201173) (lf 25789759532) (lf 8201201173) (lf 8201201173)) (node (lf 13040392777) (lf 15972903735376) (lf 13040392777) (lf 13040392777)) (node (lf 65923821) (lf 9021515756511274) (lf 65923821) (lf 65923821))) (node (node (lf 25677344399) (lf 6767926803721240) (lf 25677344399) (lf 25677344399)) (node (lf 5624718865320142888) (lf 14180660309044) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 56988313) (lf 7331836686534664) (lf 56988313) (lf 56988313)) (node (lf 200999) (lf 13081412925496) (lf 200999) (lf 200999))) (node (node (lf 7663276553) (lf 12803044304926) (lf 7663276553) (lf 7663276553)) (node (lf 5730834862954798110) (lf 13768891338810) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 64342725) (lf 8175850916707348) (lf 64342725) (lf 64342725)) (node (lf 215393) (lf 9023582441102416) (lf 215393) (lf 215393)))) (node (node (node (lf 9293625257364484) (lf 51157036) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 25682075279) (lf 13216719601704) (lf 25682075279) (lf 25682075279)) (node (lf 31327621829) (lf 15349183967274) (lf 31327621829) (lf 31327621829)) (node (lf 27566641) (lf 8175441015762982) (lf 27566641) (lf 27566641))) (node (node (lf 55915157) (lf 6555171302161432) (lf 55915157) (lf 55915157)) (node (lf 5552520258781471764) (lf 27680349228) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 15725791765) (lf 5851894024521736) (lf 15725791765) (lf 15725791765)) (node (lf 66145) (lf 13080339183664) (lf 66145) (lf 66145))) (node (node (lf 26147) (lf 7472301445513240) (lf 26147) (lf 26147)) (node (lf 8202774059) (lf 26863505460) (lf 8202774059) (lf 8202774059)) (node (lf 104091) (lf 8174063404992526) (lf 104091) (lf 104091)) (node (lf 219447) (lf 9023166903013432) (lf 219447) (lf 219447))) (node (node (lf 31319216805) (lf 7260783699850270) (lf 31319216805) (lf 31319216805)) (node (lf 13150432353438) (lf 14594320930880) (lf 13150432353438) (lf 13150432353438)) (node (lf 31773285) (lf 8315216164049956) (lf 31773285) (lf 31773285)) (lf 218023))) (node (node (node (lf 11279883) (lf 26222821428) (lf 11279883) (lf 11279883)) (node (lf 8386960926004366) (lf 12805191785516) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31461054146) (lf 29976721456) (lf 31461054146) (lf 31461054146)) (node (lf 16271059509) (lf 7330466860392490) (lf 16271059509) (lf 16271059509))) (node (node (lf 78361) (lf 11565304664088) (lf 78361) (lf 78361)) (node (lf 24878337687) (lf 12530318601262) (lf 24878337687) (lf 24878337687)) (node (lf 60951) (lf 6204150064894984) (lf 60951) (lf 60951)) (node (lf 198921) (lf 8388197859500080) (lf 198921) (lf 198921))) (node (node (lf 5299825684777029154) (lf 15413595389976) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17205419664538) (lf 12806270252086) (lf 17205419664538) (lf 17205419664538)) (node (lf 52837) (lf 8600948797657102) (lf 52837) (lf 52837)) (node (lf 202053) (lf 15970863194172) (lf 202053) (lf 202053))) (node (node (lf 5372024291182269986) (lf 14589757528094) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34544647865) (lf 7895894745720904) (lf 34544647865) (lf 34544647865)) (node (lf 29152811) (lf 7330603494040612) (lf 29152811) (lf 29152811)) (lf 211867)))) (node (node (node (node (lf 75399) (lf 26213902366) (lf 75399) (lf 75399)) (node (lf 89647) (lf 6767379195386920) (lf 89647) (lf 89647)) (node (lf 30657317570) (lf 15972884860936) (lf 30657317570) (lf 30657317570)) (node (lf 29138479) (lf 17614231336996) (lf 29138479) (lf 29138479))) (node (node (lf 90767) (lf 15419384053818) (lf 90767) (lf 90767)) (node (lf 25146779283) (lf 14180660309036) (lf 25146779283) (lf 25146779283)) (node (lf 8389164252632262) (lf 28374507580) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6777925770114281528) (lf 16378081343530) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 79507) (lf 7893276963134488) (lf 79507) (lf 79507)) (node (lf 7664849433) (lf 15416541878318) (lf 7664849433) (lf 7664849433)) (node (lf 23374361) (lf 9019861925654536) (lf 23374361) (lf 23374361)) (node (lf 217375) (lf 15966836652082) (lf 217375) (lf 217375))) (node (node (lf 7663276583) (lf 14177439078430) (lf 7663276583) (lf 7663276583)) (node (lf 17071663) (lf 14592988194870) (lf 17071663) (lf 17071663)) (node (lf 28625477) (lf 8597238751192084) (lf 28625477) (lf 28625477)) (node (lf 221525) (lf 9023580025183294) (lf 221525) (lf 221525)))) (node (node (node (lf 43848327) (lf 13426111840296) (lf 43848327) (lf 43848327)) (node (lf 8468057615) (lf 7893828866436136) (lf 8468057615) (lf 8468057615)) (node (lf 14112034313) (lf 15972892200996) (lf 14112034313) (lf 14112034313)) (node (lf 29151793) (lf 8390120394250276) (lf 29151793) (lf 29151793))) (node (node (lf 47003283) (lf 14596229081166) (lf 47003283) (lf 47003283)) (node (lf 15717393941) (lf 25801293868) (lf 15717393941) (lf 15717393941)) (node (lf 30253883081) (lf 17623358165075) (lf 30253883081) (lf 30253883081)) (node (lf 65661164) (lf 8390121199556650) (lf 65661164) (lf 65661164))) (node (node (lf 15281266961550) (lf 7893826718952472) (lf 15281266961550) (lf 15281266961550)) (node (lf 25952611993) (lf 13768878748724) (lf 25952611993) (lf 25952611993)) (node (lf 42571) (lf 8317823746088968) (lf 42571) (lf 42571)) (node (lf 199979) (lf 16379960391736) (lf 199979) (lf 199979))) (node (node (lf 23800925861) (lf 14177439082526) (lf 23800925861) (lf 23800925861)) (node (lf 25954184879) (lf 24995993658) (lf 25954184879) (lf 25954184879)) (node (lf 118375) (lf 6485353923890212) (lf 118375) (lf 118375)) (node (lf 200035) (lf 9023997979191400) (lf 200035) (lf 200035)))) (node (node (node (lf 9293627408781828) (lf 51179564) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 23533014671) (lf 7895065817026600) (lf 23533014671) (lf 23533014671)) (node (lf 31329723081) (lf 14526160865322) (lf 31329723081) (lf 31329723081)) (node (lf 12956659814015024) (lf 16240104994854) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 14430743) (lf 7892177451498520) (lf 14430743) (lf 14430743)) (node (lf 8470687271) (lf 12530312833070) (lf 8470687271) (lf 8470687271)) (node (lf 6128982939130169364) (lf 11288263542792) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33878593) (lf 16241447172144) (lf 33878593) (lf 33878593))) (node (node (lf 5262036981152760836) (lf 7261744967225368) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16525325867) (lf 26875039796) (lf 16525325867) (lf 16525325867)) (node (lf 25475661) (lf 11701385712654) (lf 25475661) (lf 25475661)) (node (lf 212283) (lf 9023579219876920) (lf 212283) (lf 212283))) (node (node (lf 24876765833) (lf 7050089782607902) (lf 24876765833) (lf 24876765833)) (node (lf 17071677) (lf 7895481355115584) (lf 17071677) (lf 17071677)) (node (lf 16267907625) (lf 6486041118662692) (lf 16267907625) (lf 16267907625)) (lf 203659))) (node (node (node (lf 9502945590383622) (lf 51157044) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 8737021485) (lf 14591904996396) (lf 8737021485) (lf 8737021485)) (node (lf 5984586550283113540) (lf 16246162642992) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 64349909) (lf 8597104265027626) (lf 64349909) (lf 64349909))) (node (node (lf 14955029) (lf 12802238994456) (lf 14955029) (lf 14955029)) (node (lf 33199842983) (lf 12530330135598) (lf 33199842983) (lf 33199842983)) (node (lf 111303) (lf 7330049980126216) (lf 111303) (lf 111303)) (node (lf 206089) (lf 8600953361059888) (lf 206089) (lf 206089))) (node (node (lf 24607806119) (lf 6415121812836382) (lf 24607806119) (lf 24607806119)) (node (lf 8740173357) (lf 12806281786422) (lf 8740173357) (lf 8740173357)) (node (lf 118501) (lf 6485214337452052) (lf 118501) (lf 118501)) (node (lf 213321) (lf 17620136927292) (lf 213321) (lf 213321))) (node (node (lf 31590276779) (lf 14177450105886) (lf 31590276779) (lf 31590276779)) (node (lf 17618139967664) (lf 15420836846668) (lf 17618139967664) (lf 17618139967664)) (node (lf 62248651) (lf 9019453366887460) (lf 62248651) (lf 62248651)) (lf 219519)))) (node (node (node (node (lf 9703941) (lf 13770109259806) (lf 9703941) (lf 9703941)) (node (lf 14911036971) (lf 7893279110618152) (lf 14911036971) (lf 14911036971)) (node (lf 19172871) (lf 15346766466084) (lf 19172871) (lf 19172871)) (node (lf 32139496654) (lf 9020278000614436) (lf 32139496654) (lf 32139496654))) (node (node (lf 90761) (lf 14182435036224) (lf 90761) (lf 90761)) (node (lf 32528492178) (lf 13219120837676) (lf 32528492178) (lf 32528492178)) (node (lf 8389164117101710) (lf 31730751548) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 63035) (lf 9020278805920810) (lf 63035) (lf 63035))) (node (node (lf 79509) (lf 13214557431832) (lf 79509) (lf 79509)) (node (lf 16257413685) (lf 14179597589550) (lf 16257413685) (lf 16257413685)) (node (lf 31765065) (lf 15961199507464) (lf 31765065) (lf 31765065)) (node (lf 206113) (lf 17616110385202) (lf 206113) (lf 206113))) (node (node (lf 14107824679) (lf 11978409008158) (lf 14107824679) (lf 14107824679)) (node (lf 16545335) (lf 7261199774810170) (lf 16545335) (lf 16545335)) (node (lf 26511909) (lf 7331013663420436) (lf 26511909) (lf 26511909)) (node (lf 218455) (lf 9023168513626180) (lf 218455) (lf 218455)))) (node (node (node (lf 52240007) (lf 26218093612) (lf 52240007) (lf 52240007)) (node (lf 5444222897855681550) (lf 7471891276133416) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14112033289) (lf 14522670142502) (lf 14112033289) (lf 14112033289)) (node (lf 33872489) (lf 6204154091426854) (lf 33872489) (lf 33872489))) (node (node (lf 11415071237) (lf 27700031566) (lf 11415071237) (lf 11415071237)) (node (lf 7664323093) (lf 15420031537196) (lf 7664323093) (lf 7664323093)) (node (lf 30119664840) (lf 17624163474515) (lf 30119664840) (lf 30119664840)) (node (lf 26268052024382) (lf 12255704933424) (lf 26268052024382) (lf 26268052024382))) (node (node (lf 25461279) (lf 12802243720216) (lf 25461279) (lf 25461279)) (node (lf 25818393768) (lf 15418152481844) (lf 25818393768) (lf 25818393768)) (node (lf 63003) (lf 8319473013542920) (lf 63003) (lf 63003)) (node (lf 198961) (lf 8316593237949496) (lf 198961) (lf 198961))) (node (node (lf 24876765863) (lf 6556821374921758) (lf 24876765863) (lf 24876765863)) (node (lf 25684700831) (lf 14593525065786) (lf 25684700831) (lf 25684700831)) (node (lf 62771943) (lf 6204153822991396) (lf 62771943) (lf 62771943)) (lf 207209))) (node (node (node (lf 22722974343) (lf 13426113413166) (lf 22722974343) (lf 22722974343)) (node (lf 32123999887) (lf 15415736571944) (lf 32123999887) (lf 32123999887)) (node (lf 8177644761352328) (lf 15971283161130) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 30729779) (lf 8389845784776742) (lf 30729779) (lf 30729779))) (node (node (lf 40185479) (lf 11565286838296) (lf 40185479) (lf 40185479)) (node (lf 5588619561984085014) (lf 23373834286) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 14872050501780) (lf 8174062599686152) (lf 14872050501780) (lf 14872050501780)) (node (lf 67485888) (lf 6909217270168624) (lf 67485888) (lf 67485888))) (node (node (lf 5263726381305709572) (lf 14176633788440) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5660817893911712794) (lf 31496244) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 114335) (lf 8315625528123406) (lf 114335) (lf 114335)) (node (lf 203071) (lf 16380765699132) (lf 203071) (lf 203071))) (node (node (lf 6486041818646664) (lf 7894514719031326) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8740172337) (lf 15418964099136) (lf 8740172337) (lf 8740172337)) (node (lf 31333140680) (lf 7330466055086116) (lf 31333140680) (lf 31333140680)) (lf 215971))) (node (node (node (lf 41754247) (lf 51179572) (lf 41754247) (lf 41754247)) (node (lf 8737020457) (lf 24979728428) (lf 8737020457) (lf 8737020457)) (node (lf 11688645606021700) (lf 29978818616) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 31780407) (lf 8315766725174314) (lf 31780407) (lf 31780407))) (node (node (lf 24870465173) (lf 14176633772056) (lf 24870465173) (lf 24870465173)) (node (lf 8668436978558118) (lf 7471892081439790) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126675) (lf 6486037360566280) (lf 126675) (lf 126675)) (node (lf 204047) (lf 9023440707180592) (lf 204047) (lf 204047))) (node (node (lf 24607805063) (lf 11566098436126) (lf 24607805063) (lf 24607805063)) (node (lf 11122667829094444) (lf 7894517940256822) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 120551) (lf 8596276678510612) (lf 120551) (lf 120551)) (node (lf 212301) (lf 16386939738172) (lf 212301) (lf 212301))) (node (node (lf 61437099) (lf 22562232360) (lf 61437099) (lf 61437099)) (node (lf 35395) (lf 30096277580) (lf 35395) (lf 35395)) (node (lf 62772907) (lf 8175440747327524) (lf 62772907) (lf 62772907)) (lf 13423691717656)))) (node (node (node (node (lf 18106885) (lf 15419376713758) (lf 18106885) (lf 18106885)) (node (lf 8468585999) (lf 13766462826536) (lf 8468585999) (lf 8468585999)) (node (lf 52792967) (lf 15348108648484) (lf 52792967) (lf 52792967)) (node (lf 32138435758) (lf 8177090014781476) (lf 32138435758) (lf 32138435758))) (node (node (lf 27963497608) (lf 26894702664) (lf 27963497608) (lf 27963497608)) (node (lf 7664330277) (lf 14593515615276) (lf 7664330277) (lf 7664330277)) (node (lf 21274189) (lf 34415116348) (lf 21274189) (lf 21274189)) (node (lf 65922747) (lf 8177090820087850) (lf 65922747) (lf 65922747))) (node (node (lf 8138255) (lf 14588952209432) (lf 8138255) (lf 8138255)) (node (lf 16257413673) (lf 12806265531444) (lf 16257413673) (lf 16257413673)) (node (lf 56994505) (lf 7331424369671176) (lf 56994505) (lf 56994505)) (node (lf 204069) (lf 9020279879662642) (lf 204069) (lf 204069))) (node (node (lf 14105727525) (lf 7048852832017438) (lf 14105727525) (lf 14105727525)) (node (lf 8470158879) (lf 13768879804474) (lf 8470158879) (lf 8470158879)) (node (lf 61196965) (lf 14313536387092) (lf 61196965) (lf 61196965)) (node (lf 218459) (lf 8389851421921360) (lf 218459) (lf 218459)))) (node (node (node (lf 70153) (lf 24982090796) (lf 70153) (lf 70153)) (node (lf 32124526251) (lf 13216708067368) (lf 32124526251) (lf 32124526251)) (node (lf 5912387943877872648) (lf 14523476500522) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33872433) (lf 12116923801638) (lf 33872433) (lf 33872433))) (node (node (lf 9716662359303172) (lf 5921852599843864) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 15719492133) (lf 30089975852) (lf 15719492133) (lf 15719492133)) (node (lf 108227) (lf 6694807132445704) (lf 108227) (lf 108227)) (node (lf 131713) (lf 8175442357940272) (lf 131713) (lf 131713))) (node (node (lf 38679904280) (lf 12802255254552) (lf 38679904280) (lf 38679904280)) (node (lf 25818386584) (lf 14182002491444) (lf 25818386584) (lf 25818386584)) (node (lf 108235) (lf 5992632319232014) (lf 108235) (lf 108235)) (node (lf 212277) (lf 9020693001832504) (lf 212277) (lf 212277))) (node (node (lf 31321313959) (lf 12528182651934) (lf 31321313959) (lf 31321313959)) (node (lf 13219823971502) (lf 7472856570040384) (lf 13219823971502) (lf 13219823971502)) (node (lf 62770855) (lf 6696735035905060) (lf 62770855) (lf 62770855)) (lf 211313))) (node (node (node (lf 52769417) (lf 26220194868) (lf 52769417) (lf 52769417)) (node (lf 32128196239) (lf 14591109146664) (lf 32128196239) (lf 32128196239)) (node (lf 20748875) (lf 16795916888106) (lf 20748875) (lf 20748875)) (node (lf 125557) (lf 6486041923969066) (lf 125557) (lf 125557))) (node (node (lf 41758343) (lf 11565293129752) (lf 41758343) (lf 41758343)) (node (lf 33200369331) (lf 23385368622) (lf 33200369331) (lf 33200369331)) (node (lf 61017) (lf 6485350165793800) (lf 61017) (lf 61017)) (node (lf 207763) (lf 7331842055243824) (lf 207763) (lf 207763))) (node (node (lf 59855013) (lf 7473263518194712) (lf 59855013) (lf 59855013)) (node (lf 25145726619) (lf 15421642156084) (lf 25145726619) (lf 25145726619)) (node (lf 30257295568) (lf 16236883769358) (lf 30257295568) (lf 30257295568)) (node (lf 215361) (lf 15969252575292) (lf 215361) (lf 215361))) (node (node (lf 8175442375036040) (lf 7472852006637598) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 33849917) (lf 26875041864) (lf 33849917) (lf 33849917)) (node (lf 31333126312) (lf 8597103459721252) (lf 31333126312) (lf 31333126312)) (lf 199555))) (node (node (node (lf 54345359) (lf 14594749278262) (lf 54345359) (lf 54345359)) (node (lf 10700453750265896) (lf 27669325868) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 11759150178276422) (lf 15972897443896) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 33215335606) (lf 8316179042037802) (lf 33215335606) (lf 33215335606))) (node (node (lf 14863981684872) (lf 11977603701784) (lf 14863981684872) (lf 14863981684872)) (node (lf 94777) (lf 7261198164197422) (lf 94777) (lf 94777)) (node (lf 126663) (lf 8174887233413128) (lf 126663) (lf 126663)) (node (lf 205077) (lf 7331017689952306) (lf 205077) (lf 205077))) (node (node (lf 15828877659782) (lf 11566109970462) (lf 15828877659782) (lf 15828877659782)) (node (lf 8740697655) (lf 7895067696074806) (lf 8740697655) (lf 8740697655)) (node (lf 120515) (lf 11702191019028) (lf 120515) (lf 120515)) (node (lf 213327) (lf 17624968783932) (lf 213327) (lf 213327))) (node (node (lf 14642600491) (lf 13766462822440) (lf 14642600491) (lf 14642600491)) (node (lf 104131) (lf 15346490689544) (lf 104131) (lf 104131)) (node (lf 28628557) (lf 9019865683750948) (lf 28628557) (lf 28628557)) (lf 13426107645976))))) (node (node (node (node (node (lf 5639) (lf 13422887981086) (lf 5639) (lf 5639)) (node (lf 14642600485) (lf 22580058152) (lf 14642600485) (lf 14642600485)) (node (lf 28506688194) (lf 14311926571016) (lf 28506688194) (lf 28506688194)) (node (lf 56935) (lf 16239836559396) (lf 56935) (lf 56935))) (node (node (lf 27829026447) (lf 26221254714) (lf 27829026447) (lf 27829026447)) (node (lf 25816292520) (lf 13218583964716) (lf 25816292520) (lf 25816292520)) (node (lf 32132931275) (lf 29980392508) (lf 32132931275) (lf 32132931275)) (node (lf 6777925770117435448) (lf 14316489177130) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 79387) (lf 11977609993240) (lf 79387) (lf 79387)) (node (lf 8739122729) (lf 7895066622332974) (lf 8739122729) (lf 8739122729)) (node (lf 25473621) (lf 7331012052807688) (lf 25473621) (lf 25473621)) (node (lf 218393) (lf 13080607619122) (lf 218393) (lf 218393))) (node (node (lf 7661178405) (lf 13215362734110) (lf 7661178405) (lf 7661178405)) (node (lf 8740695583) (lf 7473267544726582) (lf 8740695583) (lf 8740695583)) (node (lf 30724709) (lf 12251946837012) (lf 30724709) (lf 30724709)) (node (lf 212309) (lf 8600955240108094) (lf 212309) (lf 212309)))) (node (node (node (lf 18632199) (lf 26216523816) (lf 18632199) (lf 18632199)) (node (lf 8468059663) (lf 22580062248) (lf 8468059663) (lf 8468059663)) (node (lf 102985) (lf 14527769911332) (lf 102985) (lf 102985)) (node (lf 29153841) (lf 8319476771639332) (lf 29153841) (lf 29153841))) (node (node (lf 40708755) (lf 28505319500) (lf 40708755) (lf 40708755)) (node (lf 15719492147) (lf 14182002491436) (lf 15719492147) (lf 15719492147)) (node (lf 21273161) (lf 16385220598864) (lf 21273161) (lf 21273161)) (node (lf 67496685) (lf 8319477576945706) (lf 67496685) (lf 67496685))) (node (node (lf 15277104901262) (lf 7049401782529048) (lf 15277104901262) (lf 15277104901262)) (node (lf 5624718865320136728) (lf 15417615608884) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 47691) (lf 8176261622958088) (lf 47691) (lf 47691)) (node (lf 202023) (lf 14318368225336) (lf 202023) (lf 202023))) (node (node (lf 14107828777) (lf 13215362738206) (lf 14107828777) (lf 14107828777)) (node (lf 25954186935) (lf 14181197191226) (lf 25954186935) (lf 25954186935)) (node (lf 64342693) (lf 9023162071175188) (lf 64342693) (lf 64342693)) (node (lf 217441) (lf 8390129521055848) (lf 217441) (lf 217441)))) (node (node (node (lf 9293627404848132) (lf 27700010028) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32128197295) (lf 13766463885352) (lf 32128197295) (lf 32128197295)) (node (lf 28104297097) (lf 28364535850) (lf 28104297097) (lf 28104297097)) (node (lf 33858097) (lf 13078997006374) (lf 33858097) (lf 33858097))) (node (node (lf 28494080658) (lf 7047752515075096) (lf 28494080658) (lf 28494080658)) (node (lf 5552519983500118036) (lf 15421642156076) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 6128983214411523140) (lf 5992631513925640) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66113) (lf 13492657616944) (lf 66113) (lf 66113))) (node (node (lf 84517) (lf 7894513913724952) (lf 84517) (lf 84517)) (node (lf 16524801587) (lf 14183076237364) (lf 16524801587) (lf 16524801587)) (node (lf 128667) (lf 8314800894396430) (lf 128667) (lf 128667)) (node (lf 220471) (lf 8390123078604856) (lf 220471) (lf 220471))) (node (node (lf 24874666633) (lf 7471889933956126) (lf 24874666633) (lf 24874666633)) (node (lf 98881) (lf 15418957797440) (lf 98881) (lf 98881)) (node (lf 31773257) (lf 8596691142857764) (lf 31773257) (lf 31773257)) (lf 219505))) (node (node (node (lf 19682827) (lf 26862446627) (lf 19682827) (lf 19682827)) (node (lf 8386960926002318) (lf 13767268129836) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 10891859525) (lf 15352406777904) (lf 10891859525) (lf 10891859525)) (node (lf 15729994293) (lf 8174891796815914) (lf 15729994293) (lf 15729994293))) (node (node (lf 6565385) (lf 11977602127896) (lf 6565385) (lf 6565385)) (node (lf 33200369319) (lf 7260510969424942) (lf 33200369319) (lf 33200369319)) (node (lf 12041175985327126) (lf 11700580406280) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 200969) (lf 9021516561817648) (lf 200969) (lf 200969))) (node (node (lf 5299825134215644166) (lf 11566090047518) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17205419660442) (lf 7260786921075766) (lf 17205419660442) (lf 17205419660442)) (node (lf 54885) (lf 5992633124538388) (lf 54885) (lf 54885)) (node (lf 206149) (lf 16245742149692) (lf 206149) (lf 206149))) (node (node (lf 5372023466279846922) (lf 15414394394654) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34544647857) (lf 14595404113992) (lf 34544647857) (lf 34544647857)) (node (lf 6525512327493358634) (lf 8315765919867940) (lf 6525512327493358634) (lf 6525512327493358634)) (lf 213375)))) (node (node (node (node (lf 99975) (lf 13424767036446) (lf 99975) (lf 99975)) (node (lf 6589011495) (lf 7048854174194728) (lf 6589011495) (lf 6589011495)) (node (lf 101959) (lf 14522663851022) (lf 101959) (lf 101959)) (node (lf 29152847) (lf 8175853064191012) (lf 29152847) (lf 29152847))) (node (node (lf 107151) (lf 26221277242) (lf 107151) (lf 107151)) (node (lf 32664022707) (lf 14592978742316) (lf 32664022707) (lf 32664022707)) (node (lf 7825252091006094) (lf 29985120316) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6777925769845846072) (lf 16790399776810) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 95899) (lf 11977621527576) (lf 95899) (lf 95899)) (node (lf 16255315497) (lf 23385380910) (lf 16255315497) (lf 16255315497)) (node (lf 25473609) (lf 13074970474504) (lf 25473609) (lf 25473609)) (node (lf 218399) (lf 16241715607602) (lf 218399) (lf 218399))) (node (node (lf 6587436553) (lf 14589757511710) (lf 6587436553) (lf 6587436553)) (node (lf 17071647) (lf 15417621921846) (lf 17071647) (lf 17071647)) (node (lf 28625445) (lf 9019451219403796) (lf 28625445) (lf 28625445)) (node (lf 210263) (lf 9023992342046782) (lf 210263) (lf 210263)))) (node (node (node (lf 52236935) (lf 14182428744744) (lf 52236935) (lf 52236935)) (node (lf 14914706983) (lf 12529524829224) (lf 14914706983) (lf 14914706983)) (node (lf 14114132549) (lf 16246159497252) (lf 14114132549) (lf 14114132549)) (node (lf 33873489) (lf 8601226628356132) (lf 33873489) (lf 33873489))) (node (node (lf 7400970914441363) (lf 15420862808142) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8202250789) (lf 26863505452) (lf 8202250789) (lf 8202250789)) (node (lf 54894281) (lf 17623379935336) (lf 54894281) (lf 54894281)) (node (lf 67234028) (lf 8601227433662506) (lf 67234028) (lf 67234028))) (node (node (lf 7824008685366414) (lf 12527377345560) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 24878338713) (lf 24984450100) (lf 24878338713) (lf 24878338713)) (node (lf 63059) (lf 8388192490790920) (lf 63059) (lf 63059)) (node (lf 203051) (lf 16792278825016) (lf 203051) (lf 203051))) (node (node (lf 24874667685) (lf 14589757515806) (lf 24874667685) (lf 24874667685)) (node (lf 25954184863) (lf 7473268081597498) (lf 25954184863) (lf 25954184863)) (node (lf 27577927) (lf 11429460593700) (lf 27577927) (lf 27577927)) (lf 202083))) (node (node (node (lf 40178311) (lf 26218096686) (lf 40178311) (lf 40178311)) (node (lf 32123999911) (lf 13766475419688) (lf 32123999911) (lf 32123999911)) (node (lf 8177645701663940) (lf 14527771484202) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12956659812966448) (lf 16377544472614) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 14433815) (lf 10878109891608) (lf 14433815) (lf 14433815)) (node (lf 15986880039) (lf 12805191788590) (lf 15986880039) (lf 15986880039)) (node (lf 32940337813) (lf 6696318960945160) (lf 32940337813) (lf 32940337813)) (node (lf 17345856065) (lf 16378886649904) (lf 17345856065) (lf 17345856065))) (node (node (lf 5263726381306497570) (lf 7472851201331224) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 7932237339) (lf 27669338164) (lf 7932237339) (lf 7932237339)) (node (lf 24422989) (lf 8315213211259918) (lf 24422989) (lf 24422989)) (node (lf 203069) (lf 9023991536740408) (lf 203069) (lf 203069))) (node (node (lf 31321318057) (lf 13215365890078) (lf 31321318057) (lf 31321318057)) (node (lf 8740696625) (lf 14182013508672) (lf 8740696625) (lf 8740696625)) (node (lf 6489412817325690920) (lf 12116655366180) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 211321))) (node (node (node (lf 9505146761122822) (lf 27700010036) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 12869165) (lf 15416541862956) (lf 12869165) (lf 12869165)) (node (lf 11687544482993220) (lf 16247773255728) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 64342741) (lf 9019316733239338) (lf 64342741) (lf 64342741))) (node (node (lf 7656974857) (lf 13214557427736) (lf 7656974857) (lf 7656974857)) (node (lf 25683644055) (lf 6768204634420270) (lf 25683644055) (lf 25683644055)) (node (lf 126681) (lf 8174474916549640) (lf 126681) (lf 126681)) (node (lf 208137) (lf 9023165829271600) (lf 208137) (lf 208137))) (node (node (lf 23532490375) (lf 6555859302240286) (lf 23532490375) (lf 23532490375)) (node (lf 8202775085) (lf 7050093003833398) (lf 8202775085) (lf 8202775085)) (node (lf 120549) (lf 11289874155540) (lf 120549) (lf 120549)) (node (lf 214345) (lf 16248963387452) (lf 214345) (lf 214345))) (node (node (lf 48848043) (lf 14589766969374) (lf 48848043) (lf 48848043)) (node (lf 34410429624) (lf 27680349260) (lf 34410429624) (lf 34410429624)) (node (lf 62248619) (lf 12666411184164) (lf 62248619) (lf 62248619)) (lf 221567)))) (node (node (node (node (lf 18092549) (lf 26213914654) (lf 18092549) (lf 18092549)) (node (lf 8468586023) (lf 11979769011240) (lf 8468586023) (lf 8468586023)) (node (lf 27041351) (lf 14522669618212) (lf 27041351) (lf 27041351)) (node (lf 32139496622) (lf 7331840444631076) (lf 32139496622) (lf 32139496622))) (node (node (lf 107145) (lf 14594751899712) (lf 107145) (lf 107145)) (node (lf 32529540754) (lf 13768878748716) (lf 32529540754) (lf 32529540754)) (node (lf 107089) (lf 31733897276) (lf 107089) (lf 107089)) (node (lf 128755) (lf 7331841249937450) (lf 128755) (lf 128755))) (node (node (lf 78996) (lf 13764315342872) (lf 78996) (lf 78996)) (node (lf 16255314473) (lf 7895891256059950) (lf 16255314473) (lf 16255314473)) (node (lf 23368217) (lf 16236078462984) (lf 23368217) (lf 23368217)) (node (lf 198949) (lf 8175854943239218) (lf 198949) (lf 198949))) (node (node (lf 14103629321) (lf 6415534129699870) (lf 14103629321) (lf 14103629321)) (node (lf 8471207455) (lf 7472306008916026) (lf 8471207455) (lf 8471207455)) (node (lf 62247653) (lf 8316176089247764) (lf 62247653) (lf 62247653)) (node (lf 221527) (lf 8601230923323460) (lf 221527) (lf 221527)))) (node (node (node (lf 43855495) (lf 51144748) (lf 43855495) (lf 43855495)) (node (lf 23802500775) (lf 7894103744345128) (lf 23802500775) (lf 23802500775)) (node (lf 14114132489) (lf 15348109172774) (lf 14114132489) (lf 14114132489)) (node (lf 28627537) (lf 11704606938150) (lf 28627537) (lf 28627537))) (node (node (lf 11422413333) (lf 15421668114516) (lf 11422413333) (lf 11422413333)) (node (lf 15718443557) (lf 26875039788) (lf 15718443557) (lf 15718443557)) (node (lf 108115) (lf 17624188387438) (lf 108115) (lf 108115)) (node (lf 26268052020286) (lf 8315767530480688) (lf 26268052020286) (lf 26268052020286))) (node (node (lf 25461273) (lf 7260782894543896) (lf 25461273) (lf 25461273)) (node (lf 25818393752) (lf 24995984436) (lf 25818393752) (lf 25818393752)) (node (lf 12182188888462362) (lf 8389841758244872) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 201009) (lf 8386961982651448) (lf 201009) (lf 201009))) (node (node (lf 23800925833) (lf 6767927609027614) (lf 23800925833) (lf 23800925833)) (node (lf 25684696735) (lf 15418158792762) (lf 25684696735) (lf 25684696735)) (node (lf 64869095) (lf 6274522567693348) (lf 64869095) (lf 64869095)) (lf 209257))) (node (node (node (lf 27017941639) (lf 14182430317614) (lf 27017941639) (lf 27017941639)) (node (lf 25681546895) (lf 22580074536) (lf 25681546895) (lf 25681546895)) (node (lf 8177645701663880) (lf 16240641877546) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64349875) (lf 9023164487094310) (lf 64349875) (lf 64349875))) (node (node (lf 48050839) (lf 6555858496933912) (lf 48050839) (lf 48050839)) (node (lf 25684176563) (lf 14179586566190) (lf 25684176563) (lf 25684176563)) (node (lf 16796599297172) (lf 8314800089090056) (lf 16796599297172) (lf 16796599297172)) (node (lf 197891) (lf 8175854674803760) (lf 197891) (lf 197891))) (node (node (lf 86181) (lf 14588952221720) (lf 86181) (lf 86181)) (node (lf 25684698795) (lf 14596199980084) (lf 25684698795) (lf 25684698795)) (node (lf 115297) (lf 8316175283941390) (lf 115297) (lf 115297)) (node (lf 207167) (lf 16793084132412) (lf 207167) (lf 207167))) (node (node (lf 8175442375036068) (lf 13215377424414) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17070649) (lf 14183076239432) (lf 17070649) (lf 17070649)) (node (lf 31333140648) (lf 8174890991509540) (lf 31333140648) (lf 31333140648)) (lf 217465))) (node (node (node (lf 45948551) (lf 13425310200886) (lf 45948551) (lf 45948551)) (node (lf 12868137) (lf 25786607660) (lf 12868137) (lf 12868137)) (node (lf 106063) (lf 14525359225912) (lf 106063) (lf 106063)) (node (lf 60983) (lf 12667216490538) (lf 60983) (lf 60983))) (node (node (lf 24870464137) (lf 14588952205336) (lf 24870464137) (lf 24870464137)) (node (lf 8668436978558102) (lf 7894104549651502) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 108183) (lf 12112897269768) (lf 108183) (lf 108183)) (node (lf 206095) (lf 9023578146135088) (lf 206095) (lf 206095))) (node (node (lf 31052357287) (lf 7259546749259806) (lf 31052357287) (lf 31052357287)) (node (lf 21723557161004) (lf 13218598649910) (lf 21723557161004) (lf 21723557161004)) (node (lf 124647) (lf 9018489146722324) (lf 124647) (lf 124647)) (node (lf 216397) (lf 16799258171452) (lf 216397) (lf 216397))) (node (node (lf 31455796395) (lf 12529507522600) (lf 31455796395) (lf 31455796395)) (node (lf 36419) (lf 14596209420366) (lf 36419) (lf 36419)) (node (lf 65918635) (lf 8316178236731428) (lf 65918635) (lf 65918635)) (lf 26212329496)))) (node (node (node (node (lf 69127) (lf 26213937182) (lf 69127) (lf 69127)) (node (lf 14911036943) (lf 22568527912) (lf 14911036943) (lf 14911036943)) (node (lf 60661447) (lf 15348377084964) (lf 60661447) (lf 60661447)) (node (lf 16455422287022) (lf 8317827504185380) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 75283) (lf 14183106911304) (lf 75283) (lf 75283)) (node (lf 7664330261) (lf 15418152481836) (lf 7664330261) (lf 7664330261)) (node (lf 13040393801) (lf 34418262076) (lf 13040393801) (lf 13040393801)) (node (lf 65918651) (lf 8317828309491754) (lf 65918651) (lf 65918651))) (node (node (lf 16530959) (lf 15413589075992) (lf 16530959) (lf 16530959)) (node (lf 16257413657) (lf 13218583964724) (lf 16257413657) (lf 16257413657)) (node (lf 56994457) (lf 8175849306094600) (lf 56994457) (lf 56994457)) (node (lf 207141) (lf 9023166097707058) (lf 207141) (lf 207141))) (node (node (lf 7661177353) (lf 7259959066123294) (lf 7661177353) (lf 7661177353)) (node (lf 16543279) (lf 7261749530628154) (lf 16543279) (lf 16543279)) (node (lf 64346853) (lf 16237689075732) (lf 64346853) (lf 64346853)) (node (lf 207763) (lf 9023170124238928) (lf 207763) (lf 207763)))) (node (node (node (lf 9804452357) (lf 26221245484) (lf 9804452357) (lf 9804452357)) (node (lf 25682075303) (lf 7261197358891048) (lf 25682075303) (lf 25682075303)) (node (lf 5912387943877871624) (lf 15348110221354) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28615217) (lf 7330466323521574) (lf 28615217) (lf 28615217))) (node (node (lf 9716666117399556) (lf 10878089968664) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 15719492117) (lf 31496236) (lf 15719492117) (lf 15719492117)) (node (lf 124627) (lf 7328125834763272) (lf 124627) (lf 124627)) (node (lf 66169) (lf 8316179847344176) (lf 66169) (lf 66169))) (node (node (lf 18979) (lf 7050088977301528) (lf 18979) (lf 18979)) (node (lf 95803) (lf 14594320924724) (lf 95803) (lf 95803)) (node (lf 128723) (lf 6203738553337870) (lf 128723) (lf 128723)) (node (lf 210231) (lf 9021517635559480) (lf 210231) (lf 210231))) (node (node (lf 31317118601) (lf 6768202486936606) (lf 31317118601) (lf 31317118601)) (node (lf 13219823971486) (lf 7895069038252096) (lf 13219823971486) (lf 13219823971486)) (node (lf 64868007) (lf 6907841270010916) (lf 64868007) (lf 64868007)) (lf 213361))) (node (node (node (lf 52777609) (lf 26221245492) (lf 52777609) (lf 52777609)) (node (lf 6697148857535630) (lf 15415742873640) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28088907) (lf 17620550615082) (lf 28088907) (lf 28088907)) (node (lf 16271074901) (lf 12117460672554) (lf 16271074901) (lf 16271074901))) (node (node (lf 48053911) (lf 7259545943953432) (lf 48053911) (lf 48053911)) (node (lf 25684176551) (lf 6556823522405422) (lf 25684176551) (lf 25684176551)) (node (lf 45591) (lf 11425702497288) (lf 45591) (lf 45591)) (node (lf 218023) (lf 8317004481071152) (lf 218023) (lf 218023))) (node (node (lf 116901) (lf 14176644799512) (lf 116901) (lf 116901)) (node (lf 33737762475) (lf 28485658676) (lf 33737762475) (lf 33737762475)) (node (lf 34418834648) (lf 16374323247118) (lf 34418834648) (lf 34418834648)) (node (lf 220481) (lf 16244131530812) (lf 220481) (lf 220481))) (node (node (lf 8175442375035016) (lf 7895064474849310) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 17068593) (lf 7473269960645704) (lf 17068593) (lf 17068593)) (node (lf 31332602024) (lf 9019315927932964) (lf 31332602024) (lf 31332602024)) (lf 201607))) (node (node (node (lf 54353551) (lf 15419383005238) (lf 54353551) (lf 54353551)) (node (lf 25950510761) (lf 28476205100) (lf 25950510761) (lf 25950510761)) (node (lf 11757088458443790) (lf 16247775352888) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 17345866345) (lf 8597654020845610) (lf 17345866345) (lf 17345866345))) (node (node (lf 14868143221908) (lf 6415533324393496) (lf 14868143221908) (lf 14868143221908)) (node (lf 8739122741) (lf 7894516866514990) (lf 8739122741) (lf 8739122741)) (node (lf 102039) (lf 8315624722817032) (lf 102039) (lf 102039)) (node (lf 206101) (lf 8316180115779634) (lf 206101) (lf 206101))) (node (node (lf 15829951401606) (lf 11978407434270) (lf 15829951401606) (lf 15829951401606)) (node (lf 8740697647) (lf 13768354467894) (lf 8740697647) (lf 8740697647)) (node (lf 124611) (lf 7330051590738964) (lf 124611) (lf 124611)) (node (lf 215375) (lf 7331843934292030) (lf 215375) (lf 215375))) (node (node (lf 8199099941) (lf 22568523816) (lf 8199099941) (lf 8199099941)) (node (lf 100933) (lf 14522662278152) (lf 100933) (lf 100933)) (node (lf 28613165) (lf 13078728570916) (lf 28613165) (lf 28613165)) (lf 26212341784))))) (node (node (node (node (node (lf 34315) (lf 26213898270) (lf 34315) (lf 34315)) (node (lf 14645748269) (lf 11979751185448) (lf 14645748269) (lf 14645748269)) (node (lf 30654171842) (lf 14527762571272) (lf 30654171842) (lf 30654171842)) (node (lf 56911) (lf 16377276037156) (lf 56911) (lf 56911))) (node (node (lf 14179607584390) (lf 14182433463354) (lf 14179607584390) (lf 14179607584390)) (node (lf 91699) (lf 13768341875756) (lf 91699) (lf 91699)) (node (lf 32132931215) (lf 28371355708) (lf 32132931215) (lf 32132931215)) (node (lf 6777925770117427256) (lf 15965762910250) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 15482395) (lf 7259958260816920) (lf 15482395) (lf 15482395)) (node (lf 8739122713) (lf 13767280726062) (lf 8739122713) (lf 8739122713)) (node (lf 23374409) (lf 8175436989231112) (lf 23374409) (lf 23374409)) (node (lf 220441) (lf 13492926052402) (lf 220441) (lf 220441))) (node (node (lf 5513169417) (lf 13765120645150) (lf 5513169417) (lf 5513169417)) (node (lf 17071671) (lf 14180671331382) (lf 17071671) (lf 17071671)) (node (lf 27576901) (lf 6697282644239380) (lf 27576901) (lf 27576901)) (node (lf 214357) (lf 9023167708319806) (lf 214357) (lf 214357)))) (node (node (node (lf 37556871) (lf 13424769657896) (lf 37556871) (lf 37556871)) (node (lf 14914706987) (lf 7049403930012712) (lf 14914706987) (lf 14914706987)) (node (lf 14112034373) (lf 15352403632164) (lf 14112034373) (lf 14112034373)) (node (lf 33873513) (lf 8389845516341284) (lf 33873513) (lf 33873513))) (node (node (lf 47000211) (lf 30115938380) (lf 47000211) (lf 47000211)) (node (lf 7126927893) (lf 14594320924716) (lf 7126927893) (lf 7126927893)) (node (lf 25469517) (lf 17622171189328) (lf 25469517) (lf 25469517)) (node (lf 67237108) (lf 8389846321647658) (lf 67237108) (lf 67237108))) (node (node (lf 15281266963606) (lf 7260508016634904) (lf 15281266963606) (lf 15281266963606)) (node (lf 5624718865319612440) (lf 24459111476) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 63069) (lf 8316999112361992) (lf 63069) (lf 63069)) (node (lf 207143) (lf 15967641958456) (lf 207143) (lf 207143))) (node (node (lf 14105727497) (lf 13765120649246) (lf 14105727497) (lf 14105727497)) (node (lf 25954186927) (lf 14593515624506) (lf 25954186927) (lf 25954186927)) (node (lf 60132005) (lf 5992772710976548) (lf 60132005) (lf 60132005)) (node (lf 218465) (lf 9023448223373416) (lf 218465) (lf 218465)))) (node (node (node (lf 4758337233296296964) (lf 28505319468) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32124526223) (lf 7261747114709032) (lf 32124526223) (lf 32124526223)) (node (lf 31329718981) (lf 29975148586) (lf 31329718981) (lf 31329718981)) (node (lf 12956659814027344) (lf 14315952306214) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 77335) (lf 10878098357272) (lf 77335) (lf 77335)) (node (lf 93751) (lf 28485658668) (lf 93751) (lf 93751)) (node (lf 6128138514200037396) (lf 6203737748031496) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33866305) (lf 14317294483504) (lf 33866305) (lf 33866305))) (node (node (lf 7125357093) (lf 13214572118040) (lf 7125357093) (lf 7125357093)) (node (lf 8471209515) (lf 14595394670644) (lf 8471209515) (lf 8471209515)) (node (lf 17209720673434) (lf 9018488341415950) (lf 17209720673434) (lf 17209720673434)) (node (lf 201017) (lf 8601229312710712) (lf 201017) (lf 201017))) (node (node (lf 31321313957) (lf 7894102402167838) (lf 31321313957) (lf 31321313957)) (node (lf 8740698681) (lf 25801300032) (lf 8740698681) (lf 8740698681)) (node (lf 31773225) (lf 9018903611069476) (lf 31773225) (lf 31773225)) (lf 205173))) (node (node (node (lf 73231) (lf 26862454324) (lf 73231) (lf 73231)) (node (lf 8386960790473870) (lf 23373831212) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14651005509) (lf 15971284734000) (lf 14651005509) (lf 14651005509)) (node (lf 13096848487663668) (lf 8315629286219818) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 7656975881) (lf 20414748696) (lf 7656975881) (lf 7656975881)) (node (lf 25683650215) (lf 7471617203530798) (lf 25683650215) (lf 25683650215)) (node (lf 111315) (lf 6696731277808648) (lf 111315) (lf 111315)) (node (lf 201993) (lf 8319478382252080) (lf 201993) (lf 201993))) (node (node (lf 5299825683971458054) (lf 6133646834028574) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17205014647962) (lf 7471893155181622) (lf 17205014647962) (lf 17205014647962)) (node (lf 54887) (lf 6203739358644244) (lf 54887) (lf 54887)) (node (lf 209221) (lf 16383181627452) (lf 209221) (lf 209221))) (node (node (lf 5372024290913567754) (lf 21237897246) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34544644785) (lf 15420037840968) (lf 34544644785) (lf 34544644785)) (node (lf 62773995) (lf 8386134664569892) (lf 62773995) (lf 62773995)) (lf 215423)))) (node (node (node (node (lf 99987) (lf 13425303909406) (lf 99987) (lf 99987)) (node (lf 8468586027) (lf 7259960408300584) (lf 8468586027) (lf 8468586027)) (node (lf 20746823) (lf 15349176627214) (lf 20746823) (lf 20746823)) (node (lf 29138479) (lf 8316590553594916) (lf 29138479) (lf 29138479))) (node (node (lf 54861449) (lf 13770118172736) (lf 54861449) (lf 54861449)) (node (lf 25012299410) (lf 15417615608876) (lf 25012299410) (lf 25012299410)) (node (lf 8389164252632206) (lf 31193878588) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 128635) (lf 17615036643370) (lf 128635) (lf 128635))) (node (node (lf 41760403) (lf 12527360043032) (lf 41760403) (lf 41760403)) (node (lf 16255315481) (lf 7473266470984750) (lf 16255315481) (lf 16255315481)) (node (lf 31769177) (lf 13487288907784) (lf 31769177) (lf 31769177)) (node (lf 203041) (lf 16379155085362) (lf 203041) (lf 203041))) (node (node (lf 14105727527) (lf 15414394378270) (lf 14105727527) (lf 14105727527)) (node (lf 8471211567) (lf 7050093540704314) (lf 8471211567) (lf 8471211567)) (node (lf 30722629) (lf 12664263700500) (lf 30722629) (lf 30722629)) (node (lf 214359) (lf 8317831799152708) (lf 214359) (lf 214359)))) (node (node (node (lf 39657095) (lf 15419379335208) (lf 39657095) (lf 39657095)) (node (lf 14910508559) (lf 6768203829113896) (lf 14910508559) (lf 14910508559)) (node (lf 10890807817) (lf 16247770109988) (lf 10890807817) (lf 10890807817)) (node (lf 33873457) (lf 9023439096567844) (lf 33873457) (lf 33873457))) (node (node (lf 76309) (lf 27680349219) (lf 76309) (lf 76309)) (node (lf 8202250773) (lf 14183076237356) (lf 8202250773) (lf 8202250773)) (node (lf 59089615) (lf 17623383081064) (lf 59089615) (lf 59089615)) (node (lf 33873471) (lf 9023439901874218) (lf 33873471) (lf 33873471))) (node (node (lf 17055257) (lf 6768201681630232) (lf 17055257) (lf 17055257)) (node (lf 25952604825) (lf 14181197182004) (lf 25952604825) (lf 25952604825)) (node (lf 63051) (lf 8599298724896776) (lf 63051) (lf 63051)) (node (lf 207147) (lf 17616915691576) (lf 207147) (lf 207147))) (node (node (lf 22726658697) (lf 15414394382366) (lf 22726658697) (lf 22726658697)) (node (lf 25954180767) (lf 14181208202298) (lf 25954180767) (lf 25954180767)) (node (lf 27577895) (lf 7329778860313636) (lf 27577895) (lf 27577895)) (lf 207203))) (node (node (node (lf 44372615) (lf 13424771230766) (lf 44372615) (lf 44372615)) (node (lf 25681548943) (lf 14178781272104) (lf 25681548943) (lf 25681548943)) (node (lf 7614145052117128) (lf 15352405205034) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12956659544530992) (lf 17614499772454) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 40185491) (lf 11565284741144) (lf 40185491) (lf 40185491)) (node (lf 5588619561984091158) (lf 13217510221870) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32939281045) (lf 6907425195051016) (lf 32939281045) (lf 32939281045)) (node (lf 33866305) (lf 16791205083184) (lf 33866305) (lf 33866305))) (node (node (lf 5263725831013024772) (lf 7895063669542936) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5660817894048293914) (lf 28476217396) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 115423) (lf 12113702576142) (lf 115423) (lf 115423)) (node (lf 207165) (lf 15968447265852) (lf 207165) (lf 207165))) (node (node (lf 31319216777) (lf 7261196016713758) (lf 31319216777) (lf 31319216777)) (node (lf 17071673) (lf 7895893671979072) (lf 17071673) (lf 17071673)) (node (lf 31333388969) (lf 6697147352768548) (lf 31333388969) (lf 31333388969)) (lf 213369))) (node (node (node (lf 9505146765057546) (lf 28505319476) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 12869161) (lf 23385365548) (lf 12869161) (lf 12869161)) (node (lf 11688643994620996) (lf 29977245746) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 32946899156) (lf 12254899627050) (lf 32946899156) (lf 32946899156))) (node (node (lf 14955017) (lf 13764315338776) (lf 14955017) (lf 14955017)) (node (lf 33201942183) (lf 7049679613228078) (lf 33201942183) (lf 33201942183)) (node (lf 111255) (lf 8315212405953544) (lf 111255) (lf 111255)) (node (lf 197903) (lf 8390122004863024) (lf 197903) (lf 197903))) (node (node (lf 24606232199) (lf 6766965536346142) (lf 24606232199) (lf 24606232199)) (node (lf 8740170285) (lf 13218587115574) (lf 8740170285) (lf 8740170285)) (node (lf 124645) (lf 6696320571557908) (lf 124645) (lf 124645)) (node (lf 216393) (lf 16386402865212) (lf 216393) (lf 216393))) (node (node (lf 31455796395) (lf 15414400696350) (lf 31455796395) (lf 31455796395)) (node (lf 34410429616) (lf 15421642156108) (lf 34410429616) (lf 34410429616)) (node (lf 65920747) (lf 6697697108586532) (lf 65920747) (lf 65920747)) (lf 13421544225816)))) (node (node (node (node (lf 9710085) (lf 14182426123294) (lf 9710085) (lf 9710085)) (node (lf 6589009423) (lf 12804386482216) (lf 6589009423) (lf 6589009423)) (node (lf 20745735) (lf 15347303339044) (lf 20745735) (lf 20745735)) (node (lf 16455422287022) (lf 8176265381054500) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 107185) (lf 15419385626688) (lf 107185) (lf 107185)) (node (lf 16655125669522) (lf 24984450092) (lf 16655125669522) (lf 16655125669522)) (node (lf 10892384841) (lf 32807643196) (lf 10892384841) (lf 10892384841)) (node (lf 128747) (lf 8176266186360874) (lf 128747) (lf 128747))) (node (node (lf 81439) (lf 20421044248) (lf 81439) (lf 81439)) (node (lf 16255314457) (lf 14591914453038) (lf 16255314457) (lf 16255314457)) (node (lf 31765017) (lf 16373517940744) (lf 31765017) (lf 31765017)) (node (lf 199973) (lf 8316592432643122) (lf 199973) (lf 199973))) (node (node (lf 7663276581) (lf 6556271619103774) (lf 7663276581) (lf 7663276581)) (node (lf 16545327) (lf 7894518477127738) (lf 16545327) (lf 16545327)) (node (lf 64344805) (lf 8597651068055572) (lf 64344805) (lf 64344805)) (node (lf 210267) (lf 9023580830489668) (lf 210267) (lf 210267)))) (node (node (node (lf 52252295) (lf 26220194860) (lf 52252295) (lf 52252295)) (node (lf 25682075307) (lf 12804402738216) (lf 25682075307) (lf 25682075307)) (node (lf 5912387943877872708) (lf 15349182918694) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28627505) (lf 8315216432485414) (lf 28627505) (lf 28627505))) (node (node (lf 11422411269) (lf 28505337940) (lf 11422411269) (lf 11422411269)) (node (lf 15718443541) (lf 27669338156) (lf 15718443541) (lf 15718443541)) (node (lf 43603) (lf 5780013451320328) (lf 43603) (lf 43603)) (node (lf 26268050971710) (lf 9019454977500208) (lf 26268050971710) (lf 26268050971710))) (node (node (lf 38671498264) (lf 7471889128649752) (lf 38671498264) (lf 38671498264)) (node (lf 24878076056) (lf 13769684058164) (lf 24878076056) (lf 24878076056)) (node (lf 128735) (lf 9023160460562440) (lf 128735) (lf 128735)) (node (lf 203057) (lf 8598068216757304) (lf 203057) (lf 203057))) (node (node (lf 31319216807) (lf 7471615056047134) (lf 31319216807) (lf 31319216807)) (node (lf 25683648159) (lf 13769685110848) (lf 25683648159) (lf 25683648159)) (node (lf 61198023) (lf 6485628801799204) (lf 61198023) (lf 61198023)) (lf 212331))) (node (node (node (lf 27022135943) (lf 15419380908078) (lf 27022135943) (lf 27022135943)) (node (lf 32128196263) (lf 14178792283176) (lf 32128196263) (lf 32128196263)) (node (lf 8177645701662856) (lf 16246161070122) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64874163) (lf 9023576803957798) (lf 64874163) (lf 64874163))) (node (node (lf 41758355) (lf 6766964731039768) (lf 41758355) (lf 41758355)) (node (lf 24878343847) (lf 14591904999470) (lf 24878343847) (lf 24878343847)) (node (lf 16796195850388) (lf 9018487536109576) (lf 16796195850388) (lf 16796195850388)) (node (lf 203659) (lf 8316592164207664) (lf 203659) (lf 203659))) (node (node (lf 59855013) (lf 15413589088280) (lf 59855013) (lf 59855013)) (node (lf 25684694683) (lf 15420836846644) (lf 25684694683) (lf 25684694683)) (node (lf 12393708111573072) (lf 14312731080718) (lf 12393708111573072) (lf 12393708111573072)) (node (lf 209815) (lf 17617720998972) (lf 209815) (lf 209815))) (node (node (lf 8174891678910600) (lf 13765121708062) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17331157561) (lf 14595394672712) (lf 17331157561) (lf 17331157561)) (node (lf 16042568028328) (lf 8315628480913444) (lf 16042568028328) (lf 16042568028328)) (lf 219513))) (node (node (node (lf 54337159) (lf 13426115510326) (lf 54337159) (lf 54337159)) (node (lf 17064493) (lf 26862446636) (lf 17064493) (lf 17064493)) (node (lf 14919441935) (lf 15349992946744) (lf 14919441935) (lf 14919441935)) (node (lf 64874167) (lf 6697697913892906) (lf 64874167) (lf 64874167))) (node (node (lf 29173822101) (lf 15413589071896) (lf 29173822101) (lf 29173822101)) (node (lf 8668024526163094) (lf 12805208044590) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114375) (lf 6697143594672136) (lf 114375) (lf 114375)) (node (lf 212243) (lf 12668290232370) (lf 212243) (lf 212243))) (node (node (lf 12530342776454) (lf 7470652983365662) (lf 12530342776454) (lf 12530342776454)) (node (lf 21723960600620) (lf 13768342933558) (lf 21723960600620) (lf 21723960600620)) (node (lf 118467) (lf 6204151675507732) (lf 118467) (lf 118467)) (node (lf 218445) (lf 17623895038012) (lf 218445) (lf 218445))) (node (node (lf 6588487205) (lf 12804386478120) (lf 6588487205) (lf 6588487205)) (node (lf 101059) (lf 15420843147342) (lf 101059) (lf 101059)) (node (lf 61707947) (lf 8386546981433380) (lf 61707947) (lf 61707947)) (lf 13424765463576)))) (node (node (node (node (lf 3936775) (lf 26216519720) (lf 3936775) (lf 3936775)) (node (lf 8468059687) (lf 14178781259816) (lf 8468059687) (lf 8468059687)) (node (lf 54365831) (lf 15349182394404) (lf 54365831) (lf 54365831)) (node (lf 29153897) (lf 8388196248887332) (lf 29153897) (lf 29153897))) (node (node (lf 13380115) (lf 15420057501768) (lf 13380115) (lf 13380115)) (node (lf 15718443571) (lf 24995984428) (lf 15718443571) (lf 15718443571)) (node (lf 21274185) (lf 15968447276606) (lf 21274185) (lf 21274185)) (node (lf 67499765) (lf 8388197054193706) (lf 67499765) (lf 67499765))) (node (node (lf 10066995192540174) (lf 20432578584) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 16255308313) (lf 13768341875764) (lf 16255308313) (lf 16255308313)) (node (lf 59093705) (lf 8386955540200456) (lf 59093705) (lf 59093705)) (node (lf 208165) (lf 9023440975616050) (lf 208165) (lf 208165))) (node (node (lf 14107824677) (lf 7893277768440862) (lf 14107824677) (lf 14107824677)) (node (lf 16543263) (lf 7472855764734010) (lf 16543263) (lf 16543263)) (node (lf 62245573) (lf 16787446986772) (lf 62245573) (lf 62245573)) (node (lf 211297) (lf 8390126299830352) (lf 211297) (lf 211297)))) (node (node (node (lf 9808654857) (lf 26222821420) (lf 9808654857) (lf 9808654857)) (node (lf 23802498703) (lf 7472303592996904) (lf 23802498703) (lf 23802498703)) (node (lf 31325523653) (lf 14523744937002) (lf 31325523653) (lf 31325523653)) (node (lf 33870417) (lf 8174891259944998) (lf 33870417) (lf 33870417))) (node (node (lf 40184467) (lf 10878092065816) (lf 40184467) (lf 40184467)) (node (lf 15717386773) (lf 14596199980076) (lf 15717386773) (lf 15717386773)) (node (lf 108179) (lf 8383657005292552) (lf 108179) (lf 108179)) (node (lf 33878625) (lf 8597654826151984) (lf 33878625) (lf 33878625))) (node (node (lf 20003) (lf 13214560583704) (lf 20003) (lf 20003)) (node (lf 8471737907) (lf 15418957791284) (lf 8471737907) (lf 8471737907)) (node (lf 108187) (lf 6485213532145678) (lf 108187) (lf 108187)) (node (lf 213303) (lf 8319479455993912) (lf 213303) (lf 213303))) (node (node (lf 24876765861) (lf 7049677465744414) (lf 24876765861) (lf 24876765861)) (node (lf 13219823967390) (lf 13769696645184) (lf 13219823967390) (lf 13219823967390)) (node (lf 60657319) (lf 7330053738222628) (lf 60657319) (lf 60657319)) (lf 215409))) (node (node (node (lf 27022144137) (lf 25786607651) (lf 27022144137) (lf 27022144137)) (node (lf 8386960926004390) (lf 23367539756) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 20223499) (lf 15349185540144) (lf 20223499) (lf 20223499)) (node (lf 15733664309) (lf 6697148158074922) (lf 15733664309) (lf 15733664309))) (node (node (lf 48049799) (lf 7470652178059288) (lf 48049799) (lf 48049799)) (node (lf 25684176535) (lf 6767929756511278) (lf 25684176535) (lf 25684176535)) (node (lf 60999) (lf 7329775102217224) (lf 60999) (lf 60999)) (node (lf 220075) (lf 8177091625394224) (lf 220075) (lf 220075))) (node (node (lf 85543) (lf 7895888303269912) (lf 85543) (lf 85543)) (node (lf 13081846043802) (lf 30096277556) (lf 13081846043802) (lf 13081846043802)) (node (lf 34418834640) (lf 17611278546958) (lf 34418834640) (lf 34418834640)) (node (lf 222127) (lf 16381571008572) (lf 222127) (lf 222127))) (node (node (lf 7931189803) (lf 13765133242398) (lf 7931189803) (lf 7931189803)) (node (lf 5769115597764849712) (lf 7895482428857416) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 120427) (lf 6486178557617188) (lf 120427) (lf 120427)) (lf 213919))) (node (node (node (lf 23529856647) (lf 26220228662) (lf 23529856647) (lf 23529856647)) (node (lf 46489257) (lf 30089963564) (lf 46489257) (lf 46489257)) (node (lf 11759150178276366) (lf 16385214307384) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 16271069753) (lf 9019866489057322) (lf 16271069753) (lf 16271069753))) (node (node (lf 7612489329617032) (lf 6556270813797400) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 7664855593) (lf 13217524908078) (lf 7664855593) (lf 7664855593)) (node (lf 126615) (lf 12250336224264) (lf 126615) (lf 126615)) (node (lf 211225) (lf 8386548860481586) (lf 211225) (lf 211225))) (node (node (lf 15829952974470) (lf 21220055070) (lf 15829952974470) (lf 15829952974470)) (node (lf 8740697631) (lf 14592978753590) (lf 8740697631) (lf 8740697631)) (node (lf 16661580728514) (lf 6274932737073172) (lf 16661580728514) (lf 16661580728514)) (node (lf 216399) (lf 8176268870715454) (lf 216399) (lf 216399))) (node (node (lf 14641550885) (lf 14178781255720) (lf 14641550885) (lf 14641550885)) (node (lf 11428729413) (lf 15349175054344) (lf 11428729413) (lf 11428729413)) (node (lf 62248164) (lf 13491047004196) (lf 62248164) (lf 62248164)) (lf 14182424550424))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5485ae7e4a0ee2675f9305485ae2ba8521267d9f205485ae10a82fa0dda09267589136889ffa66883ee16b899e38a8fb63948912031997a7e484aa6969a367d8cbc67d8609369499f282a8151244dffa668840609e83ca2448bc61a0a092696442b105842a0bf8016018852e65e8af2108a0cd10ac4162b98b760fa9a5a10999d5054d9f266f81521059fda10c842a6969a362f986aa0fa415367c81523ed8e2a822da22267dffa668827a10184a66978caa8229a562c6829a0a79a3e00d9a462d1899e337608b32aa0ea7fe99a209e980e6048b3a2d582960a79a3e2c98b127d79a4669485b61fb899e22388112d5cb3a7fe99a200d802e69199821fb899e20544a709e8b2215d8299054d9be67c81523948e427fe99a209e858e83c82c22d58ace2d8800a0119a5a65e87920f299d62f984a630a47937fea0fe668415366f99f27fe99a2054851e1498caa697a0fe7fe99a22c8867a09ea08a67586aa68d9a221e4857683d8299822ce5239083c60f08ace00282c9054ce5267c9ffa668827a007814e660802e054a0fa1488ade3288caa6978b2215f82a238d8f723e39ffa668857e2c8a08983edffa668a0fa83fc40668860fb19e9ffa668998200b827a0f199d61aa9a366889a3e1e4a0f60a541537fe99a2053998200b8e5239099be67c827a2b28ace0b182ca002804665e815219e891267586aa68d9a2268f84061e482a283dce323e5942f3a686e1244c27a0fb83c1054cbbe7fe99a20539982054815667c98121488ade2ba8cae32a9a5e15f89120eb940e50b83e66758bc669684b668d872209392d1833c3ea67549137fe99a215f8bbe603981283383ea6758bc66968c2e2448a022e9888e28d9a4626195ad833dffa668827a2ef83e66758bc60fb9a5a0f084b68339a3583cdffa668827a16385ae66f83060b160ef005851d83ac5b20548525839cb32199867616c85b607ba0e32238a022db8bb1837ca3628060db01b82f9680dffa6689a2268f854215d9a0269785ae835ccaa7d760d32dd80627e460cf1a09a21832c2823908e520b2a0c700283c9830e0ae0ed60bf69684b665e609f8279a5182ecfc63e660b734c86cd82ccaf230a4dab36a801182bcb360ae60ab126a09d829cb6630a4f931058e0e0119a363e482c9828ccaa697609f3159a59826cbe612983e1825cf963a64f932d884a26964e0f105827e16582c60b08b620119a5a1299979370cbea2a34db71a086e1334cdc2383417b334817a36d8f91822e08a334609312b9a35823cb722ea608b26089862059a45821c7ee205608301b8a0181fc0620bd607b2d282ad81dcad23918fba3d56073688855e1589982697a06f053a01d81acfb639060672d082ad805cb662ea4daf36b8e49388cf723885ffb80599f20ae8b362d09ffa69460632f083c5817c4b630a605b2f48bd62a360572f38c29814ccb2355604f1fd8a8d812cfba39560472b983e1810c46a0f7600310fa002675603f08686c5800c416116a00180ec38680c60371fb8b4e2034dfb2f683e536dcdb637e60332cd82ad80bcfb639460178059a5680acb420ae60178059a0a0ae8b362d29a52697a02a675a02e1589a2180bda5e33f9a22100950180ac2ba2cd9a527d983e211da02730f9a59808ca3626a4ec73e58ec5807ccaa14a601b11b83d9805c37e0aa60132d382b11abc6ae2a3600f2fb83e5802cb4a0ae600705385293d6cdae3d68ad1800da5a7ffcbe60f85ffb31b9a557fdc5222b782b97fcca322ad5fef0a0804611082c9384cfc63845feb2d98ba57f9c5aa19a5a3f6689a2215c9981678c2160868529673c94a2e29f3165fc0422d782c965dd40a2e4956965cc3b60e98b362e9444f65d844e65f844a678444f118844e65c597767399761149a3d3adcfa23e98eb536fc3f21a194c52eecbba4b88b8e4ef4dbb3ea8fae36e8dbe3b78e0a21d89c20785fe33ea9fdf3e18edd7f6d9be67c841a6755fd72a78a3e2588ab57f4d34e7f3cb8a4d840e70399fc52eecb922e292f52edcbba2b58bb57f2c31e0c199a57f1c2120925f9b2a89f997f0c27e09e82826d3488f223887e2805fb72fa83e134edfb63094d371b388af34e8d362bf48a322b89d62285fbf1fb899e2d188157eecb4e0ae5fb72f88bde2a348c32308a8e2f7892507fca4607f5fb308580217ebca460805fab3d09fa73ef8f097e8c8b62364f0336f8f017e7d7421da96097e6c8322485f9734c8d5530dcbe60fa4c3330d8ae630c46c33868f523f542070f683e20868bea2fb8a8d07cc20627781f11afc6c22a286bd7e4c4b20bf5f8f2cb8ba57e2cae62b58bfd7e1c2220935f83144859d7dfc7e6254894e2005f7b4398afd7ddca2e1878d0d7dccc523119ed94eadf724ea97a6098928d7dcdf724f7825e4b156eb084824d17ec5fa7dd96ea180968117ed28e49685fa48f5f77188860e5935f7309a82664665f6f66081d66825f6b6969a5631299f17d9cada0ae5f630a0844e1a083c57d7c14e1495f5b09e829d) (ReplayFast.packedGroup 6 0x1ad44a70a684a60a58b1a6978b566954ccf1569a211bae0d669746e7053851d1adc0c611083c9116c02e68287aa7fe99a215686e10b4c4462d8a0c905cc06e0bd41537fe99a211a846e66f9a360c28e0d00bc2d260486e616a817216c815200b9f861f39a62195878a68885ae66f9a36163867a800845a67586b68428e563ee8ea21d1823a357997a1239a591add1ca4be82622af94d9116c6e616b99be16a9a3680082d2604817216c815200b9f861f39a621ad823a65ea0ce2f984591add2fa11d845b3579a590b4c15200b87ce68881727fe99a210483fa69599d62f686ba2ff8b3a353402f68886e616b99be16a9a3605c851a16d85b216381527fe99a209e8cce6609a3e00ba0a2675845a1ad84128009a562f683e211d8472696997a2d88bfe0118b2a0b49a5239083123ed8e2a0a846b77fe9a3e688867a1ba86b5116dffa668980e6048b222c484591addffa668998200b9a3e09e980e60486b5828dffa668998200b9a3e688827a60398120fe83c63ed8e2a1adc2a61ad8b22116da521169a5d333e0a26889ffa6688cce691a10e67583fa604980e05481728288cce691a10e67586e616b99be16a9a368009a22163867a7fe99a209e83c63ed8e2a84486b6694839a83961137fe99a209e80060f08e563ee8ea2822610f2cfa1072f68bfd333e0a268886e616b99be16a9a3605c851a1639ffa668827a1fe8b2600d8cce67583fa8418e2a3ed83c73908e520f161076889ffa668827a0a9829e1ad85760c09a526978b2a841610b7fe99a20fe827a7d883c269680c61239979333c6e616b99be16a9a36800a0a26888172163867a0549ffa668827a2f6a08a0f88ea604584763e5997a6968e4a33360a38289a55841ccde2ea8bb62668b6e22760a31b9817216a85b2054a0a268861030868d321b260a37fe99a21049a3660481167e1997a1e5823a4c2608b045997a1e58cfb08e8745116cb2e11646e77fe99a233e9a561b9841268846e733ea08a83e9ffa66886e600b99828149f5d1b9e08a1b9a0a268846e77fe99a2822a0fa6978b2205c867a09e82a638c8f963a6a10267586aa6889a361e586e5840ce2a3ed8e5233e9a567fe99a205c867a054827a0f3cbc20f3a0ff031811665e60f380b8e2933ec17283c821a33e60fb32a852583ce08a83bccb214960e33ce8ec9833c4720f860a37fe99a215da0a214960ab81a8e29827c7c20d9847a1425a032b78df72bc8bfd1addffa6688b1209e86b533ed80e6048a8e08a8bd6205df5e2b78bfd1adc2a60a79a021ad46eb38c8f963a686e91adc31266f445b0e6a0e105cce5a0549ffa66881721e29a221169a520e686b616c85b633e9a5e15d881533eccaa80799e237d48177fe99a209e980e6048b221bb8e9a3e58e320a980362ed888e69146b76889ffa66885221478ca232a813a055814e697998268f8b2200b881605e445b05481721f39a623969ffa11685221478caa0539a5e6609a3e33e86b5116dffa6688b12054817268887c268d8e5a16385ae66f8b5e0c4a09e38a8fb6116609f7fe99a209e829a82a829d116dffa668827a3908e520b183c6105845905cce5a7fe99a209e817216385aa16b9a3666fa09e82aa0ce6948b122d783120a78e2a3ed8e420b1841610f845b11699d683acc3669660cf05c85b616c815260398120e6a0ce6978caa8078b2e053a0e3337867628ea0e226960cf8279ffa668857668860ab7fe99a200b9982053a01e6888576697609f05c85ae66f85aa68d85b616c858e39681527fe99a209e980e604a08a14aa01e2b78afa6978b2282782a60a680360c49a46694888e203609f2bc9ffa668827a38a8fb6390a09e6948b5e0c482c6105843e833609f2ba8ade0e68ba9822c15637dc14e08a41733969ffa668827a148851e32a813a0539a5e6608b2200b857e0a98e363dc8df605c81c619a4e5b7fe99a239699d60fe9a21396da227fe99a21048e593e3c3fa10499d6396cdfa6954ccf2d880460b443c710f86820f183c22b3800a0b4481760398122678816675499f0f9a00e37048172619a467fe99a209e8b2200b82a638c8f963a688162cc8b3e6949a561ba86ee30f86821e29a5a68d848a1dd48172619a46260801e205491320d80211adcca27fe99a209e8b2200b82a638d8f723e38ccd054d9f27fe99a2054830666f830216b83366948b720be806a01b801660398121498ade32b8a0219b8a462ec415367c815216b899e19e86b6105a09e675a08a2449ffa6688aea2dd8b726969a522c48e59822c67a018a08a65e609f67c815226786b61269a5a7da8c566948b2a0dda08d1adc5ae1ada0aa0bb82fe0dd8b768274e5b7fe99a209e83ee1098bc60f18e5a3e58e320a7802e7d7998182ac5ae00585251adc67a16b98122ba82fe01a806265ea08a67586aa1ad9a0268d825a10d823a4c9608b7fe99a209e84220fb80c60f08e5a3e58e32822499f05485ae267a0aa2baa0ee0bf60ab16b8521824cae62bc82fe7e4c01614b499f)) (q (ReplayFast.packedGroup 6 0x1e44db72a9875a06e824d33ec09a7ec40e706d80e5333cebe3a24b7f3cf8acf3f18fc12b2ccea1c38d65234c18608a488f33a873e359479b0f58afd1e4c17e008458714485851bac87a1b8cf0a1adcfbe3b546973e98f0d1a4c76606e9f85191cf5238645d73d38f523eb45d33f18eb1172ca9e7fc429f00d829d165ca36269449b1269ffd11cc08a116ce423ed8dc510acb7e2de8a010f3cbe630a42d32dfa0d905cc6661728a022df8171055caf205585290b1c0560bd41533d48e09032cb2a2ea402f2ca8bfd003cb2e2ea40077fe99a209e802e682815267c832e0f3a072032847238a8fb6390800666f800e0b19a360b499d61278f9265e42d30b19a36003800666f83ce81c80ca11c8e2a3ed802e6829ffa668815267c832e0b486b682f42c7003841600199be0f3a072032847238a8fb63948e4200b9a0a7fe99a205499f20cb827a1658e0e0b182c26758ace831400f00b9a0a7fe99a205499f20cb80060e9845a7f683ce81c940d001c3ce81c80ca11c8e2a3ed8e52054802e7fe99a209e800668d85ce10aa09200383ea65e99d668f9a5a2dd82f282983b910ac00668d83ce81c80ca11c8e2a3ed8e527fe99a209e849212b84aa69899d5003c06212983ba0bb400700b9a0a7fe99a205499f20cb83ce001858e10a879a032a07200340cb054879267c400705483ce00180ca675849a37e9f69032c006105802e682815267c879a0f3a0727fe99a20cb83ee003c47238b8fba39a84f5001c15267c83ce81c9ffa668845a67583ee11c8e2a3ed8e520019a5a7d89a21001c02e6829ffa668815267c832e11699d6107879a0fb83ce81c847238b8fba3a3864638e8f3a3b28e2a3ed8e5209e980e60298123008b761aa9a562c68c6e2f0a06231d9a520f286921a5800600380ca031997a12985d21758ce230a8d622b68fca2e98fbe212888e3cc9a4629a88d220046ab2dda055116c3ce0548c360fa8bda7da43cf00b9a0a7fe99a205499f219e83ce68d879a688855a101a0f611644a72dca11511cc02e6829ffa668815267c832e11c445b00b9a0a7fe99a205499f20cb855a12943cf19e86aa00b9a0a7fe99a2688855a05499f267583ee1e9832e83d84a50f1c46e0f0cbda0f741530548e5a688802e116815281c84a638c8f963a69a0a1ea86ed054c45a054802e6829ffa668827a19e86aa6759a2215683fa1298e2a3ed8e520f083ce69543c305486aa6759ffa6689a220fe867a00b9a0a156845a1298e2a3ed8e5209e83c683f83c1116c15200b9a0a7fe99a20c2833e66fa0a269443c705486aa675811665e84520f18bce69643c710584521109a5a2b299bd054dffa66883c6054841668884120fe9a5667583b32f683e1054c3b20f1867a68d802e6829ffa6689a2210483fa69599d62f683e211a815266f8e4a1658f963a9a0890f1c02e6829ffa6688cce0ec845a0f1878a19e9a3600b9a0a7fe99a2604821a68886e23a68f9638c84720c2833e66f9a521748b5665e825a08e92fd116c3c60ec86ea0c08459328e09638c445b1e2867a116847238c8f9650b9a21116c02e6829ffa11699a11bac6ea00b9a0a7fe99a211693e51bac02e6829ffa668830a0cf99be6948b720be80161498ade2ea44731299a21116c56615a86ea66043c77fe99a268d802e682879e33394e90ecda3611c9a2281c83023e384a638c8f963a6802e682878e7fe83c60ec845a6958ca236d99d5116e0720c08f8e1298e323e58e9a33e99d61a0845933ec02e7fe83c60ec9a528108be68094ca32f6a0410f1c3020db99be688a00200b9a0a165a0727fe99a209e8f8e1298e2a3ed8e420f182c66758b62383a0e911ce0e668d802e6829ffa668827a11c830a0cfa0f266f9a526758b5665e844a0319a221e38f8e1a091d60f086163958fba3a88cf9306ccae1759f920be447368d84726759a223e386824fb447300b9a0a832a00e839a07200b9ffa6688e463ee8f564699f6e053a06e14a9a5e2bc8ca22c883de4119ffa668827a604846a11c847666f9a5a2478b6250f8c1a2b460e781c9a366888f8e839a10e675a11283cc02e6829ffa83c99a1843cf8e00b9a0a1e39ffa668827a1a093ee0c2833e66f9a522d5997a11280c60f08e563ee8ea2843858e33e610f4fb9506186953d839e10e6888f8e00b9a0a68d878e071a0720c084fa1298e2a38b8fb63ee8e423948e8e190a0e6163859667599be1a09f625319a5a1128b7665ea11701882fd843da223e3802e6829a361e3a0725498682675a10e0c0a1131298e2a3ed8e42839610f00b9a0a1e38f8e54986826759ffa66893f283cc30a83c99bd3e3dffa3e399a1842cb2a2dc836e2ea60f311a83d9839c02e682a0cb05483d981cc02e81c9a09828c5ce2dc836e11e82f10b4cbc60b460172cba015698da5a65e9a3f2f1845203183c92d5c47e2dc836e81f4acb2dd8c29129dffa668827a12946b7011844209e8aca0b28ac62b3829a83c86b52b2c27a3908e463ed8fba38a8e560a68aca) (ReplayFast.packedGroup 6 0x203c7ee203491b2a889192b0ca9e2b048471fc8845247caa224749172a88915248caa224849272a88925668dffa66842572a98255092caa6092424f2a9824d849c0221e4819e07d4abb2a78a3e2ae425b2a98259848c6f25bacaa65ba611f2a980e6044802206b9fc5846c83225688a9845c0c20058189844c0f2088876a094caa6094610f6948d0d83fc16a53a53e725c8cda4f960f733194e983ccaa608480e683ac22a839c18200860db27f81f93dfc56e15f9bd93b6cf7e3b64eef3d48eed1adc81e7e888721ad8ee51b8c6e221b60cb3908d112dbc8a22278b2e2db8ba9831c9fa22a4eb73ad87bd82fc95232660bb3388d261c084f2359a0a317487bd825cd2e34a8afd824ca8a355608b3e98ed981cc1a202d81f5818c92e55d60436988d153f0cfc63f08d65809cd261c98cea3594e8b2a988322568e89808c61a4fecce6345498f25b898d268caa64fe480726888062ff60032a78ab97fcc7fe7c95fdb20788757e1cc9e3e88f7f3e98f7d697c7fe21b4db32539545004c0123ce8db166bc35266b5a0b06a9509502c1f2501c1f606a8665500c9fa07d53ef3458c0e4fb8fa94ffca9e4feca422ae4ef33f18ef14fdcce23048c9a35b93f32b38f754fbcc9a3e0cf863e053e720189a14b2caa67e1519f3f48e633e18e6140fce4234345e732d8d4d178c5e227f85e53e4c18606a8a3a07e4f0b2e28c991a4caa61a44cfb02d9fad1a5cf924b2869646782625018cfa28c94026829fd64fd825e4fc940a40f8da22ed93fa2e287fe2029f2533ecf924b2869646782625018a9e0978f091a5ccfa5018a9e29086963c2d9f24fc469733e94062a78a422ae8d762ad869606a940a7f593f64fe8a262e28f0a04a81f53c2d40a05781864f994021898cc625b8a9a3468992390dfa63e74cfb4fb8a3a5008a9229193f63e492ca09993f24ff8696195903e6048f423ef8f0a3908cfa08a4ebf0268021390ca925028ebe39053ef3e492ca09993f21a5865606a903e07e980e0804f931a5940a2a9821236d81ba09393f23e486f24fb8ce23608d263598fc23f18f9a69794067f6919e28b863a3459fd62e293f57f6caa61a581ba084824e1bc940a3388db64fc8d823e493ee3498d663f08fc63e688d25008a124f99f931899f833318d0d783caa6084824a039811e1e481f5697caa61a581ba084824e36d93f2092903e09a919e0398792044802207c897e16a8159602c97280853eb16793e31a78e7e3a5cfbe3a54e7b3f18e793c3c7fe7834e0b0848aa60688a425ba9fc62ae87c638282293a0cbce2ff496b343a0ba39e4697682896a4fa940a3c38da250193e24b2819a098873e467869608693ee349888e3f38fa63a09a364f94cfb33e81f11a5d40a2879a0a08a88d250093fa4f98a922538cc61a58aad4f8d40a25a8f0e368940628793ea40f8aa60849f8208a919e18780e600893fa05381ae25393e619b90467f193ee046851277d4f0f3c394064fa940a2a7896a67c8a42467861e28f93f62af9a0a3399a5d3c3c96a682940a4fa8ce6287980a4b282621cf919e7e485024f88c1235b8fc23f18f9a3c386064f94f0f682940a4fa8ce63438cb63c35f934fa873e066940a287896a6828ce61f885f64f98f0e32d8d0e3e68f9e3f18fbe39e8fc23c29a3622393ee293821a3908229602d40a287896a40f8aa67e080e600881ae19b98097e0c96a0848aa6682940a4fa8ce606888d25ba904650093e61bc93ee1818cc67dbcd267dacd0e698cd66694cace3e64f1b3f18f1a2725a472ce8bfd4ffcd925024ebf33193e53aecebe3ae4edf057822925ada464fa940a4fc86123399a524b2819a097826646794062908a9e2ad9fd624a895e4fd93fe2898b8a2078d163e68faa3f18f863c68ede272886e25b896a1fe940206189a5694da464fa940a4fc86126949a625015f633f48eff3e18efd698caa650293ea3399fd64fd8a2669785ca2ad94022778a4225b9fc646780f606593fe20789ca3c68fc63e688ad697d40a289892a25793fe4fe8b8a20788b63458f9a3f18ef2696cc0e23d5a532a99a4650293f240f8a1e09a919e06880e67f180ce03d93fe6948a3a29194024fd8a9224e881e2ab8f3e3f18ef223e88b64fe5a531e4866607e5a475028d964fc5a3733986067e05a0b35e940967ccda22ae59bf28988af2e28d151e6c8ae1e659831d08e1965ec74a1f446973d186963904db70848db5604ca1a2548aad1e6c7621b186ca1468799603c09a1e4580b7f181161f850472a9904550bcaa61d6942e013825550bcdb60878021411c7527e14f931d99f853e3c11e0804f0f3c38f4f2a28d4d3c3d3ea4f98e9a08a93ee1b985127899e420aa8ecb15d9bd53a9c59e3a8cfa63a04e073e98e051b0c6c22234e9b34c8d4d174c5d23f04e8f1149d993a2c0f624649ab25c89a9396c9722684e573d48f4d394cbce00b4e4b20d8a012ebcb2a2eb4e430578186500896e282899138cc5127894e1b3048d69383c6021674e0b080804e))) (q (q (ReplayFast.packedGroup 6 0x3cf61d72dc82fd874ca0e23561cf3048d6d872cb2a35661c73858901870cd261cb8d65555c53a1a7484f2138d11553c9d6245554b32d8e99551c7fe7ac4e1b1cb8e19550cce2343507f2e386952e8cb9e2e88afd3b1c2da0e947d713e87d538fcec620041ff3b38e3d001c1fe41f8d764ff8005549cb3e203530b3398606344507f001907e0619309542cb8a2898ce222d881e30388f63be8efe86b8fd22968d6153ac0ce092530b00181fe41f8a4226989aa2d19fd620348472118a0141fd54e07f95560018a423388a125518a9a41f815e53a8cc62649fa63e78d06343a1b62e285f61818696550950a02f955141fc1fe55580062908ce22848ab6551907e7f2952653a8cc65529e0e4c2554b3498a9a25b81fe08387323598fca7e98f2226288b61ff954a2559541850c98a85088e53bbceee3f561bf2628e4234161533be8fce85461af3cca08a3c78d1621d818e17da1ad86ecdee3eb4db31818d0d27dc9f622a41ff0018db206181fd86bc0760805a0b20c8915554c1aa08041ff0018db228e955226989aa55587fa32d8a1e36481fe55089522e2a1ae3d198122a5954507fd55236c95563648a1e0018a3a26a8cb653a95462538a962ab8f463cca1b61a580be6828d0e339950a19681aa07f5a0b00185f61819a0a07f61b72e3862a34661b329788e186bcf328228df186ac0b607c61a72078f85868ca9228289461ffa131860c0ee00840ff03f802183dcb968084f977ec822936ccdb2550955255389525558d9286095525538db255095563e58a9236498123d1a08a3cc8b8a2548a0a00181f201d887626fa0f63414f972a48d926048f463cc8a0a17da0f63e5619f02c81f1866c0e61e44b4f2d3a085865c1a27f1619327f8201863cefe3d2618b068820136cd55236c954d861c1a68494db30018a462a48a0a02d8db25558d922ab8f3e39ea18207d9fca7fe818e06a95264c2950a1c89a3653a6183282815e4fd94e9783c1a2783617f3bf8fd235b46eb1ff8a9a1ba898d85ed03e264617706586020784cb332c9f5d85cc19633a8dee3f58d6185bc8f67d88d61040c1027f1616b3f29fa6264616701d88a5858c21a34ca15d385cefe3854e4b0178e49857cd523538a8e2ce8bd62ff615b2e08ba22e78d0682585e5855ca2205a93f5854c8f6853ca5e358614b2729fde21d61372239a527dd60ff3348fd94fec61e4fe51db20c8919001c00647695467f5894a55041b306f81b17eadfaa26251db5548db2001d1da001a136258895e55195425528a2a20788b65558b8a83f86e25538a328008d763388c0e23d8efa3cca08a34581de21d61477d888f5235c7fe26388d6850ceea3c453f72a48cc64fd613f0af83ad84ec9027d88d6984ce13226361374769552098930a001907e65f61337e9a12f3d08aad65fc0e665f46e32a687fe1b8898d29aca6a3f5612b23d8c8e3c0cf023e260ff057a0fe5538a3226989aa336880d65fc11a7f1942f06b8021056c9de7f14007476800605695553f1cf1e3f38d712b4cb46203415b18b94e9001d1da00185ca5538a16555815a2b49fd62af954235d8b8a3388dba3454ad300191da172a129072ce42262415b00191da172954e285955625b8fc60729fd62af954235d8b8a3388d163e68f9e3c69fa6214898e2a69545001d1da41f95525558006056930a08480e62b48a222a4942d001d97e476955241f815e09880064c2612b83f954d65fd55241f997e553815a83c93097f2c21a08a597f5548a9255591da2888fc650bd4ea33189927e98f423648aad4fdcaae7ea89913f1c1d2476415b09891d9001c212039a11e008800606b81592b4e0ea55348af36488ad004c0122b44fbf3498d653eec0fa2484fb72cc880d37ccfa23414dab36a8df13e9cbe60f94fa326f886d3e5cb8a3648d193e1c8b623d4f7f3bc88f53dccc121ce8d6d3dbc2d61784f6b2cc8811016c05a28041b306c8021201c9722014f5f35e93f53d5c1ba50b4dbb28a8db9230caa22304f5315e8f7d0a7cb260a74f3b0c69fc93cdc32a65f42c309f82c10b2c27e0b243cb0a083c90f4c2820f448031f98801265c96e265429b09e82990a9c27a0a9499325b8991262c96e26242a309e82a10a5c27a0a54a6b3d48a6937bcf5237b4dcf3e58dcd3cbcfba3cb4ec33ee8ec138bcfba38b4eeb3e18ee93c7cfa63c74f333e98fa12f2cfbe2f24f233ef8f21050cfbe0504ee73ef8ee539dcfbe39d4f2b3f18f293abceae3da4ecf3ab8ecd389cf3a3894deb3ce8de9375cf3a3754e933dc8e9136acfb636a4ddf3ed8ddd2f2cf6e2f24ad33d78ad13cbcf562b44a6b3cd8a693cacf2e29a4f233cc8a69272cf222724f273ca89c93c7cf1e2724def3c989c9050cdee05042cf09f82cd81cc212068824d7ddcce67dd5ffb291a071165c97216559f32a799f1306cb7a3065a3f0a09a3d039caa60395fc72a99fc5204c7ee204415b25f81592afca9e2af4ab72a78ab526bc97226b49a725c89a5231c7f6231480b1fb8809) (ReplayFast.packedGroup 6 0x1d82be8a183ad89bd68a5ce93b2331a27d893cd7a25b8b8a3458dba3e68f9e2b38f1a7e98d662148a4e26356cb35ea24e3e68ace3598d6e3498c0e5b2624f3438d163318b8a58f4e033c68f9a34443731619e421d787c61bc865e882815e19485f60dc8e028938ce28a2a26e87d62a3098925189be28a364a26e8a69192809819a3f38ea268d629b065a29368d8ea23f3a02589be28a89b926d8a2ca1e89eccc688d626f3648a1e89b8fce3598d1e353826232da2364e2626f2878f323438cc6898c2624e2624f89ca15a5d7976649d8c0e2508d862858a9233a8b7f35b8b7e2ab615b88e851233a8d26856859d88ec19a0659199856cea23f38d863594e0317d8e025c6976a4b197ee1448d2633a81967dacc0e167a1ee35c4e0305785f63388e0232d9e167da8a4e35e8d0e85e8f9a5d88e7a8885f6b7858d7a3389f69785ca1228b92bd3c3ca9a264488322588822804e031b9a28635e8ec90dcc586790875e1f087c61bc865e882815e19485f63c38cb63568d4e3478d2e8a1818a007837238096ae5af935e5ad964a48e8c0e35e8ce2066888e25b8a1285c8fce2078f323a896928569a6384f85a5380c65e79085861f18652057a20a1bc875e17d8f0e32d8d5a3538d1e34ba2860dc87c2361a24a2828a92890a25e3398bfe87283ae12a813624a8fc10dce20a37e87c20dc81127e2890730984c1161de421d787c61bc865e194a20a1b9815e17da286241807638085863568d4e3478a82785a0fe89785f6194865e057a20a1bc875e1b987c61f09e1601da0fe8908dfa0dc812a03e80ba69884c22068c02892896e2828d863398d6685c8fce48a8f3222b60ff5af935e5ad964a48e8d7a338819a2848d6683f81e1785ceca36180ba2029e1689e5a638a28919161c65e1f189063809e421d7a20a057865217d8cb61618f0f898a24e3499665380c12a2af458732d89060e88076197818a085897e2a89e421d787c61bc865288286e605785f604a80fa02e9fbe8578abe3478a82351891e2468c02206a29288e8f0e89ca26e1618e023f29a61161ce767e985865d9a2972a48991161c6da1615a6385d9276361a0253c3e2923c39a6188ee2928a5a29a338a2364a7a23a2e2a29d8a6e2928a68b8a8a7a23a3648952855629f25286e98a6c96e8a4a29a6988d7a85c629b364a22e8558ce625396ed8a5cce28a5a29a5f182624ed629b2e28d1236e894a25497dd8a5d2aa47a929a673cbfa67362938a4a28e2878a2e289929d8a4ca0a2858a0e4a7628f4b08a225fc628b12d8915241c7c68a19e4203e89058a1e02a3548d5a34aa2832d28cdd241c7c2241813589dca9a390ce42264623b69897524f2a23a4ab4907197818a085897e0078aa279087c21f18906308890a12b8a8e0eba1ca8254907197818a24189262a0a27589fcd2684d62770858aa225f87c6857623b349a23988acee62386203293a179698d71a5b48d7a88a490724a865e062821625f801e2a89e421d787c61bc865288286e605789d6206883a20c89068008a8e347a0968729a623518b3e89da2023b28d8689ecd7a5c66203890a20189dde168808d868928a0a33a8a923f062035a496b65af923a5a88a2a8805e173b28d8635e8f0f5da97f256497ce5f985121b68f0d698c7c21f186f217d8d5a32da2626989e1689d8a1e3648ce67da62772878d924fda1f5785de1689cd3760989259785e26e78597662a48a0a33a8d863f05e1714486da785626f4c8a26b09891f1785de267598c827855a63698976a5c6a26a5645a6335e9a6189ac6da1449bc2759840a7865a633389a625b496f65478b8a1b69ee1698da62899cd0e7dd8a124af6263893935e5af964a88e9239893cd868978a1e893625f48fa2530989361872cb2e872623b35ea13588dcd7e88b5e431f087c61978652882818a005801e88d8d2a34b8786894a02a7e2a239328c3fa32842830a083ee0a75c630fe84067364ca30a68ca21bb4ecb7189e423b29e25790c54a1549c15718dc627909ef5896ccc688b62572a4894e3f0cfc22ab623b2bf8ad62caa239894cd5a3378ad62d28b2e88ec2fe84783ad88dc65e0628652882814625f87c6354821688e8d4e2ce8cde2bca235893e242339a22e892d236891c2624d66243487a23f098934188ecaa61e162372a388c61e180f609262333388d0e3e68ace88ba026494622f2a4a17988acce23438f9a39e8ace888a17a889ca4e35962234af97120659a35887c94e4fd621b2a3a21725788c5882c65e086818a053a20a1f1874e6376213284a20f3318a9a85e620b197818a053821a881cd321b162032e286e187fc7fe26361fb4b097f209893d987dd252098936d64bcd0e638c5d62ab4caf32b9f5d637cd321b398630ec8d5160ed83a64b984615498dd60ed862638857660e586315285426185e431509e4187cc24e06b818987bccce3f661eb1c99a35879ca8a08a61e3694a0253a9e02633a87263a98fcd877e10e80961db02f865a06a9fad3f0cfc2)) (q (ReplayFast.packedGroup 6 0x490dfca59a9345460dfca59a87264d14fc74d489324d54e7f59aa23d0a0c5a62e0a13d050d1820a08e7e17d81421978df62158fc5460c28239f8a920508cc61978df6215807a19485f686e939235d8ce23438fae3958aae499930a490966a1cc9181499c94e4995393380a1ba1f087c61bc828239f8142331865e37d885601e865217d8fc633892423648d0e4c28f9a3848e7a2b38d6e3598c022998d1e59a8d521e1918637e819a08f85a603382be130530b3388cc68775243338924235f9f6d496caf233751631b69e113f1ccc605a8e87338a23539fc1420a0807a19786527f2966a87d8d7e3f14ccf0668997809a1ee87a458b4448021050c142197807a37d966a87e421f08781ae093414301e9fca0a08df601e865e1948142194807a08a82161478a8a197925a49d966a4668722144850647c86da7599e0a1f18d528a18dfa6f083ee7374143162966a050458b59a822a5b5816a1629b0a09885124e4458b09893921b693210a0cdf601e865e19482825c692c65fc816a7f2976a144822a085851e56486da6c2428337d86520a0916a19792be01e9fca5d8916208a82161478022562809e1b69b0a07499fd0a0c07a7f28cc6871816a87c865237d865e2159a6201e822a2a28216147858a3548dfa0a0951e1b6a2866b69af60fb85066c0428305a85120a09af1162c5f635d8ccd0a0c5f6339816a3318196144884e6c283021a09a366b78e7e3a18e7a6bf8e767e981523e6858a3c3899685d930a2c480260a081ff07f8801698c65e37d885619485f64e396d20648ce6141884e5d0975202e8a9a3c3976685e8f062e08d7639e87de8a186f269861f301e9669871c65e37d8cc686e92721949256339807a17d966a4658f2639e8f9a35ea26586ec07a7f2615b22d88fd852c1b650b614325288b6696c81e696613703c82514f8c5121c893e23c95b0f2578abd6b7c37e1f09ade6cc85426c360ff2848a264a660cb339a2917dac75e03c8255790e1ba3455e17207a1495d9ca1283289915d7c81e5d65717085970f2318a8d5b5c21614756cf3688abd5b2e1c608f566b084822937dc07a3688df5598ca9a1ffa14137dc22a2a28d4e3548b3a37d8cdd4f5c262487536f331884d458d7621449711457c9de8004ea73548d5a34a8cdd191c3ee102840674445870fe83fe76541c305181c101ec65e01e86461618da2380c5061f74dff37f87421cb936537fd32a1cc95b9332c73a1c9873e4cb4cbf35e8c127c548d72e28f5d191c21287c4587141807a197a20a19485f61f78d761618646897a27223592760989391235c72685646475af971a5da851288e8ea5161c65e01e87de35da20a057865217d85867858ce232f8cce3328dfe23595b24d7871e066820e349a02683f8fce3f580763cc8646345823e2e280ce034969204d895a5ab48d7331962a1c7a02687b8e01161c652882815e19785f62879162457936e161a2322878ce209888d5161cce2161536f2878ce688b8fc5458e24a890916248882624d151633388a922878d2680987263f08fca3f3892a7e98f322638d161fe8b82216936e4589fd14dbc26248a916302e88a1457ca1e17d8cc63388fc68a888d53f1cfc6898926d3f1e0261c98fce8a68ea24648f27066a1e9332c15e3338dfe0578cbe3389e163498cca3f38fd63cc8ea21918d162e08726380935e83f819a0838076169823e0af80ce12e83ae3c5df660f94e03331a22137fd7123319649333ccbe3389e163438f9a2b38d26332cd6680987322354cbf3389e165b492725d896664e38cc6880a135215ca1e785484f25b884e3c18f167e98f1a3348f9e078885634448d74d0937289e936d161d6365b4a27a5b3437303e8135050e2725c6407b790875e1f087c61bc865e194a20a05785f6161837267c8abe2818a3e37f807a26f8cea24a970e5be96d65c58d26303814235a97061a9ca9a22d86e231988d5050c92a3f48efe23d88b65c1407b380807a5c396fa5b593765c5881e3498c0e064896e3f1407b88e86a601e96ba5fa81425d946a75a597465f081431448d267da407b25b807a59a96b23498c0e2078fc501ec96e33393d65d79162457820e1448d261678e7e3a18ea289b8e9605081521918dee3f38cca32f86a685d823e208882635c8bc6031807a0044ccf24a881e3c989ca3338efe16785123038f865d54e034b0923e49692764ae92a225ba23a144881e8a2859d37fcce237f8e025b2966248a9262331a29335ea1dd8a2ccce3c9566335e8b8a3458f9a2b3a02635b8c0e49a4e0348d9252464929a0668e0137fcce237f96625c296f23038d7a2e28d6e893da52345566306596625a3973e35ea291598e24e5988d7a2e2a1e2345624f0658e0335e8b8a3458f9a39e8ace68d8d6e303975937fcce289396c9213c96e2658e020788dfe3348f1a3ec884d380c8522198e0189bc96e39f8e867e9815226581e22148ded893c1962af892a0578d7a893a26e3038d6e3f38f323818ea24fe81e21698b82) (ReplayFast.packedGroup 6 0x3f58efe39588f626c8aad88dcc0e8508cea85f62330618a3a26989aa2d1880e02da22b86181f5889ca1a2548fc1224cb32224880d888cb8e2e29495882e20a17f8602471620b48f8616512620388092c61809719880c60618b925587ecce2722447711d83e187cc1862695a0f6839be66d883226695a0f683830a0ce99c1683da0e0c39c8587acf823d261c72128ba566ccb3e2d18d59661cb8a50d4b6b2da83360c7834e6614b6b2da83420c499b12dacb6a663611b8469d0e70183ee764611b84683f21019b81846dbaa0fe9cc965dc6962e399757f3c11604b89194f5ca1e4f55fa375483fa7145d6f0c4831e6e65cb345c8b8a44f5b9f72f9b9e0fe9d856e2db8a72c9c1e1039bf972cc4061029ea16e2db9e76b84127615b6b6da895225391356dad13e24f915968dd51e1449539638e1ca2ea554b01e866d47ec14219b4fc71c8871e4c94fbf6e29c5a0fd9bb52e8d8e23454b6b0ca9b51298c3820aa4a5375b9bd61029e3d205c8162949d6a0fb9bc9294c3f60ff9b91205dce672c840a6da46c31b0861e18191f51b0d1fa18b9595087ca3280041c32da8cf5050ca521f18d76871881619781c248f8a1e1b0917e194921e3fa821e488a0263f58e56050421f0879a364114a5319781c248fa1c6205865248785f63648a1e55281430508a9648b41430508aad070c1c28718d8620541c31b0807a19481c21fb8a621b08ba24d8a1c62058a22070807a3ef8f463cc93fa2e08f423b987fa4d48a967f3934e29480ba84693563f19fa17f3e1c62058ba21b093622888fbe3d18f327f393f93efc6c2871a1fa2054ba307087ee83c8079091cce23ef41c301ea1ea3968cb6269815e871881628886c225c865e19485f61418ba287c82464d081c27dd809e0178fae04d8e5624a9352877ca962ab424727c818e32d8a220848ce23438f9a3eb8ace3958152078807687786f2091813624aa2262ab61df1f793921fd8d3e2a34ba3194807a1b0a1de065a1ea3968cb6269815e871881628885f687c8ce67dd8fae395815207880762e8a1fb4d4a1f72a5894e2ab4ba30399fc62e8811a6bf87f222790d187ac6c201ea1ea87cd0e683c936187ac65201e86c28778ce601e8a36277a1c62058a221b08a522e8a1ea3d18f327f493f987ad3522a589462ab4ba35ba80e64119fc67da86f203d9afe42690ba43590da34989462e861df42d8a6383c9341294ca364d390d283c46c38718816098865e48b807a29486c287188168778a1e19785f62a58a623fa8d7e6bf809e5528aae24a893248c80ee1418135552cce63cf8f462b38f328098d0e55292214f5cd92253992d298e1c60988815294e1c6205865e19493d50a1c27e0a185a11b0c7ce35da1c6205a1de287807a19786520988fea4878ce60669afe027873e87a80ce2988a5229386c208f61eb04d892a473922e2fe8a963f08aae297a22a3d04a6303380ea03b91f648c89423058aae3cf8e123bc8a6208f61df8718816197826248f61c701ea1bb28c99f185dc3d6231614729788f584fcf3266f4eef22d8c0e2388eee3585c8b3439a523585aef2f588c56b7ca3622a590b2b98ba5637c73a2e8cc1e20788b68518d71205c65e48e865259281965af8ce628b90e201e85f664285062e89ade1f7935e35d9afe5a8809e637873e20596668098fce3cc8ea24fe85a62e08b8a0af96920eb8a364f982b9205c21a7f28d3235586c61b28bda20558df59294fe3528cda0ae873e2fe9c1e1019dad2e8c65e01e96be194964a141923a28b90e217d87c663795b21d396666bf809e03a82da2e88cb68324ba33568d4e80a8dfa34a8d2e0eb84c28728b662e88ba5637c7c601e865243884166bb96666bf821a0058e9a83e98dd6bbc67a105807a19490e26bf80e61e15a1b67181d26bb590b68699096bccefe2725a1b5a89af201e87c21f196be25c9a196bccbfa53f5a1b53f9a1a80a8d7a768993a705a1620fb8dfa7475a1b35e9eed642c652592865e48e90e201e89726b7935e1419afe0279af2686822a1cf9c8a6428cb31b28cb21af590b64296a253f82060b683d62fe9ea22ff9f6f80a8b2a0eb5c8b64294fe599899e74083be56c82da12e5a1b0868226599872268681d26cc5aff7eca0e96bcc0ea01895b21cd9d866429c8a10682067405adf4389391698c0ea0085a3706d802167fc2165b5c09e0085393039821e0084a6329888fd37dc0f60a0e11e04d4143253922d01ec65e37d81420a0923e2158652487923a01e9fca488966a45f872248f8ce648f8d9248d8a9248b894e39fcd263f042830508df601e865e19485f639f96be438964a2158ce60659fca59a96664d7872208a8a8a1419fb20278d7a349a0ca3598cb63f38d563cc8ea280a82824fe530b8798d4d499c75208886c5490c222094518327789fa2294e7f01e814239f966a8944e7f0508e7e87ca24539fc14201e865239f8d7e3398a92288814201e826259a9182490822a4058d262a18fc23f19fb224a883e03b8919)))) (q (q (q (ReplayFast.packedGroup 6 0x2bd8ae23a9a1e6419cbfe355504f413906615885766fa50677949eea15a9c09414d0de43590e286890d1413de8e716855a7ba504b2bb8ae22ea50130068aee0be8ae20ae8afa007852a2bd83e63ce8696412904e42a90513a9caf60f98afa007852a0578aee3a9901242e90661f3a33e8c650672bb8afa2bd8ae27de8da24388d761fba1f234990de89590d6405a1a20688cfa43450132b890660ae8afa007852a162983a2bd83e62bba31a40485026f887561d7a332407901a42ac51220550132bd8aee30a9bce1fd87f23048c0e40490aa41ac0f624950672be801e14a8af62bb8ae28d282ba41a906630a8c122be8aee60ea31a6f3634b089a26e8d0c58a403633f2b882ba60b983a41a4eef24d8eed8ceca32396625f1fd8af61fc8aee257a3422465f371fb87f22bb8ae228f896278fc89a22780ba2ea59633039089162e33278f8da21628af62bba25e8c49f362a88262309915a4249962453625f78f8da2162a21e064826245390922fe909244591722be801e2b890e214a82ba8c0862e1b6905e1949e51887cff2349a33d7cdcaf62bba3122a88c263ff8ffa3f899633038bfa658458b78f8da235da332162516b2a8a311162c58a45a58873378d5545ad17233887ee87c916a1fc8aee2b8914e4248a9a2fe9f3629180b68c288a624a895a2ea915a19798863bba31234991157cdc7ee2bb8ae22e9913e72c87fe7c850977cc9dbe3129f35162c7ee87c8afa0078aee2b8801a3378d5629b8d1e34ca1e68c6815e4258a1e895858a42ea21e4426257287a25e43790d63388732895625f287801e006a33a8978ce21cc8a924fda22624aa30a44d50972b882ba2be801e14a8af62bb9f7a44691524258bfa1b69e1a702853679463473388e7d8d0c0fa30a89158cdcc2a2495e3f78f8ea71fba1f22b8a3323a9631b07ba31978fcafa2b8a32e8cd8d1e34ca332356a06e78f821e3375e3f006801e8b6a33e0989172445914e4248d7a2fe9eee78f8686757633f40190023fc8ffa364a33b2878a962538ce21cc8fc18cdcd528cccaf62b88bfd8cbcaf62b8a1e62ff8d518caca8a35463272668a018c0caf62be8aee2b8917243e90e24459dfe26553d72a593d5670c4da3d74f3b2daa3023ce9b620cc99c18c8c7ee1fc8a46229631f4609fad8c6c9761fc86560798cf62805e1f1d587dd417d11645c90e2417862a007801a424a2da1b6828e6dc9bda6f0868e0ef866e7879bf98c5cd3235463131fd8976451c21a34c8a8d44ed14624c894644e5147451893a44d61f328ea1f18c3c7f625d82122a3630b1fb87f202d8a4622763073638d7e44c554724b95458c0cb6a67d9baa0c39c7d77fcd8677f62ff09890058bec2262a362f7354a2f31b1a2d763686cd787c75642b5dff2bf8d7a45c5bcf6f39dfe6fb85427955dff14d85327035bcf6f39dfe1569e1d8a9c4da7334edb24f9fda3b68c9d8a8ca0a2ab61e36ea9d761569d91834c0c204983a9631cb662f78afd623caa22a78aa64c7958203494d9621c9f227480ba080586f62398fe10c842610e986e621a2a2607588f623981e108842e621a2a661b588f834986e106a09a621587b28ba1e24fe58472a78aa647292fa09894d9168ca2e33981964fe861e3e68e7a16858371cf8732541582f60d9846623840660b58470fc984560dd8c660d83fa61e58db0ec874e37e4bb32cb8bb1617e2d6617840610498d9617d836103985d8bbcb3e82158cb632984d8bac77e0b585ed8abe2ae408591b613989f62783fa64662e7361a2e335e96313cdcc1e5e6427f09f8f358b7c2da01c58cb6328406646517709a91758b6c3e62bd8021611c3ee61162d764a98c6102984563dca9e36958732dc82f160fcb360e482b15ffc37a61c57f75fd983e5ff834263d62d33758e398b3cae62ff62cb12e8b7630962af0988ff5639d8e61eca2ad639d8c61ee98e54e8d3a21ff93958b1c7325b05a3f38aa02e68f58732dc986b01582f92f0cbc20f258572dd82f1605c0620bb533b30393395fdd7f60d4833a61557f7605833e5fd582761aa2c6609833661c62c70c78306615586b60d98d20c49869507caa23048c0e50760ab82aa2b18b0ca1a5dd62bf1c6870e1c093658aec73e1c993798a8c4968a862b70108b618acc0461178b618abc7aa62f52cf50487324b362ab07780812d8cb620b262a72a88be62dd8c398a8caa22a980620435e8315785667045a3b6fc9e820cd9d7d666d99a0cf833a68e599b7068352666629b12583e18a4c3ee8a2c0267d660cf2f6a0cd89ec08a89ccece3765b0789c9b0615c9bbd89cc5461509ad589bc75e84d62673078d69898c81e24e88f9897d14a0085df73388d7a3585be314087d16c9e25e6c99be21539df5897e25e6c485666f1625f14d853a6b8624b892856614e9bc9892dbea1539df9890c94e890624724d893e5ec624325089525ea5663283966188fca1a24e8aad052c14a0084e1b3498e19863c942303a23a35889b626f8aae86388f588ecfd2) (ReplayFast.packedGroup 6 0x3ce944590dc7321d095e990cc62e18f94458fdd80a8fd642f7479cda1019b8d90ad80a20389ad909c62e8cf64232fc9661907c2de00841070418021906ca1e2a58cc67ea64170ef9d1d904cce28cf640f0a39c15843ccb6843640b1cb8fc18e6e39a75264071cc8245476c0ce4765ffb8669ff9900c19626563ff06d96e98fec0f67f15407876940536ccce636c63f3338a3f17eac9461ff9faa2ab63f780d89ad85ac7323388d26331a16a35963f32518fc18fbc0b629180aa849496b18189698faccfa02da1858f9cd5649683e18f8c6563e4a3df0868d321d286ca1b1851a6f8898f0ec83e23558ada337428728e828522fccc626448bb1d59be1201c8368d441670ef86a1058ca36201401326381660588d1a3c7898a22e88be20988223308cba004586f61b98bd419df5e83e8adf2b78af241963db1cc8e7d8f5c65214199798dfc09e8df63d32fc8cb635563cf17da3cb86182018f1c62618e92298f0e3c61c6a3c18f1c4e213b91c98f0cce23d791ca2fea3b232763bf2e2a1ad072ccc6072632f7f28d320868a9e1d8a32e25c85ca85dca8e257a1758eecc168565f877e18d158edc4f213b86958eccf763de8ace3b98d6686cca4e86c63af2e2a1bf2898a9a1ff8cc686f4ed322d881e3b463ab2ad89d624863a706282298e8dbae1619ccd77ede5273d868677e639f6ad9a8a0fe9a9978be39e7489e2e1a19ea18e7e39e744867e739639f1a38682786639b73d8cfe75663971fc8976280571725f97158e4cbfa325638f2a598118e2c0ca2caa2cd8e1c4ee2fe9dcd8e0d7123df9761861c9de861637f03a84fe0b6813601c883e259637b83497618ddc0ea0b9a3553efcfbe8dd840a0fb9d598dddde20ff9cd58dcdd8a6e8841276e636f27389ea07e60db276a0d98dac1a601c62df03a88368b7540729180b6501a1a98d9d04a29180b684963631ff8b967c9635f3039689690da427c3834270954032759401760dd821ea87ba7685d8376087b2797635b0869fca3a68d3205fa0fa35486ce2f69a458d5c83601c504b02d904a8c8635322a889e2cca0857e0ca3a2d65f6343887914fbca127e0503f291a1f2061888a07d4f7f8348d261b485123c8cfca3a5869d346c96e2a68f21025cc0e0248c9a26c8f7e3dd409333893ed000c0920008095342cd0a26d8d191bac94a2e286e9406cace8344f2f3388def3038d6e7d8a159072ca9a2848b8a1ff81ca346496b339896a3c94c0706a80b219682012fdd01a00840ab06980aa07d4bcb2898a9a1ff8cc640f4b5b87c8ad20a147eb290812a2ad428706189a9012cce22848d0e32e8286169804a167469b1da92c9012cce225b8a122a68dee3458d0e1fa8b5a0128b0a3498b8e0b28e463cb8bf630188ba2f2869a3c8515f45782553eac94a3ea525b2b692598d3c0fa476c95a4764ed33388d26303a16d08dc8b6207886e3b48ef23c6823623e4fab2a687fe28b99be2e28f9e3ea9fa67f7898e07488798d2c6d613b87bd8d0ca3e2558ab585dc21a85d86c98cfca2e05aa20d8cbcd3208687621b18516062607705a86e123dc1ba1db96e920bcc0e24d8c9520ac8b63038d6e3f38fd23cc8ea23bf8f8223d8c9a32589c226c882a20b8b8e2e18bf616785a63438ca681d82c98c6cace3c68a5a7d062bb2578ab627589de2468a8609262a32a6a1fd06dc1b605180218a7cb8e2e291b1863cd868634e872878e854f8c20e4f86293283a29d22bca1a22b53f728793f51baca0e1ba46e328386e18a3c70e8ae6247250a2453dcccea3dc5e830cca29115bc56e7a045870fb858537fc8568a34ccb3328dfd4feca2e4fe60d3360a0d1895ca928a860ff2d980c911dcbe611d429f28ba0fd09ec27a0a761370689045837ca4267c53e728d93e5834cd261c09f417decc0e8518d697d0cce23595e3f248883e0085c5b60489523d28f823275b2725ca0dd40fd03e26259cf0888249658c21284d5887084a26d404cea61fd8af600787f22bb8ae28cc9f7a0aea31a404a32e1f8818a1409fce6218c2a6da90aa7d19ed67d09c46104996142acaf62be8aee2b89dfd404e31a2be90aa0079f7a14a8ae20aea3323a9a25671698866da901216299ce08482266c99015621c7ee1fc8aee2b88a3678f50131f486f235d8ae27de82ba42aa3323a98aee0068ba6162988636d875e0bf83aa83490118c6cae27de82ba42a8af68cc8ea61fd87f22bb812a04b811a1f887d2895a31a25689262e98c2a0ee8756404631b1fb87f625d896628d8596396822634f8a8e6178aa68d062572be801e2b8818a337a05f8798d557decda22af812e1f85c5b1fd8af61fc8aee7f38916246a05e1f45bcf74e9dc20fc9ec9673c7ee2bb8ae214187ca049811604b8baa09488a2403902a40e99ce409588740a903a40d901e3f78a962538a2e8d150ab0868d328cc8d5242a8af614087ca0f886c942ac21a2bd8afa00787d265e874e14983e21b34ea71fb8afa2b8a1f23a98d328cc98853a9c7ee87c8afa2b88cde)) (q (ReplayFast.packedGroup 6 0x3b185be32d81626ca8e4a3568d561f18d2e6b183e62fe9d2276b83f27a84e4b3b1816216f8cb680a858a6bf8e4a1b991fa19b983a3b287c635098464179ac5611c0ea0b69845417c9720f682262a38bd62ff93e62caa11a2e297424a79a365bd41633b185f616f8cb619481623568d560aa87c63479f0e1cc9b8a47b869628b8ce268e9f41058ce4a06086528199a0214a905e6bf81621d582e603a984713284ba2f383e5058ce4a0609a0214a865281985f690d81621f185ba3b2966648e819290e41638e287de05886965368b8e1379da93b1c7e216f8cb661b984640487d208b8ec60aa82ba6bf809e2cda44d3b1c5be32d87e261b90121f4822e660a2021b987866bf8ec66b18bfa0588d567c39dfa72acd2e0f94163350a38a0585ac753f91ee54e951e68dc192265598316f8cb61f8986e060901222ea47a90c9a363559f0e3478d2a34b852a0f79dfa2fe91ee1a594da28b8ce26609a3b2e3a24d68dcd428e2816253f86965368b8e137a1e161be46a81745bf86e85bd618e00a80da339222c88a203507f34c821a21fd06662345bf16f8d3261b821a21f81826239066146907e91787ce1409861623cd321b386c663687c6354507f16f8d3261b821a21f86521d286c616d85b216b8d32086874a1b287de0aa89721629afe41f8d562668cda623879a03a84ca210a01628098266178695623c9720818aa2617988e56094da24d87423cb507f3528bda0eca38a2ff80ea41f93e608ea2226b1586f16f887e607cd3208689726118506140811690c981e1f29906857581f08689721b2820663b823a60758470868d32060897265e87d288090661d386ce0f882060ec9f66617986e6114e0328b81920784a53349a47d1a2c8366c945bf21f9a3617d85be1f387c214185020aaa4367099eae7c6a06e78d8542599923a56c868a338a48116fda3621f85be1b9866e47e8e0268e87c6356a00a7768bfa2949eee1509c5d68edb2a7c1a00a0e39f1276c8c6e7c24e0347e866e6ca822e80a9a3a3b28cda2ff8af62f38bda3809afd68ec7c63529e327aa854270845bf68d887e19485be0aa9f0e1cca24a2fe9b8a1f19de67bb8dbf1019c5d16fc652819a38a68e87de16a905e16f8bfe4f98cda8889f5516fc7de16a85be16e87561948bce2f69afe36f9826507996968ee06635087c6352907e058873254e416381989720898dfa60ba11a2a3a2222f5816141fdc2276c9eaa7c2840641f5a3721f9a3a79ea4768809b2a1b99a3614187ca0aa9e666f79e4677c8bfa9155a3721f822e68e9e7a91da2021f4878668d82aa7c3a48e72a5a3740486e68809e927969d7e7809e8e1039a3653f5e93802a0e63b1c09e3b15e7b35687e27ef850690c812e7a49e762339e7991dc87e22ea43668ea47690ca4921f29e662fea48654e649390c82aa7c3a486923cbfa922de5275e84066fa648747b94da3388d26920ca2e91fcc12722647721f9a3a4048506060a4763558d2a14aa21a3969fba91ee4726bf6477802a0e691cc09e0b783a568ec1820f18d4a68ea2021b99cfb7809e5a37ea02a73e9bf20fea45715094fd68ec8ba90d9a390f1c7e21f685068e2a0660f1a4327a19bf673f9e5e2e383fa1a55a3b352a45690ca0667969e6e6fc87ca75f84068e29a3a1a56457404850691587d191bca36396645780aa4528868e5a2cf880e02e83a60b79afd914c5ce6bf809e0e9487f7f2887d6c8c7421cf95d1237c8de29288e521fc87e6c8a1e63548d561f187ce33682ba7c186527c387326e2a24989fcace7d05f0f599953a51a8bfa0a384ea6eb5f076ca9b8a776d53a72ad1ee89f951d6cac7321cf96d16c8c87e392e45608ba1e608a8bfe91a8d4e37ea33229c82162f3a01e0088e028e2866e06c8dbe1f0850204ba4367c19f0e3149f1536fc7de1d585c216e8e4a8889e3a7b89dda7549caa7d4843236f4e4b25c8a360288e4a8d54e031948506380878603a82da1305a07151868659949a70ee83a62dc9f8d21fc22a2a2821621f9b2a90c82aa2698502049811690d9a061f28d51681daaa6c89a062fe81d247b49a790c87d21bc8d5680789a62fe953a892d1ee53f86963498a2e86d9a527d05b2b8e2a45691a8bfe1f88bce04ba4327a59e7a3149e8521fc22a0858a8a29c85061f887d2404a46a3558cda80782ba21fa2022698bfa54e91ee5478a2e83249a775e9b2a7949bea892a45121fe21a269880e02e83ba0e9887e17785da6c9646b352a42b915a429919cb8e524646369499bd661cb8e66148872218fb5917c6ca1b3874a7d7641f05386c5886c9de276a41e17b5e7f2a782268865a1379f9bea0d09a116aade6608e9aa9913c3b60b782da1e1643390c923a18a91c1880e20291392397a2dd7a79f8c567a260872d1a085916c9d22a364572ce8b3e26b645310194fd913c61e592644b2848a265f1644722d8932307a23a35b644320d88a990fc932877643b28b815e0aa8ce23499f423f38f323818d0e34581e232d8b8201d8eca) (ReplayFast.packedGroup 6 0x91c7e204981f1012c16201286560919fca05f907d091c1620128656338865e17d8b9e2e382460578186178905e26e8a1230d96b5178d6668849761091c78a058804a19786562e78b8e6ca87c61f381c608a821614782462ed8a4602a8ced091ddaa6d19e2a7a784ea15186ee09d8e263a7404b05885e205f804a1f28246269821a34c90661b149a705885e209191aa01287ca2e79b2a269946b3a9a3e9269cb8e2ed9e6226982aa66651ab1418049091c04a1f2816217885060914b7b52c946a2848a9a85a42478f8817e06a824646a85ea2768b7a08080566f882f546ae3e205f8adf81b852a34a8add012c16217889a60124ebf3af96b52e7d46a515819a2e749a73a9980d012c9a6058804a7eb81a68d94b9f5118996515404b46a81621f485e205f8cd2012874e34c822641986ce636a3e5012c1621f491aa08b878610589a62eda2221788cd23a987920aa8b9e03a82022758072124a11a54e869654794fe562862a01251ab269816206a9fae2eda222334a44a1f4875665e82aa0f6a11a54e869653f862a4174b9f06381a68c08791269c16202c91aa05887d217889a62e78d321d38d5680a83ba0e98b722ca82fe2e981a67eb4b9f46a81622e79fae063a3028fa4b9f05887d246a822e1e185e205f8ea6008a1868df49a71f4975e1d3a00a0ee83a62698b9e7eb81a60bf575f05f975e7eb818e069a302008575f80289a546ac162178817e02c87d2876997a46a852a1738aea65c51ab3a9a21a3014ebf59296661868049178c16208a821617881f133bc2161628021334e1f228e81862348b5a1fb80aa7ec45f3284a179178cea63af424717c85e233b8529058c1620918cd246a554b3d7921146acda267c8a3e2048a06523a29e2ed91aa17d8ec6417926e60e926146acda267c8a3e204948e2eda29e2af895e24a89ce2a78e4a1f684d2140a1621bc8f5e46a92128d89205523c07a1418e4947ecb8a4174cd35529fd628b8da2392880a1f79b0e17d807a3b186f22ed975e25b8a9a60e91fa2e38cd2417965547ed46247e948d5d7cbb628b975e5cf94922e3905d5d7cb8a655819228b8ce2417975e790583b2e29ff1607c1d607786e9552cda246fc12e2af51ab46f91aa46e896e2a691fb0838d2622d8a6a7d0481366c8811004cd261cc9f423f28fce7e98011392cda21f84247058885609185f601e8e4a4708ec62e39272417cce234987328104fb3338a24e3864e4b05882463928ec77f28c925524e4b058824617d88563388e4a5d8a33e5994e4b338807a17d8d261cc9f423f38f323458b8e52ca33e5114cd3331816a89da1b5328cada2b98ba9232cbfa3274247091850690c8246140850605888ca34c9fca3249b2232887ca64199028584ca308698ea63b8a5308186c9232cce209184d2058885690d88ca1f2a01a73f8ca257a953a51a8c122fe8b8e29448cb2328ca257a953a51a8c122fe8b8e79a9e6683f9e61328cce23499f423f38f323458b8e1a583be5094c9334c821a1d2a41e8e948cb0f69ced012c7323499f423f38ea23cc8fd63f2819a012424705882464af88561f48ce22329fca65e874e47b815e49592162fe84da3dc8c123f28fce3f49fa63cc8f823c38c9233f8ca1232c2460588ce21f486f24af92720838d267d08fca3f38fd23468f323e08ca223288ba88048cb49c921630483da47b8cd213683be8e4a2ee2329cc1328d3ee48e4a5335b93f232445bf2568371091c16208b87d21bc819216f8246294a2021e18416328964a5ad96668098fca3f38fd63cc8ea20124ca3331976230dc9965c44a5322e8a5233195b253f966630483be1368ca22fe9dde30d9ccd328c3da7348b877e2a055294d6b6562976258a862e1b684da75c45bf1f4821a34c9fca65e874e8e9a20225f814e1b398da7ff820662f98fa31298fd091c1621f486f22158e4a0918d56347a1e60578a5222ea20216f9ac5294cb863c3a27e3c142473929a02091a2021489cf9091c1621f486f2404885622e8b862a68a520578f0e3c18ace3b182465994a5308aa02a7ec8ca291c95b2599a4323388a51392c1621f888563528e4a22ea2026b18bfa75e9e5210183f26fa8f1673d4e4b3928b853b1c62e9044e4b2a683da32895b253f9666334c3be2fea2a5328c16a18b8ce285e4b875ad976258a8ce23498c1218b9c8916fcbfa7a3416386e81610f1c7ee8c489d2396416316f8cb605883c67f28e9a1f3981d0f1c16216f8cb60f18d5a35587ce1f28d2a879818214a8506140811690ca4366aa9df27918bfa15294fd0f1c16216f8cb690a81821409a0280aa43614a83da0f187ce1f08eca7099d267ab83fa53f43c7141a4328e2878a0f187ca7989df273b9e466f78b8e2e1854a32841633b185f616f8cb6058821a7f28d323a6815e0608d561f1988e7e2a33241f8bf21b285b216b9afe19483b22f6879a03a84ca4f98b3e309a222396883e281807201d8cd238091ee470929e33884ea2529f85334ccd23ec8ce23454163))) (q (q (ReplayFast.packedGroup 6 0x1898bca36999be2e2894a3e68f9e1458ace3b997627d08d322938a5e6558d51493c65a8675223012967e012829e493979e338a3ae5de9252057a21217d86064888cf9494dfca50180065cb96e61b68d264f8524f44ba231488c1aa5b9519f46784653dac7fe79d48e73cc93ed1a7cf9a4fb45cf34c87fe2a68a127f2815e87f8f127e98eea3e788e68f48d05145cce20838732349905e7d08fca3f38e963cc8d06158853e1a7429f01285165d7829e1734a6b0838a69173c0127f585ce4a58ce21c689363038d6e3f48f824778cef13ba391173c0122e2894a1738cee7f2815e3da86128f0a32e493925220786e13dac94a2e28a2662f92b647a8e0313b8091173c0122e29fd62a789721728cee0868d328c49fca2a3986204b812a79f8ada2b98af22f58bee2e986ca1b3a3867d79fe691485ce3ce869533bc94a33b862648c8ed24884cef2e28a26338905e66f8e0249a479f2529a5d0a7c01225798467f58cee202829e1ee87aa1e7a3c62e2894a7b19eb27638bb61ff84fe552429f7f2815e0049fd6611829e3da8b8a25298be47a8ce22fe84ee7e14f6b7f2815e0049fd6611929a338a21248a4cef00498467f58cee498926e2e28ce286f922133bc0127f5822e1bf99721ee99828f1895e2ad89d67f598463da80fa2488c0233b901a3dd4f6b2e2877e5529f021ff8f6a7be5983252a3c565cc6fe0049fd665ca0d23f68eba8d291dd65cdfd6611829e47e575f0128516004975e65c92815d7dfd649e881e22d894a2e28c0e5d7a12965cc0127f5927a2e298464a18ce286f9225655cbf22384df32628f127e99fde3e78df1641cb8e34259031b298fb2fb88c54fecb8a4fe495728f8832255889d244c7f22444013097801163bc62e1879639004dfd600458eb2fc88dd62fca9a2e2a1fe1b89fa626f8f9e66f50c30579fc9004c012430862e187966e58e8b8a252a32e001959e5c9c74267050c30048d320868a9e7f280062fe90c28e9897e0538a8e1b186ce2fb820679f88c6128849e8ea50c37f2821a34c8a9e25c85ca2a3812e79f8ada2b98bd62fb8be22e986ce1b29fe67a2401309780113e8d4ee53e8b8a25299be1ff8fa1004c012430862e59450c300496520048ce28cf972a28c90bf3389fd65c78ab625799be5c98e033e68ef28504013380862e43090be34987327d08fd27f58efe59ba1420049676611967957cc39a19d4e037f58e0262f966e9049775380dfd6083819228b8a32172895e62f966e5dc8ce22658d261cc905e30396da7d08e162e08b8e7228fce57c947232d8e060b584fe39689aa80d815e0eb807638058bf28b91f961bcbfa23840131ff8a9a25b820e0648a2e3388011611c95e172580b0fb9c1546acb2a2e94d1b22d8d1941fc4e213b94d93acd8460084cbf0b683ad1e6c0ea0b684fe37e84c1145c04a145866a880879a48e928a47b86de3699e5d1e6c04a62f825e32f8516880804a19a96e6339a33e5e789723699906858451732f804a1458d3248e90024a2821a1c68da63a68d522ce8eb2485a2ce1e64eb333886261388c1235b8fda47b8eba1b787bd30dc0ee78f451701298be097804a32f821a34c8eb230d87621b186ca14583d641fa3a530dca2e30d95fa3698ce23048e9a8438d6d3acccbe0128d3208686f21b186ca145a3a63ac83d641fcda634c8e9a3548cda2ff4eb31d095f932fc04a46a8cbe880804a602928a48e907e4958f2639e8eb261b580b32fa202012866a60298bf097967d602c04a08b825e5b98ce63c98722144a33e39e979e3e69f764fe8cb62e0980a1dc99be2e3977a5208a3602e84fe3969fba0ee580b5b98ce677c86e660299be5de4cbf0128cbe46a583b2569f9933bcb8a2528c9932fc04a32f8ced29acd2629aa0d132fc04a30d8cbe097983a8348fda3ae986f8d291ed5c4c936034a3b932fc04a30d928a32f8a2e0128ce2417a33e5e78b8e2e294825de82d613f93e60ae971132fc04a60e8cbd611c1b20b7809e03b883e01c4e1724d80d208f8e168ee4cbf57e928a28b8c3608b8da61df9e72338905e32f86768cf8b822e28c325e7977a2568a3620c80ba22a583b01294695d7cbfa00157132e08b8a0eb80ba5de546b1cc871a5cb51ab5cb825e49c507f4a286fe49c4ebf06c868933bd67e097923930dc62618b92892e7de5a15c9bf1058db066f69dee1539b1d012c16283780492decaee2be8cf68e549a72b88aee2e9451f0e984a60ee42472bb87f22bd87f68cd404b058804a269824605f851e0868e9a34ca0fa8bd451f058824606189a6012815e3389b2a2de85f619785e22e78d262e39f424178fce2848ea214796b52dec22e1f687e21e1841613e8b9e0aa8c363af451f8848f265c44247269804a0589fca08a8a8a3548dfa085851e091865e2e78b8e8e29b4a7b89e3a6819d51269c04a05886563e4a3e2091815e269946a204a2222ed9e862de96b660e96912dec62a2de4c370578b7a18a9e5e6fd85761509e9a81b9e05269c65614187e1) (ReplayFast.packedGroup 6 0x8a1865a886de13b8cc68df8b8a34d871258540970998eb605c84e650e8b8a0128a26212965a2908c062ad8b5a257851628980965d386ea5d2565b417975150ec26601284e62898b8a50e56435a89642592ca4230143d72908c060f5543b41796593adc4e63ad8626099825e012922d3adc266097804a4788ce21c6922e1b784ee3ad99bd419c2de01c4f0305390651c2c70a3c04e0308186cd178cb8a82f417305c85e21398a2621282663df8a422ad892a257804a380862650e4e03012869626a8e025274f7f01294a505ccf7e139884a2ed8b96178822e5ad84f20aa964a3698a9e29083d68c48ab606aa12604b82026338f3a0b98171592d95a657a1613dfcf7e17842371ff82353dfc26618d84e62e58a260128ce21c6905e3458f9a2b38d6e5d48a422ad8c0e257974937ccce281045e337c8aaa09785e201291b5178c25e139884a37c8bb62aa8b9618d804a19d82aa48b91e20a39be5139d64a1788a421398c067f58aaa08b83d6301871a01297365bb820e3df9685139c5e25928a422ad895e24a9fd62aa804a7e0955a5eb948a26a97aa1398a1218d8091501c0b650145e3178964a7f2818605f96b6099804a59995765a88a4624486de8d4812e36984ee76856b77f281ea6038126639a3111a7cce61a78f25501c1a68b745e359285e25ad51bb69493ed178c2660128cd25b186fe5b986d217897de5c0896b2848cc625a45e31789406876818652997de33191b95b9c2665b2c04a5a856c70129751178c5f6184862617856b709996655a3e1ea326566701297b1592cdf27f58aaa097963f0129291552c04a4ab54430c6a2b537cc2660128df146ec4f22e38d35468d1a203491b950fc2de8d552b702881be8dd526f7f899bd49ac5f634552232578ab521cc81e24b8871487cb3e2ce8e59414d66e50c905258e429f24f881e0348c160a750cb24f881e03490c947eca2e1878ce679050cf098927d3afc62a3af50cb1ca8c165b250bf25298bd414ca2683d4fa300982a13c4e2ea17a4f031c495b9025c0965b14eeb24ba1a53afcb963424df309792ad34dceb63424ccf3be890126acb8e2e29489239ca422ad488b3afa0e51efca1e64b46eb25b8ce60668df10a7cc9a3c0890102ac612189863a487404b0a780aa2908ab6012a1f206189aa1fb8b46222a229072cb8a145404b0128096072829e02a8a422ad892a258895e5dd950a5e44097072829e02a8a422ad892a012822e02587be2d6895e0f586ea2398cce5a3950a5aa48e734d973d1bad6f254297090f5ca422ad8a9e0869fca34ca31205f9066603811a84986ce1b1a186080878219982da0f580722789e7d025c1ca0a780aa29087be7e086ea0a780aa2908c060a780aa29087be7e081ca2ad892a2ed882a25788e60258a264178d375429759025c82a5ee949222d84f202548e72908ab62a7821a7f28d328c4a3b604b9d7676498ce1e58a8e79f9daa2b68ae62fb85aa34d46eb30186e920acb8a91946eb18d862651045cf1cfa2c5072c5ce0a780aa2908ab601286ea33887be072882a58e966e1cfa236257967520ac6068eb96d9072c04a17387be0a780aa3388a122908ab624a882a0579fca0728d261cc905e3598b8a3f388e659b46eb173829e02a8a422ad804a06a8eea17d81fa080815e01d896230186ea59b862a51c4eeb1738a120a780aa2908ab624a804a3388962301882a0579fca42f905e2e38b8a51c41cb5c781ca594482b284a20e62f966d173c29e02a8a422ad892a173861218987be20a963e257950a591482b0a780aa2908ab6173863618987be24a895e301943e54294351efdfd602a45cf284829e02a8a422ad892a25787be33185ce5428b8a62f905e0579fca59745cf0a780aa1738a422ad896225787be331871a3388a12260892a43390ca58f968a8d78dee35b80d23f3882a3cca08a13b8fa1173ca120a780aa2908ab624a89622578c061ef8cc66618ce21c6905e3458f9a2b38d6e303a35e173965d1efc29e02a8a422ad89622578a9a284892a1ef8ce21c6a17a343815e3e69fca2b38d6e8348c0e5ce4df32079e411efca9a1ff87bd30dcb8e5184a6b18a99051efcb8a2898df11a7ce7a1a745e333e81aa59240ab48880aa0a7804a33485e229180b61ef815e43896b6338896e2848a9a2f296ae22d8a6a599a3ce85e8cb63698e992f2c832256a3511efdfca51aa1aa17d94fe59985d383485d28d245e30a78cd29128ce21c685e2057817e41496b65a48a9a1ffa1fe3c18f122b38eea7d08d6e2978c022369f6224a892e30d96ad178c29e17885f618da19e51145e30a79fca334a44a5a491fa59940ab488829e0128cd22f28a4602d8ce21c68da602a815e05f85e234ca35a3a68d52821a1da8e2891222945e3189a212178a37a08386d23f6a3823aea1da1ef84f252c40ab02d8a467f280aa50181f6063a302849525320da1252f2c29e33486263388bca5f193ee8848f9a0578ace7f2a0d25d04bcb0a7804a334871a338a44a)) (q (ReplayFast.packedGroup 5 0x9068aae5b88f46339860684f4eb721b87122aa869e2128a1e054809659c967a58e89462a5a1a23398aae0578f463cc905286785f666f486f1c48aaa1a78152025886e3ad97863318faa3af9476493815e25493f53eaca923eb8e566044eb72878a962aa869e2518aae3d18f3202581521c4886e9068ce28f6972a390947e30189ce2748da68584e432e5862a345486f287967259e89462a5a1a21ff8aae0578f464938f3282294322e5886e3ea88791c4caaa1a781522129f811a7c0961a78711232cc0e85f8f851a7c0963ad926a4af88ca59c96de5e18606331869e3908e85232c8ca2a5815249a92be369809633880b6287894e4dba3da50185f618181f20579285501ca1e2ab8f463cc87be4fb8cb63a697294dbcaae3cf8ace431963a8f68f72594959e7f294061e448cb49a88ca05452bf49a815229180b6287809606a8cfa07d85f605792be59c9786338a2594afc152876926a232c0b623251af2a5a4453adc152025976e59b8ce23ad96da0668606265971e7f29f82057a2125dd4eb7025976e2a581524af8eb646b52bf7e08151430ccc61a7a22e390d0c25c84a6b2878a923318e4229a528758e93f65b8526b33481513ade1da301924e59b8a3a0578eb64fd9775232ca1e2a5894e2ab8f4a3e08152291940a057809649a93f6232943149ac09651f88cb2e388c946bca1e59b94725dd8eb63318aae1758a69460cd2637c4fbb276a19121ccefa82288713eac07626f926a07c4f0f2e3a02134dd81e3ea4b5b252a14230388b62078efa85b8a5a3c7415305480962d68ff649f8ce20128a962538aaa287a3da8778da64978f3e3d08f463a69fca3bc9fa63cc8cb67ef815e3c38d064a18b822e29afe34d92792d6c0960648a2e2d69fd6004976e2e28ce23ee972234c9fca086815e59c862e66f8f9a3bc91824db9785460dfd65db8a9e25c85ca6118a8e24a978222c9a593eec09628b851659c4b5b0258b593adc952253976d1a8ce961a84d3702e9182228a2de25692025c49281054c0963ad8aaa7f5804a34d976e26a967249f9476289807e0648ce21458d165c88fae7f2815205781e13adc0961c48a1e09891ae49f8b8e2a5894e2ab8f4a3e088cb00184ea2324d3734d91ae18a922534dc62e18f94312d6c2621c4c04a5e246eb0098b1a0a844e72578fb90f5c7fe4af41731388f5d025c1723ad8266012809618486265904097099804a05c8eb602c84e6212822e0259fca0f5818605f957645397de) (ReplayFast.packedGroup 2 0x2e29c591a7c6a23f2415305480961c4926a1a78a2621b978a5e18a422ad896e24a895e33897822078c0e8efa1511a7c712025869e7f5804a5db4eb7069802121bc71201244df1378f5d1c4c096287871221b8eb63af96de5e18ce618190c13afceb621b87122aa869e28780962518a96))))) (ReplayFast.packedGroup 0 0x1f5c75619487d51c4c2e68da46a3))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(1,50364460),(3,32944540840),(4,2078722829643056168473),(11,62248169),(18,8812358572575),(22,4439367835568378503),(30,28504847017),(36,1182775028169827971120),(37,13211351155231),(42,12527377613369),(50,31870799016),(57,81543),(63,13355108344975),(64,27824827527),(65,14251015873679),(80,25952604724),(82,26078947974),(84,25803420191),(85,31590016667),(86,56966798),(88,6486178581737525),(89,2898338761752725707290),(92,4264466602818607),(94,1081191693958719480836),(108,50949783),(109,26079997589),(112,33215337142),(114,2310106375363783199),(124,24736245896),(127,10315903189158404),(129,29851475115),(135,67224277),(141,285798432734124671551967775),(145,27834277006),(146,21381065870),(147,25543128214),(148,25543128206),(149,25543126158),(150,13078081645710),(158,20075359784997),(159,20217631100425),(160,14319735619214),(161,64072345),(165,10277415978813956),(166,10280715588489253),(167,2309507622560095775),(168,10280715587439108),(169,10280715588487684),(176,10347922430381574),(177,15828877659785),(178,10351220965264902),(179,10351222039006726),(180,26757124263),(220,14321480457864),(236,62217387),(240,31858449579),(241,32805062331),(242,10492233332577802),(243,32138419371),(244,10492234943714826),(245,2069859743371461167640),(266,8142874722520726),(275,4294123577359228424),(278,151305),(284,10384342939601924),(285,62743211),(294,62740135),(297,16036111404687),(311,4264466602024489),(313,16385488817327),(325,2310107476888676895),(327,1700385279739406917256),(347,16789579000341),(353,16241430648357),(354,51216927),(357,28641167508),(360,2310107472457124889),(367,14251955674760),(370,59091664),(371,6768205708164639),(372,2310104793339424813),(373,193377),(376,6633810580962841136),(377,67236981),(380,1182775522676794748948),(382,13218607067193),(401,16240626391589),(418,8670639898832007),(420,49114783),(421,44062760),(422,25144671894),(423,6903811391202546714),(424,2310107752983204400),(425,609998467073489718512660),(426,32140254375),(427,4511425016226477739),(429,850138314648433494024),(431,25550480554),(432,6415533341962798),(440,1876493624525753364),(441,25012299413),(442,10281334062729737),(450,3357093644413465631),(452,3573301691450724487),(484,26078423686),(486,8390192083587719),(487,5912387944550011462),(495,1182775522677467684920),(501,17618138128041),(506,59060873),(512,11406618723912196),(513,7614420870303879),(514,55677125),(515,59871429),(516,34415415493),(517,4257672983957496877),(522,7472853358531156),(523,12956659537975856),(529,1163827537165161588665478),(531,293118359091137918074629140),(533,15421656855129),(540,6037925164612880392),(543,2309326380341175855762),(544,4439755275993715350),(545,61186757),(546,4439367628213546645),(547,26268051992095),(548,61180553),(552,15970888681608),(555,13237654825243192),(558,25952349871),(559,6129159136271952404),(560,8282786366043278),(561,61447371),(562,2310000273301736510),(564,55915673),(565,4262816395059247),(567,22829382801988),(569,59089049),(573,48062111),(577,2162419628380009352334),(580,52792978),(581,16383207118022),(582,14321487285390),(583,16383207117966),(584,16383207115918),(585,16383071587470),(597,15489718126728),(602,2310106167325256223),(610,11970670340647492),(611,17212405537963),(612,11970670340647444),(613,4511922617346582),(615,15283958404762),(616,34418802329),(617,61182147),(618,13766475698764),(619,32805062804),(626,14926294496611350),(637,8706511870202504),(660,4511425014614809754),(664,46484105),(666,2310106995448107540),(685,59093200),(686,67224265),(687,67224272),(688,34418831568),(690,26268051997239),(691,211839),(692,64327877),(695,25011497618),(723,55675557),(725,31319215759),(726,2310000823057551894),(728,10351839440555526),(730,6203878968185385),(731,4421141779874664584),(734,15284766076054),(735,1182721196700620333118),(737,62773934),(743,4401998446356097557),(744,605581067188650991722552),(747,16317849112744),(748,16867604926632),(749,61182120),(750,13766485398046),(752,10492439491008010),(754,14871915500168),(765,6414433028434974),(769,29039088281),(774,16998722261159),(780,62758062),(781,3609435556244918330),(804,7472374888607893),(808,61723304),(811,33199580821),(812,6697905711297685),(815,4185544952321740935),(818,12806295993407),(819,14785006177913870),(820,109209),(827,6633809821016818221),(830,27026076310),(834,13238136269230136),(838,14680278366460442),(845,2310108438563426841),(846,8424900260371610),(874,4992312894565125124),(875,203559),(876,6777925769841634869),(877,50687647),(878,3479087575113048270856),(879,2365440418530687476269),(880,8283611403474586),(883,203529),(885,207625),(887,199439),(890,207631),(891,2310000273301732366),(892,2310143831646960696),(893,14321485176991),(894,62223531),(895,15421656838740),(896,4511425014209797274),(897,215833),(898,15487971180185),(899,2861373215666866762262),(900,211743),(901,1425850945823847446),(902,51304756783),(904,204577),(905,207649),(907,201509),(908,4617957640820780597),(911,13975077886396932),(912,3470297994296360725033),(914,30249676976),(916,62773993),(917,220001),(918,32805857988),(920,217903),(925,213813),(926,211767),(927,1182720738959646817339),(928,62773988),(929,4265293523480596),(930,27836125855),(931,4293623424367744527),(932,204601),(933,213819),(934,67233979),(936,215863),(937,51217049),(939,208745),(940,14251017982610),(941,26078424722),(942,222017),(944,201541),(945,14594482205336),(946,9023990740877365),(947,208709),(948,2310105826418004539),(950,1182540840989068910600),(951,78869),(953,213837),(954,22967089928777),(955,2310143626026458701),(956,211791),(959,217935),(960,33602234005),(962,6633810580958384688),(963,13238136261865001),(964,1163476399381655666900118),(965,48846501),(966,14539266403634198),(967,14820741380344854),(968,6903811391202550810),(969,10915478337514015),(970,14539541818414106),(971,2310105826417998862),(972,215929),(973,7261190925090863),(974,8174891275718697),(979,67233947),(980,12666426124821),(981,13357530562185),(982,7155734524663464994),(983,4264466602025007),(986,2364720546274667172408),(987,6697699689193129),(988,51304754735),(991,4041145052993441823),(992,217969),(993,11759150178277958),(995,7614211478072463),(996,28636704409),(997,50931846),(1000,10280715587439113),(1001,62747819),(1004,2310107476888678447),(1005,61182149),(1006,33200091784),(1007,4403828865614538797),(1008,1182793535769634971710),(1009,6132946891992628),(1028,51217080),(1030,55463674427),(1039,14665352819350),(1041,25953123990),(1042,27028967577),(1043,8601229325293621),(1047,2310107476888678431),(1049,3573301278731210887),(1050,16383071587487),(1055,15416541872689),(1061,4295746327951757392),(1066,58820225),(1071,1182774465013311893524),(1074,1425710002177061910),(1075,6765857840594975),(1102,14183106921041),(1105,29851489467),(1111,17622434922126),(1112,3753263213694968877),(1114,54363835),(1117,3031988538779652126),(1120,2310107476889466424),(1127,6903389177123722254),(1128,1903155066357981917199),(1130,31870799048),(1131,2310001441532836911),(1134,6904026559675658293),(1135,67224241),(1142,27836125711),(1150,1182775027756162626070),(1159,31869743317),(1160,59093199),(1168,25550470798),(1172,7613663746273928),(1174,64345812),(1177,17205822317727),(1179,11584470781563448),(1197,27025825415),(1202,25550470806),(1203,3356811769602137128),(1218,67233940),(1230,7259959074774046),(1252,50953375),(1256,1958964517782580133918),(1258,15418974089336),(1269,4265433515727416),(1272,2202018058281445919),(1273,60140233),(1274,295535712162958065967576086),(1275,6777925770109284405),(1276,196465),(1277,2310106995455191572),(1278,13238136257932825),(1279,67224217),(1280,26749511816),(1287,15347841293864),(1291,26079997574),(1295,3627344474259656839),(1296,10351839844781577),(1306,7894518477127199),(1315,30254662313),(1338,21381065743),(1346,1995009074858024540745),(1353,62230725),(1360,13238136269221944),(1361,3753896878680609340),(1362,4040582103040015896),(1363,16384415342282),(1364,14868151087752),(1365,1483949446017396906406933),(1404,16037456470680),(1423,1847417107871984270872),(1426,30247047833),(1432,4088820295309897),(1434,81556),(1443,12428894231633968),(1457,4041778371691050015),(1458,7890111706458143),(1459,59089089),(1461,26082616457),(1466,49888918),(1475,8812203231255706),(1477,17211334433939),(1481,4264466598091295),(1497,1118157804029904973844),(1533,8178123507044393),(1535,31320526473),(1538,4617465059608910379),(1540,24206461155401),(1541,12530342776463),(1545,8178122433841193),(1547,15348110280749),(1549,12806266837023),(1550,31998186126),(1551,61164169),(1553,59091663),(1557,16448428265639),(1559,16247773284397),(1562,15829951401609),(1563,11687544482993197),(1564,16036111405223),(1566,4511928658193945),(1569,50683551),(1571,13288006313114),(1575,7860431464978981),(1585,8847939646900418),(1586,7860432292323373),(1590,31860293291),(1591,1127379907709361221167),(1592,34420935848),(1594,22846696888900),(1595,6767922642973209),(1597,67485376),(1598,54105771),(1600,8810276530517658),(1602,31602362568),(1606,7860431487017005),(1624,49897119),(1629,26887639596),(1630,13288006053552),(1631,54887583),(1633,13766475698740),(1638,4186036773160776233),(1640,14311925762056),(1643,2364142396675182580260),(1647,13238136269738552),(1651,25140472974),(1656,63530651),(1660,59093185),(1663,26082621065),(1664,124653),(1666,16383207118025),(1667,4185825808144715817),(1668,2180901626364667392041),(1670,3176525669672703001),(1679,20149716407823),(1680,2365369278208000687145),(1681,64346858),(1684,196473),(1688,26084189327),(1719,8177439543233672),(1723,62233803),(1724,11794885380705302),(1727,55936134),(1731,67224271),(1737,8670639898856598),(1754,15420864169553),(1762,8316592178887725),(1767,3428939870628241453),(1779,4258728515105497133),(1784,25953923247),(1816,4617890167421950501),(1834,65893547),(1836,15420057506400),(1883,6203733590430247),(1888,17616928309313),(1917,51303215726),(1919,8530729333014657),(1923,14871509417625),(1925,558200063828146558086152),(1927,17618138128559),(1931,8316592448919611),(1935,8388202042303630),(1936,605581067188031169523734),(1952,10280715185572361),(1997,59085507),(2000,26268052025918),(2006,10280714513697284),(2007,32528492181),(2009,120485),(2010,25949978262),(2011,8354456611933320),(2012,16248964162108),(2014,6893260617750973502),(2015,11406621544843780),(2016,55939225),(2018,121575),(2019,32944540872),(2020,3470297994296363876917),(2021,64084155),(2022,16383207117454),(2023,2069644947111735751726),(2024,2365368574519478876717),(2025,213845),(2026,1182684710162629171785),(2027,13837351070856),(2028,50935430),(2029,65887403),(2030,101029),(2031,64326293),(2032,22860613667),(2033,41757838),(2034,95892),(2035,27836124337),(2036,13765129299998),(2037,115401),(2038,5912387943879447048),(2042,32139233480),(2043,10351220562611727),(2045,25012299429),(2046,27028700825),(2047,62741675),(2048,67224280),(2049,32529540757),(2050,125605),(2051,53310635),(2052,51728549),(2055,32932193938),(2057,51304756791),(2058,121509),(2059,199467),(2060,61165733),(2061,52529829),(2062,61170341),(2063,33604335282),(2065,60644523),(2066,201515),(2067,17209720669850),(2068,32812947635),(2070,16318115456154),(2072,7887907310047788),(2073,62214309),(2074,199463),(2075,32932193941),(2076,49888921),(2077,960764735757185739289),(2078,64311461),(2079,15828877659791),(2080,4439367835572841607),(2082,215881),(2083,31332585639),(2084,64084123),(2085,33749059778),(2086,62740111),(2087,25684173479),(2088,6904022703862214704),(2089,32139498158),(2090,20149715357199),(2091,119461),(2092,32677678254),(2093,25145463962),(2094,2310104793070989353),(2096,6486041818647176),(2097,8177645701639816),(2098,4265292308705335),(2099,31856088719),(2100,51302924859),(2101,32931145365),(2102,33200091796),(2103,59081369),(2104,207685),(2105,28639308422),(2106,28639310982),(2107,33736451730),(2108,55936159),(2110,32931145362),(2111,32140284584),(2112,49903274),(2113,62245035),(2114,31870771879),(2116,49110687),(2117,7472853366680201),(2118,8174891812573229),(2119,50937481),(2120,41757759),(2121,14869485392006),(2123,14645507925258320),(2124,1182342260393806694420),(2125,25953123993),(2126,1182793253124677598222),(2127,14821433013735992),(2128,44849470025),(2129,11760047558270534),(2130,50937495),(2131,26268050971723),(2133,2310106995455191577),(2134,11759150178277902),(2136,34418042043),(2137,8177644761352201),(2139,1182793536661375194182),(2140,1182793253674836061721),(2141,1182670886025278792752794),(2144,27834000527),(2145,26078424712),(2146,14868144796296),(2147,8396819439178),(2149,41759374),(2150,26079998613),(2151,24740442772),(2152,4510276845343252),(2155,267108216933409800418992867807814),(2156,22831403409485),(2158,59091649),(2159,1182775521851219415605),(2160,26268050945583),(2161,31333140553),(2162,67228389),(2163,26268050947119),(2164,997784500822728020500),(2165,16036111404678),(2166,27025822361),(2167,12393708110520397),(2169,128660),(2171,196407),(2172,55937177),(2173,24206461153357),(2174,2310143833263353912),(2177,25550480538),(2178,11565304672823),(2180,1182775520544470100500),(2181,31466037963),(2182,3915962913735135890),(2183,7894724650221080),(2184,7895065823597152),(2185,2310143624550060606),(2186,14869485398152),(2187,605581067610862919118868),(2188,55936153),(2189,4509038819966007),(2190,3534861210083680886346),(2191,12393708111568457),(2192,27701330513),(2193,30117241423),(2196,10873808906265),(2197,24206461151824),(2199,59088579),(2200,11758256689549838),(2201,13449242626260015),(2202,10461492041759),(2203,25949978266),(2204,166665),(2206,11439874102266884),(2208,32946890917),(2209,67217573),(2210,10280714513697289),(2211,13219145481783),(2212,3665026206672904),(2213,11970671011736084),(2214,31451860623),(2215,7048439722725912),(2216,11968745252885012),(2218,9292596612697092),(2219,6874167943152192),(2220,20218434833935),(2221,10351839440555529),(2222,30253334158),(2223,12806291751487),(2224,3826102565609973824),(2226,2208608547120529364110),(2228,150281),(2229,4511951612099257498),(2230,25009398918),(2232,15416550539310),(2233,30110450222),(2235,62236869),(2236,8812405491328154),(2238,17209720673429),(2239,13420730565151),(2241,26222854753),(2242,27970078361),(2243,33612727967),(2244,58295995),(2245,67229883),(2246,3811562759659986648086),(2247,8176613294420616),(2248,15969947562632),(2249,2273370874297187904661),(2250,67229851),(2254,32808217284),(2256,59088585),(2257,1182774782155175263291),(2258,5769115597764587565),(2259,27836125871),(2266,6977933679333511),(2267,28368253588),(2268,4258306301824622637),(2274,62247592),(2275,24206461147721),(2276,6633809821016809517),(2277,16934844335766),(2278,2254762350482360162346),(2279,4257390680574286350),(2280,4257602202076471341),(2281,28494606482),(2282,16385489084046),(2284,6651824773041003070),(2289,7047336037483065),(2290,14869493527176),(2293,25953136297),(2294,1182720738959646815775),(2295,14594482204855),(2298,27028713625),(2299,27028697748),(2300,605590344357248633180734),(2301,32805046932),(2302,54345366),(2303,26088128149),(2304,4511922617346585),(2305,26268051731999),(2306,605590290314053105514031),(2307,4617465059609958953),(2309,4617676165844065837),(2312,8346679073872457),(2313,2310108438563416601),(2314,32811362964),(2315,4617890172271352362),(2317,7894104549654047),(2319,12393708110519885),(2320,8177645701632135),(2322,7895894752280665),(2326,17209049584794),(2328,13484426874360376),(2331,32805065412),(2338,4257884089370046509)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30941,get4 s30941 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30941 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4858a2e2e7839e32d87ca1bc8d0e3e68ace7d08d1e3498d5257a970a1459fc9143c50e4cf875a574875257a8b9e0e78cb61f090ae5b0962a284a0c9143c39e1f0850e2e08b8e2e2942658280be07c9fbe8c7450f3d495d2339819a2e7839e32d87ca1f086f242b96c258a8a123448f9a39e859e1438d0663ba3155b0ca3a06188d25b081f93d4c39e32d8b9e1d295ea35e8d0a694a4052e7c50664b9425154c7521d6852d0e7c7c256c8552145995a0e78b5b2d68f522e7439f6568552145963256c87ca1f0860618b856e18a95d2485942687681f2582839e35e8b8a6d2595b1f29959154c7ca154995b80a8d59154d5b21f09712154854a158995715d9bbd637c54a5c4455356c87c2637853f154853e15a9bc1154dbda1549ded637c7c256c98de6cf9712145c51664158df15b8f5279645171f294da637851564bc62a56c58df63795ea1b695b1637ccaa3a6451758c98de14595ea1d295d218195b1145d8de58c95b2181862e18a95d248594261d6a1da4cf960a2898b8a35e8515637d63213487ca1bc8d7a63759070539f5e1d285293e1c1a26734d633bc8ace3e189be35845d73618ce217558ef34c821a8bc4c933249fc9639c65665e4f231448f2280958df7979da21f09ead235cc1e22da23a899425713888d5052ca42095814a09347671d9a07162fc1ba5ba58637bb9c160ff9d1d603c1ba09357bb0f8874e0f9490f2438c315d7c8ce21788012b0ca422b045c727785c651b549b35e975d51bc2d20be806a280545b82a82a108dc96e08d53eb51b93ea51685761509b1551bd46e5269c121559bc1526c54615e9bd151bdad26b6854a6b9545b4fa9b0a1549b3d4fac57e15c854e788506307a8229225c8962ed4f2700a8f260224e5f0368dea3974f6b2c482a1236c30a0a8487f28f99f11adc87e47186b6521825e4bd906265f93ea52e887e47186b65219fd6526825e4bd94be52b94aa24b88b620785ca2ad94b62778a9a7f180ce23688f91add3ea52e9fd6526887e52a86b651b945a19ba20a67c8da228c94b62028f695bbc73a88d546f4fa94ba7f5949a5128db64bd894a4fa94ba21f91c667c8da26c38a3252b94b64af816a3c196411adc87e47193ea52e9fd65268a2a35d9b0e08794ae52d881e2a687fe1a981d21ad53eb21f91c609892f609a9486621942a36d945a418966a1a5944a530946e0f686e65bb487f21f92f641896e121fd7ba52e82665218d8621f48bb33a819a08386da34985124fa487f61898be603887e304942a22e9be2516874e809946d21fc656516888e8098d1e51b9fca086817e21f58bf3f58e5633494b68958a92604894252694ae2f2c0b62918bc9618c73e1d0945a50a981f19588b9603ccd235b8d6a33a8d26516946e195a3dd4afcace3bc8c0e23f823a4af57bb290a0028378ab635d948624a895e52b8c0e52a97ba3ba9fd652657bb3bc8f7633b8695236cef63b988d937bc93637b57935e497ba6ba85466f557bb15c85426c657937059b421539e255d8da322199ec15d7cd8a36197a53cbc9363cb575b22da18d3c9e2d209e4ba32878ba1341d5ea3c995b1175ca1e2e298121758d05052c20207e804e05250b742d80fe56548db1ff88d9270cb0e09f88023b08e4526ec9ba2708875146d4da537851a4be57135c49bd2788855a78057135c49c1214d9e595c4c5321509bf1458c512458570b086a2d55bccaa68c356ef0ef86da1449cdd5b9c6da144828e6f056e3866966923fcef22b388fd5b7ca2e18e8d0d5b0c2163ad42cb011842e0b2435f015835e03056b76e59be60c79b55599c212094484710a884536ac74e1d8866902ac78a02a85f9169ccea16943df2fa83dd05dcdaa05d54d333a8d8e3f054cf1c5a1cd532c78a3608151530c7524e448ff24088fe26fa14d52fc0f68ae51cb1958cf9095c1a20954b5b6c79b2e15d9ad5232cd7a33894ce7f594ca52f91ca23294d225785ca34d94d5232ca262528d7a3388ed22078b5a53188ca06381921bc92ca4be54bf7f594ca35e8a4251c8ab625794d1294cbee0f8498f34c8a51146c51a09891c9146d6b614694c2066966626394be26594c60868d3221b9fc95adc266001566714694c23399666531821a7f288d205794be535898e1818cc65025667599851a19e8785599ca1e84d898e1d694c6530a0263f38f3259a818652f8faa535498f35fa0de536451b06a865636d92fa3e494d683794da35f8a9214694c69018fd63958cfa599451b086874a34c86c61b2851a263566760494c9596ca0a8a55653287a449590ca0e8a8563b2fb83e9542ca2686b484f28a884d51cc93654246a724f86a550ecd86889543333a98dd502ca1288b46b724b86b5501c01e062536f802a02a35552bf35b89be7de52873039625034d416034947922fca1e22f524763b9226181924549ac94e86c524f1ca96c125dc97681350c364583fa62650537ba9d1a0fd9d9d3ebcae22be8cdd3eaccc636c48bf2a488bd3afc2da8da486f3c086c5) (ReplayFast.packedGroup 6 0x45e44df2aa8b9e1c5878a35c9fd61678152179964a239869665d892a13745e745e825652f893e479441f179841e292859e2aa8b9e1c58d72304843d179c41e2aa8b9e0018da20718d72167821e32485e654f958e540816a3868fca7e9964255e45e708785e63388d724bf931a4c1862e3419a5287045e7338821e1678aaa35c8192012884e05794f21799571213cd7208aa2862a28216353a01e5e494f1179ccc618b884d107c1ba7f18aaa2e7841e24a8c1235c859e2af893e36880061c5843e52f958510fcce218ea4624d9441f0338aaa2e78c1235c859e1a483da1798006368875a2af890e7c59d621cb841e10f953e77a9cae2e28b567d445e71678d721c5825654f8d2652f85e656142571c58255502e1ee38351fb25b91f9383c1961448e0d420ccc633986065024f2f1959551385ccea5c2487f3b888e1167dfd6167482f03c87751a6c1a21a6459f20b859e20b908221f995a4c3487f1e2956a35c809520bdfd65569fd655a8aaa35c804a4c38ce2477887e00194be55794ee3858b9e13887165338f2e3f38fd20338f323e09fc659996de20b81ba32d8bf27e58775385dfd64778d7284488f654aa402543448f123848a599487f21f8e153adcaaa35c91e201291f1385d1de2aa8d7255a8e164c3804a5564e1755a908235c8db6530950e54a819626594ed35ccd7a3628d723ad8d76001a00265c8aba277956a411953e349892a2aa94be7da958655e8b9e50c8db65484d734c8957a35d8eb6362800680089ce2a78d7285887da54f86f20838d8a0018d723ad8e4a83791f20648aaa35d9b0e14095863858b9d660d51618791e565cceb635d8abd657d3222e2930d211e08221156ab1d582c55a2d9e666d8306664565b1ce8726531564f09891e9591c74a1f655b7721833671c540771d9a9e1109cb9437d4fe43791cd460c97e25c8a7e8e950df09892fd435c1ea7ef88a5434c26a00150b709891d13c1d40659a4eaf7f2966a1e14d733ad8d7635c8eae4ff866d3a7c07e78546ef1a587fe7ad86ee3a78e263c1807e09d4f071ff812a6924edf8198e5f81e8d5935ccd7a35d8e5e0018ede47c93fe35c4edf3ab8e5e0718675397cd7619591f239795920988edd397c6563979b0e5614e5f47c95023038aba087956a5638e5e55e4edf36d93213abcd763ab8ca63adcd7a36195913abcd8a0014e5f05a876924ece5e24ea061397d56624c955935ccd823639591329c21e01e4a4b0979321261c4420119fee035890337a8e4d0f4c0c611488ee39783d1155c03e00a8b162178eb65d7417b3ab8b9904fc98600c813e329855605e48ff0398021059c6d605945e720785e51dacf065904103365804903fc10259a80fe438a199179cc1e84e40ff179966a03f90d286640ff03f8a4659a81a22a980b6866a3222be90c68e58db607040ff24085e603f892a435a30a5b840ff3638902179966a05f81a27f180ce81c876a8958f3e23f8c1e03f909a7fe95a11dad66a06190de86640ff363a2563cf8ace23d876a42d80fe80990b9240d66a3b78901179cede179966a240d0da86645e759a817e0689fc6033a0721bc8a4a3638a5e179890243180fe567490381c875e56d45e7292918235d893a207966a05781a27f180ce3078d722408d1e3bd9fa6179965935cca4a24e881e0689fc6033a0721bc8d8e2978c1e2408efe3f48d7233a968236d964d460d66a06181a27f180ce81c86f229796b9292c93a59a818605f81a27f180ce81c86f2460a23e8958a4e29290de89880fe3bf95ae3f4a265460e0723cf8ef2207893a2b386f27de50d724c9685297cd7e287893a297a2623bc8efe3cf8fd22ab8a4e7d04a5f2878ce22978a4a3f0503f2e28ba13b7c1a28fe417308488d1040c1720409f82437995905cc10265793fe35d88e60689fc6033a0721bca34240f969e3cb96a9040dfd665781720408fca7e9995a4358ede43441736578a12239892a4ff8d7681c86f283799725a296762e2817256a88f61da96465978612460597365788e624a93fe35d81a27f180ce81c86f265c8fd23bf8f2e3038902207968565ccce21bc8c0e35b595f439995b2398a4278341030408aa6837966a05f80228c490c683490b93b7c2123b7964164bc0a20084f073c18ef23ba58ef3358d327d786c55c2cd8e1c591ad2f8cbe223148d72a5893223556c335d93fd58ac72e1d092d9052c1a205255bf252893658154db69c9f522199f2d4d9cd823388d6d4cadd2a21999d542bc86670a45f31898ce23608cc617c40bf02f9fad040c1a60404fa3331862e17c4f534d387fe4d6470725e85291bfd02201291211bdc6fe1bd93661be93291bdc6f61c1932d3adcece376808539ec1a6016470b26a86b62e497b51bfc6fe1c24b232c88fa1344d5da4cc872256f419f0678eb5341cce24fb4b9f53688cb23294dd167e0de00145871619f727b18c3e7b245877b39ede31a9ee5145c116092450f14386461619cb9143db9a70283f66dc439f58c8d7a338850e)) (q (ReplayFast.packedGroup 6 0x1d695d6589928667c8da26598a0628fa172207960d188c6f27d08fce3f48f323bf8da22ae86c218895c64fe96011b0d5ca4fe9605188ca2e303a142570861e3c39e963299419185c1b618587521d791fe48594be48399f2368921a28f8abe4818d7a482892a3b441b7185875e1b091f63f9875247f86221d681b659a81fa1b9997e482916237d893248346c318887521d78a2236186c2566a0263f595a6395a1f51b0c75e1d4862236186f233a8a8a42880e659a9afe05795e62a48fa257b41b714181b5188cd861d6875e57586161d6875e1d495ba34986f23389f423f38f32039909e1b095964fb9afe5734617068875a1d786f218595d64279fc68fe9ffa38280ce57295c229795d1185c61619781b5185cea6866a19e06d45532908f8e23942ef665831a6d641b706d875e07e8ae241082b21d78752428801e2be85525b9909906dd6e233a858e1d780e60bb82121d481fa2a981b647f9412185966a0f6a0ea0aa959a8e9918205786e657895e684781462a685163ce8b6a188a05a00b46231438816152976657b41b759a8212039a0ea0aa8d26163875e0bb875207e86e606d83da8fe862250391f656b95a656a86162a688b68478516206807e5689fd686395b1206c66e5a246231b685126f09cde0fb8516759459f2a980f2844a26e7da85021678a7e27789fe51b8ae62dd83e6131459f03ca11214084e712e8fa613242370e9a1d60ee41fb08d800607e8db659a9886139862216789fa06881b60248aee2bd87f64248c2a41a88d1167ccea35c9fc68fe80ce206859e07189b637b90865b8459f0248d72234859e37b9581188c092547906e5b8a14a8fe88d1139c6f259696ea41b81b508dc2361bc87021c581fa65894c508dc1fa18882361398b9e349859e2a5894e358826a4744d635348a1e28891f12e7c26a47548d307e88d22069505234cd261678a96234975a47948d32538d2635c8a22234a1de5458f3e1bbcc0e358459f35c94f24788a8a54444e707e88f606e9fc68fe80ce1bb859e139423707e878a0689fc681ca3fa03380f21dd858e2e78236338952e54c970a5314b9f55e859e561462307e8092424953a53f86225b891ed188c6d235c8a8a188951e23d8b9e41fa0a23864e0f1c98a8b33a940a8094a4b1ce91ad26dd08a5b891e5234cd728098fd63958fce3a8872633a8a2238394f690f94f1206c1fa024953a41e952e54c96e2475881a1bc9962596481b33a8d7246b881a531484f1fd8021206d88643446ef09a91e1167cd7224c859e3bc8efe3cf8fd287789b646b8d6634994c5167c8b624c8a9635ca15a23e8c1e26c89be39f94c508dcd723499f423f58e562878236544908606e8db67f1a3fa00180ce55b8a5e09a955a7fe91e108dcd7287789322518236545908a5578db67fe8006139c26a4794237039a3fa06e81ae41b802107ec0e60848aa634ca3127f2a112008897e0538e01024c1fa08d809233a859e52f8aaa2068da200186ee1c384e51bbcd7218499be3e68ace1bb94ce2e746ef84499621bc86ed206c59e52f93fe8008abe2778a06213881a23280f27f1484f84884e5206c92a0958006411881a2e28d723ec99821878ed2478481b35c95325bb952d1bbca2635c99be2e28f9a37c8ef22b38d261379531139cd72561a23655e441f2e28df1024c23607e841e00195221678d7252f951613991d218e893e2e28a2630380921e8843d139d5221678d722909472544441f07e8da2837952233894e2548821e54691d235c816a18ba212544423707e8aaa35c82364c09522012951108dc59e35c841e08d84e647ca0de29080062ad957a1c6895e88d9585139c59e2128aaa09780063689b0e0878abe561880a563948e24a957a2078bb665da0761bb42371678aaa35c8152368a0de6c3821e2af892a3398a262e284e647991ea08d91e1139cb8a0668d72139956e55c881e47e44e735c8049107c59e35c932233984e60018da2837821e1079179139d322339859e35c861266f8f9a21384e645e441f1079319139c19635c8ce618499be3e68ace3bc8a261c3843e13794ce8c68c024c592fa20684e5213cace3bc93221678a422ad84de2579315107cd364c441fb07e841d137c81e24f8c0e8519df507ec1fa1378eb6137825e00185023689e1d137c8f61378a324c69322167884a65792fe338859e35ca1be4c444df23d932233881fa45e859e2a78d7267c8ab6001863a66f8f9a2b3a0d24c18d320868762460a17507ecd72837800623d859e07e92fe4c886263388a2666f8f9a2b3a0d24c1821a7f288d2057931a42f931107ee0de59284de07e45e70c29d75137ca4283780061c681aa13787ea07d44df167884a65d88e62ed892a06a8a422a78d720578186054880a563957a1ff86e26509efe20685c228041fb167884a65d81aa2908d723e481fa080815e01d8152563a29255e441f1078aaa2e784de7f591f2837964a2398c12001850a2ed997625784e230c9dd1137c4de001a0de36d8eb6) (ReplayFast.packedGroup 6 0x86801e0068bf618798fe1f18ec67f298ee0f14d0b2bd8aee3094a8b0308a8a4074cef09a8ff1333c74e6f84b7b65aa311235c26a3f7487f0d2833e663469b2e49fd90afc0c2446887e0af88d645c869a40e82663a99131269c26644c42bf0af9172235c0c22a291190afc2b6030911a21f90b245488d640e82660af48d784d91321a48e1643f487f030911a2a2917240180c2446826208890390afc58a44c40c32be8ae20308af62bb89a677f91720af887e40e8d260ad8db662190fe42c91521c988d5269c0c20af887e2069039266cc0e7b948d33388a1e3498d7e902487f16282bd030c2be16280c1205dd0a73184066df40c30af8816030881b36899f22af89de21f40c30af881686e8da22ae89a65238da22ae90262e2a0de3f7801a40280c201f8d7a69b48170ad881640d8d922878d263039df63f58e5690f9029205c81a0af8db6205866e40482bd205c2be3c188165bc87ee3968d4619e801e2b8801a14190128b681420ae81fa1b6850d205c2be19e88d2205807a404481714189de2bd96ea1d783ea0078afa36d852e2b896f2879901226681fa0508bfe0ae88163ef854a14348d336d866e404481b3a982bf0af8b7a234881a0ad9f3633341e385981e1333cd9645389368348c0e3f48f8233b9f36424481b33388d20af8d9a2de82b6054862635989422878d9a8778d69189ca1e36687ee87c80b6206a3222e08d621898dee3d18f323428d163318ce643d4def877a2564524d6303f9015333c8d20af8d9a2de82b609a826625d8fde23d8d261c08fe62358ff925dca463019049234c2be33382b62de88d225d4ccf7cd8b79234c8d27cd917130be00234f96f12dec2be30b8cce3589172234c8d22de4d6333387ee87c82be30b89a637b9cb23584def0ad90aa2878d6690f8d6b09a8ff9359d01a3cf4ccf30b82be3338d9630b9b6a25982b62bd8aee3098da63039f45358cafa2b88af62bb9dfe0ad8c263698c0e7d44ccf0ad897745c8d9e250916e8958f3e2b3897530bc2be3338c2e0ad4ccf0ad809213b8d968348c0e3f48f82333913624da391333c93e3c24c2f4508d8a25d8fd23bfa1424544c17401825e40e4b7b09a90051a3dd1e76883f67bb45a303ca195059c6fa05942bf44c8d7a0ad9132168912e3828ce23498a9e0af868e41281a2290911e4488b7a207892e22d88f685b8c1e429468f0ad9132168912e0af90562bd8aee2b8801a3fd9f362ea8c262e38c0e44780c201f9a69168d1320ada3062508d621688a9644845a344c8ce2349a3062878fc21c9872e43b88f642942bf0ad82be3fd868e1688af644c8d7a44b8a1e02c87ee2bb8c2635a8c0e26994da447468f36985a344c8a9e290964a4ff8d7605490220688b790afd132382913237b90ee1878196339867a3598a2e07182b62bd8d6a269911e20782be0fa80f230b85a2790866a63c45a32bd8afa2bb8ae21a342bf0ad913228b8d6637b90ee1878d6a447881e26981962bd8afa2bb8ae230590a603c84fe30b84ba0af85a21a3cd764579dfd168c61e0658ce628b9e4216898a21a3993d30bc6f23498d7a37c4c1744c90ee33982b62bd8aee00684160bf8c2e30589a64479d4e7299952207893e1108f1e3334def359913219e82b62bd8aee37b884a2698e0a23d90a60fa8c2e3059d4e0ef8005382d02235e815137dc20e4324def44c8a2e4478d6b0ad9f3644b894244c8d7a3498c0e77d8fd6395a1de4484d6744c82b61fb87f22e08b8a4479f3602e912e35e88a62508a3644aa1564314d63054902134dca0a7ea4b9f36d8e0e43e482f5ba882e7f14b6b5c48b22655853d2c8d712158853d25dc70215448731ff8a161da8eea0748871154cd263038d690adcb222da8f9a25d85523ff82b644987ee459863a3388a2e3438cb68ce915634190d92dac2b64498ace2da902e088910e8349165088cd320884b6b1548ffe0ad825e4494b231548ffe0ad912609a915925dc2b63629125154c2b6449855240b897645693fe35d809645949b70868779154c9764568a422a781a28e589b643c98be7f185c215449b725d915a29081a22a7858e2de49770ad912626d916633889761fba1f245582b6449a0725bc86f234790da359862646e49b7099902d25dc2b63679125088caa608889750adc2b634c96f226d4a8b2a7a31121fc11a7f142b7436910e0ad915621f8a8a43c487f459887e35d8d7e08791590adc01e2be852a44391662b889823318fae2a290f21818512780807a41682b66f4828e4224a8b36d89b7162902d234c7ee87c487f1fb87262a2a1f23ff481b24aa30a44e46e715a8b21188dfae291a0c5185c8b63ca887d06dc1b61d78622185a2e11b0dafe01e46171888d762ae821e52f86161d6875e67c8a0635e95d6583961a589962e0658cea207a14225b9af1188c61606d87521d6875e18895ba57a8cea67c95ee28f8a3257795e634d95e1188c61606d875a1d786f218895d22a295b1188d4be34986161d6875e30c86221d78c32))) (q (q (ReplayFast.packedGroup 6 0x2ad403700d80d236942370c39459075c866270403700d8cb629e8d4d034c03632d8122034988229e87ce353403762d80362ce897a25c8cdd00dcbc262d8122034988235c98ba1f398ae2c6897a25c8cde2cb8b4602498a6075989600d98a604880d26208d7262e87ce00189e227386967d683960d98e3a5fe88a66198dd62198042559826a02341d7034988229f83020d0867641897f9048d87604898a60cd988a101897203498821a5807a1ec8005048d88a1018d7262e80d2620897204898660c1869601e809236941236228406034988229f8a7a0dd86960cc97fa5ff85ba16b98921b2987e150867e53940d307598660c2988a03498761e984060cb824e0488e3638b8e9239a84f6105825a606843662480061a5843e5fe81de08d425b2dc988a61d87a6129a07e163837a19081de5fe412303498760cb988a101830a0a5829a0488b1a62b424f0349876629824e31b98ad093c0d261d832e0c2988a10198a62c4829a38b8e6a1e981d661984f631584161aa98b1048c97200da2ee62540d30348a762789fcd034c0d262c825a30c40d307598660348b5662981223149899034c36a0ba824e300825a62281d66198a76278981a249839e6298b720b197fa0ce80d10e7c9e229d8c02249981a0da82ea093825a622833e034c7aa034436b0c281d661983020da836e5fe98a60098f6a38e8c52375989a048981a00fa2a90bac2ea093825a0c281d66198a7e29e87ca62486ca08e981a2d598a60cf850608b962a50342eb0938c0209681d661985f629d89e227a89ce62e8d5e624839e0ba836e2d5843e60689265fe82020ce81de46842eb0ba98b9093cc0229d89e211e824e3048c0e096988a1ea95f50e7c25a62281d661987ae0e7847e2dc836e0b197fa0ce9416307947911fd8a63408f3657f439f30081d66198a7627889262d582eb31398a5093c24e624825a30489ce1f2a00262e8d860e7424f300825a29f8a7a27a86f21b2824e0ba872e4ce8a76278847b249812224542eb304932d096c1d66198a7e29e8a7627889ea120847e11e8926606989209686ca0ba823a2e093850bac1d6619847a11f9892606823a075986625e8a7e29e847a1b2897e622989219f987e14b82ea1e384fa27a847e09689e229d84822498b824ba93160cf8b7a03298a52e0c1d6619848230398b11e3d88a075986611e98921e38a7e27a847e096981a2788a76120892662c823a303939d1bac9ea273812608042375fe802661d832e0c285f60a283ba2e098ae1ba840a38e8236375803a0204b8307598662dc80260c289728bb8b2a6258b260a88e3a375a1c600042370cb85f60a2829638d8e2e3a48e6a19084f6163841608d48db00f8089075c1d60c2c55a62241d7075859261f897a1638b81075d88a2368e363a4830a25c897e1ea81d619098220718189075c7aa07548db0c2897223689722c98b1a625a2ee62b48db236829a00d98968bb8bc32de98892e0c97e1494b7b10483fa62b4b6b273a4592d6c45a0204b1f23ba2b23938dea0364acb2b58ada30a46b325c8a8d15bcb5a1ac856e6b6856a6cf453f2b2853e5c44acb6378b691accb5a15b855a1589ae51abc6b21ab49ff2199a55171c9fe1714a8b1bd8d11270c02a27048bb1c888b929acd9229a470f35e870d1a9c81e1a941ff00d81fd243c4b6243413f2c7813d029c0a63af4a5f2c5975d284ca9634d434b0fd83491b9c33a1b940af06f80ad091c246030475389780c1125c49681f8ae68a6470f24d8ed11a9ca0e1a946a32898e41189cd921a845e72a6a1d1173ca123ea40af02b943d170c71a173443f2dc837a5aa97fd09ec6561f441ff2c981fe09e43c78bb9ade549434b10880c62f043170c5834a6e9831e70d434b0c4830676f43177289c7a0cd9b5d0afc34a0af96b60c583266ea434b0d295b60cb833e71f434b6d59b520d29b610afc3060c485e50adcb1a8a241d70758641088c75203d9241078d6c2054411f012914d030c0c20af8d7a1628151030c2be04780c20888ff2170910218e83c65bc8d1e28b82b61fb87f23608626277818e06e90ea879870e2b2815e3038df23f3843e2e08e060789105189c3c6030862608891160af811e3fc85c2440863a36096f234796ea1bc9f423f38f321fb8a2e3388d0e32da33a4448d0642e45c30f180c218982222069115088c2220f1411f0f182220f1862603091162bb81a22a98a428e58afa33d8ab608481a22a98a428e5824e09285c2047a18925dcefa3f384dd189c3c618982220308a8a0af82b63388db662190ea4288a4a44246270f180c2088910233b80c20f1822244082be0ad81a281c9fc61bc80ce1898a5e44146270af89761894a8b35f82bd235c8d6408461f09a90210f1c3c60ad8af60af8d7a030901e2bb8c263038b790f1ca8a0f18ea636943c7030901e08682b62a2903625082be35e8aee2b88fde3428da63038d328c4861e1d290161b1862e85598fe40c87ce16b86520f18baa402a07a609461f8c48fde) (ReplayFast.packedGroup 6 0x5884ea70ee91aa1434e8f13a9ba9396dc0a14d9e19390cede9034e3734fa3391cec72e1ce96d1095cce23038e36207825538dcce22e289762079509385c7c61f29d71382c0c203d8245381ccfe76448832208ba5137c93e2e284dd326ccb690844df3038c9a3dd8ef22b384dd23dcd2623d4dff1919e3d167c75e1674b2317d8b21171c9ea1714def86e948d297c02a297498f086898d36cc1ee43548f71c98f21004c1c6004459f23d859d261c0c6261416b05a8fa1025c78a02548ab24488a9367c2d613f83ad052c7f21fd8149183c3be564460b1838609366c3ea11f4d6b250969918cc91a030460f18386325154d670309a61358c7fe7b04d5f1c5870257a4d3703d8f85345c4920e941a7069809a0804d134df87fe4e04d0f3d493511dbc76e6034d0b1ff93bd1b8c81e24b86e1296cb3e2284a576a78e8e72e460b495860a4704a4b0ce9b991a6c93e1a649bb81a827d268c30670046d33038c1258741cf26e81ce66f46c733a8a49184ca822a186c515eca8235344e3794840a6f6429b563951a18194f9072c3b224541ab157857a550414b24980c102fc14a06a93c602f92aa45296e102fc1aa4f18db65bf969e0a6974e02f97de3618e0d06ac1aa13896fe0a6974e02f97de0dc969e5eb8d8628681ca5f844e3066829a5d380be5f7969e36189965f8429b052914a0a694c24f1429b06a97e25a7829a1d2a3d619583725288cce2ed862a584874226a9e610a6c21a34c9fca5a78f024dba0b61b1988e14f925a5ee41ab02f81aa5f7414b5e180be5f7814a4f1914a5b8826a4aa41ab09892a902fc1aa4f1814a5e18da202f92aa0649b0e2ae97d280097e25eb8c0e24f881e2818ce235e89763c782572968a5506ad7e206a80be4aa862e5a741ab35e8ce206a40bf837978602f96fe05293c626897e21848d7633a81ab52f9fd65f497ae84f8975052d4ca5f840bf02f92aa5f88d8228b863a09793c623d9fd61a496125eb974e2e28fb102fc78a02f93c6290a00235d8d0902fd14a1a48d0e5d397861b480be17d865a5f894a22688d7682e40bf4528d0e5e18a4206a814a0a686f25848ab65f8892a09584e23d797ae2e380be5284d0f2908f563cb46d31b4969d342c1525f8484724f863e49b8699177d8fa1ab45db17685de2114a57295a16d154c732154469b28a807e1a64d0368c9c160d09ee1307d72e35f97312d1cb963398ba12badace15e9bb5205c8162d183fa2ba4b472d19c012fdc65e867480702d8a468498cd22014bc780a8bc38028d592e6c3fa7304b8367a83fa6714b7b6c083ee6bd4b57745843a6a54b4720583f26e94aeb74283ee763491790b89166029da1245dc620fc9bb9191c7f21fd8916030450f14386462ba83f21039b852badbae1009b65191c50e19184128e84a8b37e9caa3544a7f0e287e10f7c3c20f78d5129dca766f69cea0fb9d7129dca7672d84066db4a770fe83f26e54a1734a8cd6353493b24e958255b894655749e76d39b520fc9b59270c9c271a83ee71d49c310183fa71943d32f183d11ebc7ae90d872e4cf497b0129575237c42e71a4857469944609892d11ebe4364e347a725287fe237478f2da99f11a7cd260ef872e1a7a1c11c8dfba1c8472b54d87324c647238028e591c7cbce82947070d19be9179c8b617946f749683e51b3c1420ee46bf35e8f7d1aacaea82c46771afa0ee1b246432878db115ade466fe864215a85667aaa06e6cc46437919bfa14d9e09180d62a4b345ef35e8d8652e45bb293a1f9164d3f2323452f1bd8a8a14b871e1cd937914bd24e4da445b020845a8ad452b14a8d9236795fd14ad5fa365963112ad54e2ad44a737f88562828a164b1447f1438d7111ecfc60e7934110fc56e801853d0e7c7221ca95950cbc32e66e43972e39ee10dcc1aa472432f0cb9c910dac4421149c990cbc3426d6430b25f87050bad16a03042cf02c84fe0ee429b1db8149093c95e0dc41db303957d048c31e048408f16e84aa60540376228a7e29e897a25f824e1b286ce14985aa1d2808e61d803660aa02a62b829a023987662087a625c897e5fe82960629822076855e489429727a89ce080424f25e897e14a824e00d982a27989ea0a585ee0b382c70d8a0310a5c03660aa02a62b808e0a59875093c97a25f852a61f988a00d982a25c824e152a28262d424f25e897e14a987e00d982a80a98ae023987609398820a5c296096c38e80c424f0b197fa00d982a02398760d1824e80c8259093d88a023987600d982a80a98ae10382ce0d89866164824d0b3c08e61d803660aa02a0a598ad0b1c08e61d803660aa02a62b829b60f829731b98a5096d8a601d803660a89e2273a01262588a62199435093c532538408f00d982a802824e00d982a62d825a0c083560df838661998826298b0a33f9fba6298b5e5fe804227889ce62588a600a88662e68f623d9a06a37582ce02386025a5425b00d82aa60a424f00d8a6260a41232d782c9034c432510403700d8122273812e)) (q (ReplayFast.packedGroup 6 0x7269c6a1149a910dac5220da84466ae4523745845e6a544876ff83fe741447f74283fe70043d76d683fe71a41af0f5800e06b847e397847e3548d2a3569d961698c66764447f526847e1218521183c30e67a45971659f8e26b45238c5847e2f98d990f5c1ae00383d63978d5a3548d2a0f585a6148460b0fd9ce9169cb4a2f78b660e383926318c267e387ee25587e252643d70f5a1ca14843d78c5847e3548bde36684a234a8d5a1f783d5154c5520c1831e70145536d68336724454f7849c021539b35148cc763209ed913ce14a7f1441b13c9a961069a9113cc422237448712887dd109c86623643d7337821e526434b2d584261089ab90bbc40a7b642cb0b299960d39c050b2c3360cc9a25094c2ee0cc830666e424b10c8b6107fc84a2178fb67ae41af00381ae7658c4276641af31d8c5e7b940e707a8f95003c0e600381ae04981fd06bc1fe04a9ed676881ae394824906bded606b9da1092cc867b841ff80a81fe68c9c16009824a7b582527b88d0221a8b120459abe00f808a3728ec27df9ec22cf8e823149ef1094c24a7b59a32705802607f993664e8b2a3a0802e8419ef21918bd68169d1e08582266d081d204580226af891e00e88ee11480c689080da2128de23738085092c12e07fe02a0929ee207f9ed63219da1092c1fe7688b2a7b58e8206b41ff68c9da20469abe07f9ee20948b3e3a08249094dc1668c803e76883320099ec25d888da3c98dc6245a06a0488c56727849a7bc41ff7059da22ca88862ff8e827b08bda7bc8b26747891668f9e8106bcc627bc400f00381267bb9da2003812a07f400f003825206b83020aa41af80e9a327bb81ae04b82b722887ee2d38a369109afd06bc12e0459ed66af803e06b425300382521a382a78c58a8906be03606b9ec200aa27a29742537689eee0948c6e7b8425309687e27608005003da320039c1676883327bb840a0ad825238aa02e0a99d1e0d2811a6af42a7768840a0cc82b638b8e6a38e8dd600980e60469abe00f808209a84f631284167ff9ef1094dda27bb81ff31e9ed5003deee705800e0ff9d1e07f84767bc8c467bb400f00381ff04b9ed5003dc1668c800e7b081fe0c08d020c38b328239c9d07fda3200982b638e8dd607f8b3231a9ee107fda32203884a022803e0459abd003dc162c69a32009885e2338a5e07fa0e20c08d020c3833a38e9c9e7978c460a98b727bc848261c85ae0038ec9092cc567bc41af21a885e7b88fb67b040e7039993664ea161068c48646241333038871039c13208480e68008abe277811a09240e704c821215481a203080e606b942e20b41bb89197be25297d506bc76e18341a304c80e68fe80f627e81ae213891a04c80f608482521bc9abe8fe81ba068818e03988ea154822e64c895a18d841614883d61a78a2a182812e76884ee13c951e54e8cea8098fce3a88f1e169882220982ca24080e1182c5f618284fe760469f5bd974238396910f5d0026bf880a0f59ec1148d78a44b977a6bf880a148448f123892518dc7767ab8d5e1ce95f9154d886154860f30c9ef23048eb5154d88603d8246852a3f9121d63e4a843d74ab83d64a743973df86b504cc39604c84861548636097860d18dc1523c1455318da0020878aba1548a062049ec21b487d618e869d1f5d3ce34293d91b4cd124e2469f1c0a0d23498df23f38b8a3cc93b6341934d18dc21e346460f0548f09154c21e2ae88123cb4523358979d121c48646593a64e393de1c0a0d218e8fda3aea34a4c7448705493a904cc4860e581321548aba8008a322029ec26c38dee30c8bb67bc9ee21b4870a01287fe304960d04ccaba8008a322029ec25b385227978e4a3c881de04c9a31154c5023928eea76845238008aba32988963bf44870e5848614885021f787e21d585524b1976a5c68e0e5af455301297524ab9702383987a0508b8e5294523465938e14893721f592f24d78e424c74523383935d121c486148804a5d49616338820e1a79575121d38e4cf83de905931d0e5d3fe0e541570558a8d0e5c3963b7860e51a81527ab97a65f9976a45c820e564a2322fe84ee5fc9eee768855213f848a12197ee52ea38a60e9ee22e497cd183cede4e9938e4f787028348fda3ae931e13ba34a768863613f92f10e5c396837860e012975255d96a2338820e34987324f8869e7ab97021d59615183d76a14896be083873223d9eae1d59719148c3de1839d1d0e5e0de4f2931e2fe9eee3cd9a027e283961f886564d7938e4dc852238c43974f784fa03283964bc460f5da860e58c4f374cf938e4c783c29054f2f7b08f2346391921ff9189346caba2028d193c2caba087880a7b092a24ac87fe4b04f072ae821e2029ec25df978e1ff97a1346cd1a7b04eff2ee9ee13bae1ba01e8aba8008abe2259ee22ee870a01286b60d383360c79a32705835e7274dc358e8dc13b7c77e1eb9ead346d3a24e645533498d1a3f285513b4e026548a4064c04ebf7e58d5672a850d3adcc0e) (ReplayFast.packedGroup 6 0x316893a076429b19582991a8c6a24c68c5a02f82621cf8cea47a86c655f89320768a1e56341db35c81da2df46c731680be35c829a2f285f6197956256386962518b451a8c0be4238d726218db613c94d654680f61b1957d0a6d58e423a3ea02f956235c86a21a5829a2fd46a322b908e8fa95622e58a2602f8d7207c80761fa958a251a1de3d18f32822887626f86a253e48af423a3ea55880be35c829b866931a012894653e8a1a4238d7230d86962fd817e3168aae3d18f323ac951a0a68ce622b4c3735c862a2e58c5a30d4d071348d0634248cb06d851b2328519356c40e0fd9d0e7468cfe73a4d1b1a383f21039d5d344d8623449c5e1009b8d344c3fa1049d5d314d66e59d82565a049a32689dbe7738c4677449a32688c6a3149ddd268c9a27704d0b4258c6231e9f49341cc563219f3d340c40269d472f1368c120ef8e1a1cb919d329c5d64774c8b0f6850d138c4e275c4b372cd9fe931dc3724cd4b775af96ca4d746332548b75157c93618c8c0e3dd8c8d14dc0fa3594533058853615785326b44a573618a552e8ca9205a4b773388a1e2e88a4e37c461b08686c917fc61a18a85fe4dd461b4d0861a4d843eb37083e92cccc6a76449fb7149e860ce9a6d080c9d627e820129fcb322dd8a7d31ce21e3f74c5b2a58a9202f4b773838b75310ca9630dcce22e84bdf4d796be2d596a12ddd3725c697022d5cd7a0124b332c58b1b5da96c64e34b1735e9769065d7065ed97da0658cea2e48e9d2c4c8b28d349e70c089e520ec5d64b843cf246891e20e83cd0dacd860da4a7f4b1954a46543970e592f1295cd7a4f74a17661944a2e49695279cb9630d49c34d18e1a4c949b72918bb526bd8122548b925a349a330f9dc5255ca8a245479f25389424a946ef254903d18cc9361bb424735e824517eca0e1e745e336485e10a0c6320a040ab02a85f9094c97e0944537156853506fc1be41944df35e84dd171c9f2171480704a811218c84f11bee30a201446727089e5023c08e768420b35d808d059c3be34986fa1358c123868fca3f48e963988166119820a53a48df09793c9236d07641c8f59213c26621345d31c085d121cd18e099927d213c26a461482313684ea505473b282a2c11c7cd8a4a3470f17684c11b4cd7a5df434b8af83491a6e08a1a645bb18b8c0e35e85b9191e2ca13145bb28b8ce205a8cc616e46374a3927e49e92821c3925d17ed24617e460f52181524b745d31cc872e4cc45c32b69909154d2de1cc945d14ad78e05493990d2c5c20d2432b0ca91990e8cdba66f434b8a393690cac73249d42471c085d1056c15a2ad414b7c89c2e0ff9d2d027c03e0f4400f003808f05281160278246052949a1f8808e1f74247526814a046809e1f8837621341af1ce8871052c1ae027814a091834a14a812e049a10a0eca0660e886360ca43a318386d10d2c2461409499091c1ae0e883b2027824615483490e8c14a02788220e8864514acb762f3848230a44fb2dd84ae30a414b02781ae052836e14184fe04b83b213e852a18dc6361838c4e7b344fb13e81491b0d9ca0fb99951aacd7e5df414b06b809e052824615483b20d2c34a8b945532f38b762b286aa2bf414b526809e0e8814a0b686c21f843a302784ae1f79499094c2162a3409f236949a154871e29f949a15488da0e883aa1c7825206b807a3a08ae20279afd0e8c71e236949a0e885511c7c8da154825206b871e80a83ad1c7cbce1c78b6630985be46a48db094855213ed49a13e8b8606b489735e8d865af48737b19a222199eb1213c84e3228c7e764484f7638c827b141bb89081b9154c1ae094a0fe17b884e8198551213d49a2f385027e28c2920bc21226d46331fc87f618c48272f68825094c1ae0948bda37e88272ff8b3a3a6468b3619445191c6467668c4e76446473178c827b7436b35e92c5094c1ae80a8252526836a20987e219481120eb807a28581c206b811a1918d727e29afe60b91aa0178689209c41a130a2e50dac25214184fe0da8529183cc7e3169edd0dac1160da432b5098d9250a425317b832a094812a1838c5a3229d990cac1ae8e281260ca460f76389a272345531549c7675b9d91094c60e0949c75208cb72638434b0d28a550b2c2ca6e699ea0d09d91200c02a2c5842e2368dca3758ec239c88022fe84f50e8c3a21f8405b3778dc5014c052016441b1069405183c2521839b99204ccaa67882291f5dcea79483fe6f641af204800e06b8d5234b812e20887d62d998e213e8c291f5c7d631c8c7e7b648232089ece3109ec9208cc5a31c9ee5204d49a00347d77b28c667b1477770383fe745473b1ce9eb621a9a1d1cec85a2179a25111c4467b646d37b19c020d09a211a7d99668a83fe672453b14d9bc214e9ad914dc5361599b0911fc47e7b246377b79d0e1149ab10cbdd026fe83fe7a8432b0ca832d169e0460bc43d70f59c95111dc060ff9d0d0cac4460c4832a66545236a083fe6a544477019a260c39c910dac36a)))) (q (q (q (ReplayFast.packedGroup 6 0x80a9f8a0678cfa46aa11a28580b23a941e30788cce1408cd200182560aa850e1bd8ebd095c01a1408bf602c87920b680c1078c01a0019be2140a02a6369f8a0678cfa46aa11a0b38a15047c11e03f8bdd047d3fe35d8a428378ab62579fd624a8c5203f9f82047815e078818e30382565a9876a5ae41e37f5934e0789695063d69a5ac81024d5411f0068a422ad812a88a40c30eda0ae0e9401f1b688f5006cae203082ba006801e0baa2da00186422bd90122ff810b14387ce34440c3042818e030811e1fba1f28ab418f030811e1fba1f20ba8642063872a40091164388b9e44b418f030818e40d858a44b418f03086c6190861e1bf40c30ba86c606380c2445872a442810240740c31b1868e18e8a2e063864203087f609786965bc8d1e1ca8e8a1c0841e44f472b04787ee28c8c2e8ce469704780c261190351a3c18e1e2811e1fba1f24008a328ce8c2e1a3418f1e2811e1fba1f21b18642030872a1a5826a0848e0a8fe876e3fa818e2658fed1cac11e1fba1f20ba8ced1b1c11e1fb86c645c8a328ce861e44ca1f230b8c151b1c11e1fba1f240186c609a91311b1c2ea446872a43f8db61b1472b04787ee87c90061908e0e43946c71629039187e1ba047448f33f9de1047c2ea03087f62bd801e1fc8ae2006811e00190128b68bfe01e82b27f3850d047c2ea0428642030848e2f2861e4ff811e1b18c5a042864240e9022407902a409965234987028fc461f1d48da5123c2ea04286421d48c7204786c6187410b19080c21fd801e1fc8ae200682ea52f80f63828926621810a001a2da3a08da608f410b03087f61fc810a12347171c59f411c9e28634446c705489a51a5c69605488d51a5e2fe40e411f45c811e40d468f3fd8ffa40181023f7464335d80c22bd8afa2bb8ae26c39dfd18bc62e1ec87ba794462f76587aa75e462b1049bb9178de466f783fa73b423f346868e736840277941fb1ed8209076d72a5c787fe5c841ab06a932e1c695d906ac7421c59379024e00a8fd400707e809206a826228880060768d724c88ce208f92fe4c4862e2a5a1f625386ee4f58f424c38cb63b9a46e7e587fa63a423f02481aa09893064c88ce240380060768d724bf9afe18b8e0e4c093122a5894e1bb88d24c392b64be41ab08f91e208f809206a822e3f8800607689722aa8d722a590de6bf801625385e2475821a7f291f2287a1de3cf8f423d192be3b98f324798aa2860883e45188c222c88e22fc9f9632d8cd633686423298afe4748cf222245e3024823e06a894e2a58d721cc91f209eca1e8d1423f0018cd207641ab00181da3348279001c5e208f81aa00180922a481fa7f2815e4bf85f24c845e307e81aa00185e208f80922828d724c8a0d23f38f3208892fd178c23e07e930509ec1fa45e423f06a80060998091088cce27e441ab09e85e253b85e209e81aa1b191dd06ac27a17880922a48d7206a815e2fd869655a862a3388cc61ef894e55641ab178827a55a85e208f822209e809235c8a6a06a86968f59529178c5e20dc8221178c23e0248262178823e08880922608d7247381aa32491d506acce22828d2608387329018fca3f38e967e98f3222f93ee06a95551b1c6c608f45e31fa823f0888db609e930e0dc917a35c93224c48ce290992fd088c5e21ca82223d09fa63b98f3e2b3872633a80922828a9235c81fa7f2815e2648cb67e58bf208f93122538f7249a8eee23892fa2c4931508fcace3848cea0248a0a25b8d72066873e2238f1a35b8a66300823e03388f260e926a55b472b0888f463cc872609e8d7255a85ce53b422335c80921ca826289585e2282a1f62509312088956d1cac27a1ca8d72024a256282a1f6250955a2608bca55b472b35c8092895894e478472717895120248a0a35ca1f62538f3e2b39fca1d3815e4fd94e1178c5e209e950e1c981fa4c047275418d260248a0a2a4896e35c872a60d820e1c98aae8f68f3e2718e123ca92be08f88b247695151c9c92a1be45e3178827a54a907a0248d7207e930609891d68fb94e6057908254f45e333a827a0248a0a2a48d721c98e7e253894207e956e024898255693120988bca478451b03d828109ec51a0248a9235c98123cf8ace26081fa17893221d3886e54f8e1a09894de47c875609e486f6398c911d3c1fa4c88d725488ed23dc888e54f94de347821a7f2874e21b45e30248a9235c84d214185021a589ae30494dd146c0922a48d726048f4a3e08ce21bb85f607e88766f887d213485e2304851921dc0922a48d726048f463cc8ce21bb85f61758cba3308cb63cf8ace254878a28286f250ea1ce39f8b7e3478d222328c0a355875633388da2fc950639b86263c384f51fae26a024472b42d80911b1c262024c09256481fa4c78d7225e46a334c8f010a6dbde15d9e6d076c1da0249589076c1da07e9319076d58e08b829a076873e1ca874254694d614098e6593429b35c8151076cd7205481da1a89519076c26247a8ce22878aaa0dc829a) (ReplayFast.packedGroup 6 0x2c8ce235e804a46496ce37b895e4bb88464f4416f2069fd686e8aaa05b97ca02f8b564ed416f2069fd62a7800667c96ce36889ce24a895e858816e5f097b65d193be2fe8d26083829105bca9e36899f2273a1622818dee2069fd602c816e4a4948a5cd93ae26a829735e863e417416f5b3895e2069fd62aa816e2d593b105bc0062fe8a9e36899f2273a1627f58dee2068aaa05b42932a6896e185416f35e804a4df8bba349855d030e29e4a88b9247140b300c865e02c85062fd80c205b82920b681090a4c01a00c865e14187d202c82962fda19a1e1a3ca34c821a274822f3c08e0105bc032197850602c8bf603082de042c01a1e4403304280321ad410b042801a05b8cd200ca0de08b83728fb82ea514945605785f63318e8508bc16e33480320a4981e514822e51342938378292334803200182fa52c949220a942225497250bee0de00c85ee33496520a4822e525941a2a48c121d08ce22df894e522422f837803217b829208b83963318a92175429305b8cd200ca0de06792ee4bc92d62a48cc60dc883905be0de006829200c816e5b892f10a4c03205ba0de1af419f00696e105bca1e1818ce607180061e28d920be8a92173908233186ee3e7816e4f58e767e9898a06786da144896a160826e0a48e3e387419f36482fa420815e33986062a486ee00c9fca06794610bec01a00c80063348d9218196e24bb82fa22e819d0becd924bb949220a873e18c419f0068cd216380328fb82ea057819e42094650bbc3f28e640e7773848e75e403304282ee0398d7600c8006837800e1b682fa19596460bc42fb0018d7600386da14083b20bc821a7f286a282d42ef0398d7600182ee003810a1b68d768c582f33618b150bbd6c203942bf0fe830905dde4e05d9c050a2c28a71283fa752428b10484026e041770ce9a25039c01a0a2817600c85020c0811604b82aa0af87ce1f28fba07c86fa05fa1861e4a3ca2ed89d603980720bb8ade17a42ef0bc98567e285850afcac2003428b0c082aa00c812e1be801a00c81160af828a05d83020018a160a386da13c82ee2ee80e61f087ce690823a6a340e700c817614080e61ba97f61f2898d0bbc9e62e497450afc3022ed803204b86f90a2c032140830200182be0a282aa714428b0a284127e883b27d342bf05d8032140830200187ce0aa82be0fe84120bb833a68483b273c42ef69983b267642bf00680321f281761f393920c082aa5fd812e18886ea04585026699be67069a8670d823a17f955228e880a0819c2e6e0885e1128c7505dc12600c413b2e48b8e5f340e727e80e60cf834268540e766b9bf500cc3020af80e63288032195819e0f940e70c082aa00682be04e809a039414b05d9c060bb9d9104ec13a00182ca052817705d84061049dcd05ddc4a1039ba9052c00604e80323ce82be195830216984926e2859e125814a2858bba0a3823a69e834e65b414b00682be3ce86560c082d2001813a8fb8db23af413b00c82be195819e37e40330af86560c080060aa982e0b3a38a00c82d205282ca04e9a027e2810a17182fa0a3801660c8cf61498a026e481ee1519acd052c6560c09f8a61a413b846834e0cd82ca02dc3f2662403300183020aa82ce8e2a11a119831e0c082be0aa80061199fc20b38656071a11a3ce831275b80b607a814a0449b665499ace14c9a7a6e8854600c8b3a01180c61f99b9283e8caa04e8cde26081750afc3020aa82bd0c9dd7a0c99dcd14ec40273043270c99c810afc7d20c0853a0b397ba2b68ae62ea82be12482f21d2846114ec10a1f88d4a1f4853e15b9a0264145332ba9b99118cc8a001429b15a829a158855a708430b0ce99d9055c30a05544571129b6e11584626d5849a6fb450f4d4826248b441f612984e2a343df0efa2e50edc11604b81590e7cb6a2ad42e314c85390b3c50e001428770e9c423529c45018c01a0bf806213c41e30069391008c01a008414b02d80b20aa8a162eda119042c006047814a19786560aa819e042850236189560788dfa0f98cd24968ebd042c0fe052865619782aa067811e0f6810a07882862aa812e1be82cd0a1c7861f741e3006811e052800619782aa04287ce35282868bba38a8468a1629180b649488a5042c0063618109067dfca0868d323c0988d052c01a00180fe0478cd207882ea0ed819e05285062fd80b21f487928f280c20a589d20b782e208187863a9829f8029f95052c11e33481e20ba83b6067814a0f683e24969f95052c01a00182aa0478cd207882ea0ed819e2ed8a162028d7603f850e05284d21f286ea049812e0458d0e07c8fba861a3ca05f879227489d6263a36a0f785ea6158dfe890829e0e79f010f7e06e814a0050edc0062aa87e214183b68c583de36187250edc3b20b342eb006a3e90b3e02a0018bb62858896095dfa27b8419f06781e235082550a7d6564d1959a0a7965d095c01a1ba812604b81167e281f28f2822627489d62daa05a2318c2a248419f006800607883b2)) (q (ReplayFast.packedGroup 6 0x7e29fca08a8b76064850e205811a00c861e03280ae3ab8e521e6403300e80060a6856e02c80be35d8b76143881604a8a7684686ce171803218f85a50a6c176129822905dc2ce00ec0be14180b21fb85021f287ce049812e045803a2949fb611d83da0f883b20f38ca27e585ea7f282263249fbe2da86b22db97f606e941e652403b1f2a1021f387ca14087ee14180be049812e04582f6113832e02c800600e85e20a6a38a666885500ec7ce1f285021fb850602f812604b81160bd844e0cb86020019f8a6808b868e2843e05d803a1ee417705d81b50cbc0b200186fe0cb847e148823a7e583d1113c2f6045812e1f387ca02f850602c87ee14080063528d3e1bf832e11f852208e861a0f4c7f625387ad0bdc1161ef42bf0308bb905dc44e0d083526f7845669f40c30308262888813a52e403b666817668382be0bd9b827139c366a1803a1a083d11fdd2e6463863e4f347f36999a2610099d91fbc5060aa47eb11292c91f5dc361049f311cac9ea278897e1ca447b27589de01c432f11e832d148e39e14884121f5447f11f87ea10084126df47eb74e83fa70e47e7662840266a47d7340a39d1efc7ca59947bb73c9e4e0fea0666f947b37559ee60fe9c5515ecbd66918579111ca521ab83d90a2c28a111473717e84066dd447b11e84020fe9c1d11edb761049d21118c1b611e93461cd96350f0c3c211847a74b482624694793012968117bd8fa6bb82cd135c4d61b583be17b478748e825e4d741b706d91f602c959e03f93261e1826656c478706d91f62aa811d06dc1b656c878602f959d1e1c1b656c9fd656895a61e184f20ed94be0a495ae20295aa1ff954624b87b276d478709793251dbc5d680a873106dc1b609a959d06dc76e4c981b6078476f09880b247d45fb0fc85f909ecd7e09e42233608221024c09200145e724b85e51c5cd821c545b716d8cad026c09a064810a08a47530648a8d059cd8a059474f0c688011d0c78232c473f2e0998d1ccc0361cc83f210098d51ccd8c20fd99251cac07200847270d285691c8c85a21a99d20fe999d1bfc7d61bf9b6e1049cf51bfc3fa1009be91bdc6f660c985a10398411bdc6f6101841263546f7649840a63046ef1bb9dc11bac6f61bf86ea66346ff102840e66546f767e99aa1019a291bbc4126e946eb10499e9034c04211c80d1155d8ce6348a8d144cb66144442b2428be107bc1de15541e707981ee10a46cb17481a91b1c94a5de44970428e7a125428303c82811afd0ce5e246a3213938d1a6c2d613f84c11a5c44a8fe468f2828a2248d456b1a3856a76b83f2748456b10385691a3dea274083f6761465f00180921f846572688d0631b8d09190c20a64d422f84486920848aa634c9fca460822d069c1a604246331b682f1123c48e37f46232da88a5187df8a46a46170a48abd181e32a3268f4d17fca8a209a31512fc3e612f45fb0fd83ee7a8a02a6fe45ef0f69cb917ac21a7f28d321b2a2060eca0d67e545d700d85d60fc83ee61045d763083fa60c40930e3838a0d6807a17580921c8a02a06089d6277829601c80ee046853630c8585175c37e0e2838e01e8142194835a7fd85d60fc840e802a02a7d983e6739854a75645d71c889de275809280a82ba060829601c85360468aca26845a78948b75167c59e0988cca6e784da315932e1b69ea5167ccca6e784da4868b8a48144a71f18d421868d4a36887ce35d9f8a00182160848226167a42a01ea2ee81980ca4faa11a2dd8a1631685a624a80b2008866e12992b62ab8f3e2b389c209885c74698b8e48f45a711988a1167da0267840330aa966a15b8032215458b3139bb1160de5233f9ed915ac40272f455b15a855a773456b0fc840e75240e7039856a10090523819d7115adcd672d8cfe732456310099c5157d2e609891b5156c40273242af08aa0660ab8b4a82443df0f782f114fc20a7bb45337b29c021029d8d143c94e14345132f9816d006c01a23f44f3006a0f1041c01a04144df00684f1134c01a5b54497006a3c9123c01a8604467006992d112c01a852437300699fd0cfc01a3ac41b300681b10cdc01a886430b006a3fd0bec01a86142eb006a0e50a5c01a6bf4293006997d073c01a8494197006a095064c01a7ec416f0068afd02fc16e86e829202f8a0e25b881a7f58a9e02c800667c96ce3688dee273892a257a16207392b25f693ce52a9756064819637d961a1409e1d073cb8a073949e4a993c20a59749073cd7a3388b8a20784de25d84ea3cca08a3c781ce46d429305b80062fe894a0a482de3e78ed63de82ea2e285fa26f8d7a66f8c9e17d84d239242eb05b82920018bfa0b78ef63b587fe283894a02ca1420ba8d766c392ba37b94ae2e4807e21e42eb1ffa1ba7f5880a5b38da237b895e2ed94ae2e49f250b7cee61e9429305b80062fe82920b780b286e92c228a80065b38dee25794b65fa8b9201f84ea3b642df02ca1ba4b08d766c397ea37ba14252d869a3be429305b881a86e8aaa) (ReplayFast.packedGroup 6 0x6ad88ea01080c6016c08201680d9148dcf607799dd146deba0fc9d31133c01600e82ce001851a60f812a133451b00e80160b385021f4800602c82aa1488bfa146852703992b1148c0061e2840e31b8c4a0fd8c7a7439d16742836260f8b36243888671a99ca2129a961d39d05146c03a001851a077856267a451b00e8006141840272d40e70b3a00a82b80e5141c006794860a385450300e80160b3850208680920aa450300e80160b387c608a82260aa807a1948092060867513ec3f267744e767e81de75e44cf12e855a103840231a9cc512ec4ba31e8b3112edec631b9d8d129dd963219ed90bbdd967b68c567b940e703984a635682ee16044a7414840e0fc9d590f7cc6a3219d950f4c4a60f78caa00e8006352985e1bd99e212e814e81ba0d664186ba639997a16c80220f4843e16d883e8c944bb20483dd129c03a115c0160b343df00583dd113cd422a3443f678822a053a3a50f7c03a3af80050f3c4e20d18a490bec94e1b142eb010886600a808a13689ba37142db1a8937907dc7024b641e700e95f1073d3aa05492f245d860d015c0566c485726f1405715185426b8404f013805613941331af9399029d49a35e8d7602993fe1c740a735e80a6362978d029cd8a5268d7a35d821e2ae97a21b49b0e04c9799014c0062909fd67e093fe06788e625780522a7812a046812e07382fa07d82260b680a629e8d3e34c9caa0798d3a3af82aa0d6964a13083cd029ca9e4db8d5617b82ce4968a8e0f889e2029871219942db3509aee2a3876e1ca83b20b982da19941a70d2877a15a405329081a62908a9e08aa36e836805207c41e707982e90f4d9022a343cf1e0812e1d087250f1d34a1e496710e8d67259b966259e436b4a0893649f432f14c86ee103840670e432b3698d4d0c5c59235b41070418dfd0c2c5aa16b84cd0bdcd3272a42f31a787e610483fa677423700982350bac8428da42e31dd87b1095cb0e2c28b067ca41eb0df839a2d441630b88161075dd8a67a9d920759c75074cbe62f382cd014c05206441970829ef504ed6ae032c9365a84017032812e045801600187ce15e85021f08b86247813a02f800e17fa10259980b2141a38a06581b7228a2ee0f188360a5419706e82be06d86327ce417766983fa67641430bc86da225413b04980cb80a80060328226050813a1f798da60b85d6245a05a2ff8b2a001a11a04a8c7e205413b0328016050822680a87c605d83b22f68dfa1fa812a36887c635d81ea01d815e17d80066808bfe8818ec62ca814e14980224f984d20b98196074828e0c5825604e8e8d095c0060a384ea25382f66ea41d30e582be07491b246d91c62548c41074c2624b892f633889520e841972dd87a61438315050c0ca089801605087c605d83b22f68dfa02c819505dc0161f180ca80a830a05d414302f80160748142032822680a80061f7800e63680b660b85d6245a05a2ff8b2a846868a3ce834e0d084fa16241d302fa02a00180b246081d21f7800e63686da00189160bc800660ba161074c0b20328226005a02a1f1830a05d83b22f68dfa065e20634c8ec60538f0216b8bfe0ba921e14d847902dc73e10180b5032c0ca7f28df9032c1962ce80ca80a8006352811204a822a5b3881615e8e82085891e11981b9065e02a59a81764c240cb005a02a03280b2001819624580be0da419705d87c607840cb001a02a030c19603280c207480b702d998d065c19609581d22de42572e083ee67241976b681d266540cb10183fa68640c36b383f26b2401780a819603298da00180c260b85d61f88d4200582122a382921469aed065c0ca63680c20019f8a1f2857a3a68d4e0658b422ca8b3e1408506049812e04580b202f8b86228891e13781ba0af82560f79d3506dc89606d9f466b0845275140cb1f4803a1f640c335287e22ce8bfe2b980c208a82162a18d4a1f698da2ce80063a08cb62fc8506049812e04580be0aa800e24780ca2eb81ba0ca83fa7519d363139d3d0cac28670d8c4e70f40cb2b980ca28da2ee32888a1032c0ca22a40c30308d4a1f698da0018d46089a00a7ef9a462f5a05a1e38b6a278864200d83fa049812e7f3889e06e9849030cd4a2ce8a7208a9fbe2ff8aa227b8a9e2a989d22b98506049812e02c889e2eb81ba651994e0308a550a6c35221f417705d8d4a00540338168bfd005c03a02f80b200185d660b817635d8032089a05a0a687c62ff8d428408b2a2a3a11a17b8016046842a25684c60af8142194859e29f401735d80b202f803a00c829a05d800660b85d60898d422a385ee8168bfe2caa11a1f1a10268088160058296801807a03b8c862e39b9e0ca85a60a39bb66e6854a6e442f70bd8b8e4f342f70988b8e4ac40ef0e5894e157401700580ee04d8dfe01584ba2e1429b00e800660b8032175822605d8d422a385ee8168bfe2caa11a68087d229d80be02c8d766418b222dd850e205812a25686ce0309fd100cc03a02f80b205d8d76001829a1f4856e))) (q (q (ReplayFast.packedGroup 6 0x2f58ada0058bda00180ee0948bce2bc8ae65498bf2070813a00d9d2a74fa05a8be99e26be8056738813e7508d4a2af9d4607e8c4e0e8859674d413b0058ada2bc8bd22f380062f58bda03b82520708ae65498bf20fe841e70f813a089a42a1658cb670d8c4e0a141c306685ca2aa88e63378d4e35d84aa006818a10f9fca4fa804a0f1893e1b59655066c48e06e413b0fe841e70a821a08999e26b89bc61a1813e07687b60a140ef2a78aa225981ba0ae991903acca206d40df27b825224440b380a82aa82b9fba7b69eb602c837e2989e4e0379a25039c02a297a2728aa40df045812e6ac81ee7b140b382ba02a7b69d920fd9d0e024c29e3c5407b049800660f82ce0a98ebe01a800660f812661786f60b3820604a81127f59f8e1708b722d983e6132a3aa177406b0078da5018c0ea0b984c1012d69a5ac804a4d5405b27689f5013d0ae668401f02c80be0138062007803a0058006044812a01687c65ee8ada2fa8bee2f982b224783d261786f60cb88068be81621438139016c03a005801e01881e201387d20aa800600e9b8a0f480e604a832e04480b202f8d7619b858e016889201a807a6eb9d966a99d6a08e85424d4894e2dd407b001878a02484066ad823a10d807a037893600240df3798e222538271024c3d21e29c0a6a29bca08e843619f87463aa8dea389827201e8932002c0de00280e101ec00613a92e501acc7a001803a6e286f661783d28dc88ce01a9b9a6e49a7a19f823a451938101ac4126a7823a4b9828e4d4405b001803a0cb80b202f8d7605280ee13a8c6a1959bae1268312720404f001801e005803a018805a0e287c60f480e6617807a25c82064519caa0138252008405b007805a01a4087481a1a2484406b00e801e1f480165ee8bee2fa806200186f661783722a34063007803a018808601a8092001801600e80623af801e1f1819a021837601e806a00e8b2e335851213280ea0a5419b01a808600e806232f83ba0a5807905bccd6336816d01ac086007803a01883d20f09fb601a83ba1f1a03d01ac01e00e80627ed83c20f4a03e001801e005803a01883e22bc8ae62b683c202186f661787c61d283a607082fe147806a2208135024cd161f4408700e808600780620f498860f09fb6499408700780620f480861f180e60bd8091039c61280340930218062024801600e80061f18ebe00783d280f83e63349259024c0620218da2001801600e801e0f487c680f83e6328814a0af83da617825200892b619b408700e8016018801e1f497ba2fa8bee02480061ba8086001803a1bd985e0f480e692281de8be816246940e700e800603981de138840e1049b95039c0062fe91b5021c01600e806200787d25ee8ae62b680061ba83ce02184121039b960a68baa052409300186f661781f23ee82262da8495021c0860cc8705021dd7a0ce9bad018c2aa01880160a78091018c01e016c03a1f49f665ee401f016803a14087d2007875a1d780160b3806283082a9018c2ce0188ad60ae405b201801f1408da200e80160b3800602c84ce007811204a9bce01680ba0aa405b0b3983e0d784a61568c860c9a2467339aa672080c611080462d780da2409fed007c4ce00e801602c85021f480061e2805a21280861419d967449a2a077834600084da3718dd23778e2209d819a1e79bce0469ab6031803e036801e30c8999007c03a14087d2333801602185061339a2a077878a016884a76583460008dd2388826e001827602c84da066879e6f3811a6ad82323a48d760074087001803a0058502016884a13380b21e28d7602183f273d99de148834600084da3748e223a4827609b819a1e79bce0469a9a08c820e333801f03980061e2864e192801e49d420f35d920a4838a9622d88e24af8ee1066c5be256920a2539bcd021c00600e80160b38502016884a13380b21f4878a1399d7a67e824a0008dd23888276021894e1494087212800600e82ce09280027339bce046895a6a9803e021820e066424b0c0835280c9dcd083c0c63718dde30380d9066c03e1bc8d767778c3212b9c820c88002371a06a0b0827e1668315021c4161148c32777405b133803a00580b214087d21bc8da20b3800635da036083819a1399cce67e9dba00a805a4a4929e2539bce04689666a988ea031803e0218dc637780da11483be325926265e924a33aa3b1016c2ce80d9dba00a9cce219885e7739bce80c836204689660c09c826a988ea01080c61108059066c03a0b3a0360018d7614683f273d98aa67785220d1802a136827a219885e21488627529bce80c8362046896671b9a9a23a80420208dc681a8dde0b0824a038819a1668c8e3e089c909ec0b21bc80061e29292000929e4818dd22a5894e3338e9249886da09e864d083c03a02c86f2001878a35d85067659a2a0778346136853246280024a792063748cce1d58e92498924a08388f619392922a5894e09e45330b3a0367ae802a74488662179eda6f3a0320d8811a2599c96) (ReplayFast.packedGroup 6 0x7258dda2d78179002c1b66ad80020499a2a00f9c0a009800a794833a8aa8dca38b86e67ba80460208e5a159807632a9b3a0809f5e05381be008408301180020029e520499a2a702802606d9ab600f833a8aa8dca38b8dc681a8f6a0a89eda2b1836e725a2b27fb9ee611d9d1101dc0020499a2a0029e520779c0a009812e7b281b66ad803e0cea2aa3728e2e01d8f6a7b684de07f850e48a9fd648e4077000812668a800a7948046702802604b9eca06d9ab600f833a8aa8dca38b86e67ba8e5a1598caa6ce9f5e053802202b843e0cf85ca06e404703480020029e520499a2a702802604b9eca06d9ab600f833a8aa8dc637784160119d1203180da03588ee08e9ee61229ea1011c0020029e520499a2a702802606d9ab600f833a8aa8dc681a847611a9ee68ac9c95002c002702812e7b281b66ad8046038841603a809e7258076744847611b9ee67a888ee8ac823a3938dea0024077000812668a804603a809e725841601d81b66ad803e04b9eca03180827a8848a2c79ee5020c0c6009803e08e80d63788dae37382c2020858e0718661027c00206d9ab60499a2a04b9eca11aa09e1209d127a89ee608e88ee0279e2e0c282d224899624ba40eb000804601d812e7b2812668a81b66ad992664a830e0d09c967b6846a82784822dc9d127b9809e19e9e2e0c28c1a51b89b619c40e37028046034c076142800101dc00200e91be14f4047000812668a802606d9ab600f812e7b2830213f839a16183667ff9eda7259d122d7886a11c9fed000dd960009ee601d80e20c08122725804670282ce03a9a2a0eb8026034884a17083e1048c1b66ad812268a80e201d9d960009ee610e992664a8c5e0bb9eee0d883760b39e52007862e07792028678a527eda2f9048c0e2000837a0bb40eb76580027b98c6205840e301d9d960009ee63179eee00780ea00140770009ee676581b66ad804670282ce3188c5e7b29eee04a801e68a833201d80e272584927a887a208e96664b740e301d804670280027b99d963189eca04a9a2a00983320bb80d22128bb501dc04670280020bb9ee67658c627b288867ae8b2604a9a2a009833206d9ab600f82ce01d9c9613283a603481c221281c61708daa0f9407770280260b5837679481de0208dca38b82a24138e5a159a0d66ce4047765807672580460c6831e68a983e7b6404706d9ab60119d960009ee68ac8e4e3758c620bba0327b2838e0e49e5268a88867ae802a8aa407700082c60bb40030009c9601d82c67b69d9607c80760009c9612681b66ad9d120319d961089a2a00f834e03884ae7a896661e8823a0358de63888c827bb801e4b7835a79481de09b40e376580760009c961269d1268a81b604d8c320d381b66ad803e031842223a895a036a0363789eba373802a10940770009c9612682cd000c00276580760c6830668a983e7024077000807601e9a2901dc0022d981b66ad804601d81362219eba00a80e202081de794825a0b381d27ff8c26093806a14f40e300081b62d99ab6765842e0118dc6377a0ae0b381d27ff84a27a8823a03888ea309400306d9ab6765842e0119eda0488e4e37a81da74480c603688ea0c78b5e26182ce81a8e663758e4681281ee04a9a2a05584f60f2825e2ef80023098ad604f415704a9a2a7659eda0c782ea05541ef07b9d95076dd967b681da68a81f304a81ef3219ec9076c07606d813610a8be6649992a45183e506dc11a06d41c30c6804210c845906dc1c201a81b5070deca04583de7b69d963189ee67f58b3682682cd06dcabe14f405b80d8b4e0169b25058c12a7b241577ee9eb904fc84a219880e7ae413b124844503bcb3e2ff40c32ce80ab0188bfd01bc7366e7406302a821a085821200d80162f38bda04b811a008806e13180621de406f2f68bce001801600d80aa0848216086822604b812a046802280a806e1df80c206f852e6e7873617e9d01030c0ea1b29b9d01bc0c2244940220f806e130877e18d86ca13b9b9d03ac4ee20840ab00d80062f68ada04b80aa81682ba60b40ab00d812e0018bda1db40372f58bd202a804a80a8035012c2260e7403703a803602a966a2f38bd612a8aaa2bc8ada7f585ca2af8cde35d93ea012893e24d968503acbd22f580aa2bc99e20e74057045812611e40372f48bd602a8a9e001813a086815602a8abe35d8ab628f8bce59a8bd612a8aaa01580360128c0e7b34057015854d02ac0062f58bce03b9a0a2b682ba0058bda1be813e085821a089846602a813620580c214d879e0da9216135927102ac00603b8ada0ae813e085822611981b60648af2678821a08486fa0058bda04580ea13f839a02b816202a84621dc85e103ac0ee04f821611980e904fc0062f580ee2b682ba1be91822f480de0058bda2da822a816982e049889e7ef832904ecbd62f68bd210790c2627a05903be02a2f38bd22f58ada0018bda03b825206695262bc80360829ed67ac9916352a05a8be9ed26789b3604f9e1100dcbd2)) (q (ReplayFast.packedGroup 6 0x4481222288b2a03d4123046810f2cf80f700d8bfd03cdd8e764885a76240c30868f15019cc4a30f9d91017da2e7af88667b7405b762853a76e404708580061cc82ba2b582aa011800a0a78d3a1a68031011c11a011805a12d805d016c046046805a12c805f82b8655016c04680282ba7d98ad63558d3230984bd011c112046800a001810e019805e0768a6e7ed9fba82b88a2011801203a855a21a9bce1009329011c05a007c8a206b8011006d18e0998145002caa608484de078829200680f603c811625f822a111801e002a0ae0ae9f662b58c3a195401f084801a053a0b625f82922a9800680a803603081ee5c58616007804634a81fa0488195002c97e2a985ee00282cd07ccaba2ed41ef0b385ee11341eb61782ce1bd8205076e00a35541d301a800d073ca3e226408304982cd005c01602041cb00582d9071c01607340530058051070c0160ca41330058131029c01602941bf00585d106ac01606a41bb005860d06dc0161ce41a70058349027c01602741a30058529067c01620b41970058c1d063c0163c441530058151061c01663d417b005948105cc016142416b0059475059c0165e041630059399057c0165e2415b0059795055c01651f4147005927d050c01659f413f0059225047c0161df410300593a903fc01657f40e300593a5035c0164d240b71cf80b61b040cf0058669025c2f211f886a0a240470358046025826609a935203f922d025c04602596a1011c09603880d601180e202580ce1a596ad038c0ce02580d6009826609a80e203f869648c40e3253811e0408a9645f93562f280123438a120388cb64c2411f334811d038c15e0388102061811f13c917d040d35a03f9235038ca0a84c40cf033893602580d6009800613b811e48e825e4d782120a4844a1459dc9033c8b624d80960358026099826a2a580e23b88ee63bc8f42895a1de26c88fa03384de45f8cd24d640d70058096009967e035934a13c80fe59c8c5a1a3894e87d8f423b9869659d88b6038d86e00140d7005809600981525a040972aa80d6025801602983c5025c0d659a815e02540d72ae80122af892a0878aaa0a4895e06380e204080d6057860608a41034d681025ae40e35a994ca4d440d7179876a30f86e1025c0162ae80122af821e2aa967a0a4895e0f196721a99675021c0d6228801100cc0160694013005801202180963628032014813e5d19262054937e52f84f2038965616e973d04fc01604f8086025805200480068f1824504fc08602580125ed813e4ef801a001966a0a494be0ed969605184ee1b781660a095be763413f005808602580520564087004826a0588012363803204f9262462821208a815e13c800611284de4a4816603c808504fc0122aa813e0554033004803204f81420254033005805208b8016004805205a8172005805205a801236291822a7821a338825e4d393ae001a4262fe86de4ed800228c921e00c417309793bd05ac0123628aaa068415b05692a1058c266004415b097801300580125df815a4e58026054415b005815a13c9775056c0165df8ce200480961aa8162056927a2e8966d058c0165db80120be415b005a0721bc80120258a923388a1e39f8aae5c78f461d98f3259b85ce5b64013005976e0569396014927a5df80a6004415b005805249e84f2185977e5dd976e35d8a9a59b8ce205a415706793bd050c26605093bd04fc13e067801602582660018da600386de4d3413f0258156099826a04f822e46241570258a1e8348fce3cc826609a918a13c929a0889229050c26a1a492a25be85a234d8cea5ed960e5c280e1025c0165de809605093b9025c0165f38ce25de8d82025929e18e81565d084f25f19fca5ec815e8849691025c0165f3977a05693ba0098095056c0165de97ce055817281c966a5f196527e79692057822217c8f9a2938ace1c54157005867a5de81564ee8212001844a137851603c84d65824157005977a050d4ca5f3413f5d0826a49840e300580e25ef80525dc97aa5f08d9604093b20a4815a001822e03380f25ce872e58140e303893b204f819e4a5413f005826a5dc40e300582665dc40db76399ea2179d89035c816846886a02d81ad02fc3e60b3408f00581de137808e4a292ae1ea8bfa000408f005894e21c403b76a99ee2199da5009c016526401f0728039005c01e00580be009403b02380d600e9c15035c0da36f408f02380da77940278c5802500ec40a000402700980d6009845637e80e2115402700e8bc600e80060058d5234b83e60098d11048c6da08281967058eca15fa0066d040eb03a84fa67e40eb100840e67140e300782a5036c40e18a40d70aa801e19740d37b19d360fe9c35031c0c674c83fa70c40c710484026de409f154871a07d40830148da501dca9e8be8e3606240470478785009c142082400b09086ae0fa400300081b66ad812604b9a2a7b2803e002a03a7b6886a8029fba0ae82aa7ba82567ae81ea0c08356160802a794a2aa) (ReplayFast.packedGroup 6 0xd8192253804e10fa0b62c64073205a11a21680f22e69ba101bc02a0298915015c102054804e0724053018a02a7e2802a2ff8b3e2ca8086014806a046802a175982e7f58ab225781ee1918c261c3819d014e02a00a80622ff8b3e2ca808600085d660b800a01aa216451806d013c6da1b580d500bcc06196833500ac11600b812601c83da11a872a13fa00e0f982f60138d56802812e0a9800200a818632882521d4805201588aa2b4407304b802e0bd804e355a00a00a82a604980027f29fbe014807a01f404f049812e00b8dfa0bd83b211ba03e11a8bda8338476086872a7f2814e0088dfe5c389f227b807100bc02a04b8126020806200b80aa0438b420134083049812e00a847e0208092023404f00080d222880124ca83fa013409302b801280d80430108001023dd367cc84027b1408380e847d00fc0fa256809500ac08e24a802a00f8bda11d82f60f883e611a846e7f2a03e053802206680562ad403f00f802a02380120208b2a2cf81260008092027885e70b83fa74b409f05d8001024c722000408302a802900fe02a00ac08e004803e020a03600aa032049801d020c01202080020bc885e21a828a3ed80c500ac3860e0801f000801e1fc802a217840274b403f024808e004812611d80020bd8d562b4803e01fcbb6170807d023c92a049808e018809d023c92a04980ae00081167f5802602c808a1be88327e6891a11d8a822a182f2355822a0239fbe1bf81e622840b30a98d1102be03a0ad409f2ff802e296408b02780ae1b7808a03240af2508936057409f02786de059894e056409f02296ad025c8327e6891a3a08e522a08b3e2ce81ce070400f1bc800e0698f6e027408b2538d6901bc00e047806d017e372103a3721019c31010d32a1008041014c8a200487d60108412013404327f9f1d00fc03e21a885a6678412693403f00a84123119c4d00ada662179f21007c86a2169a4e10099d1003c1be06a4003014805e000a03a0074003017805200f800200784820db8171000c05200f847602b8e5202c805200f847602b8e520bc805e000848600a83d6010885e2978ece376808a0c0800d00fc05e014801e014812e025800e13f83b2000803e68b8c46688403f025805204b800e13f83b20008302017803e02d8c467ac40b700a8002045812e0e6836e3119c8e6ab804211780b500fc052045812e0179ebe7b39aba00f800e0c084fe0e683b279580e600040af017801e014409702580ad02ddc8e7928b620778b59003c03607c800d02bc0ae01482e204b80020ff8c4674240af0149c0e02580ae02cc12e11f40af3118001025c05e01480ee007c12e007407f13f83e1017c05e0368809017c07e014805e0048ad27ee8d560bd812e3ed8095017c07e0009fd613c8cd202f4053014805e01fcb3e02a405f01480aa2ca805e27389e205a88a6004405f01480aa2d08b2a017800e00d83ba0078d42046807e004895a6bb80de2298186291875202b80cd01fc05202a8b2a0078b42017800e02c8d4200d817a04f806602d813284683ee01f406702a8b2a2d083b237e813a3679fca3c0a03d017c05202a8b2a0078b420189f8a2a79fd6885895e0048c2605a813e01791463158dfa84640530368052019a03682b801d036c14601edfd601a406700486ea0cb807a21a8fb6052405301480020a4806602fcbfa00640670a48002258801202f80f602c80da019a036126814103dc0f600040bf0a4800202f80f70298bfa76884ee06840bf06581ae82b9fca17080bd006c12203d801906bc22682b86f661782ce01a899e25785ee45141972588069050c14204f40db0b3800205280663198c6e12680b2768405301481d101ec6ea000807a036417b6489912219980505ad802643886664741472ae800d02cc12e00d83ae00180b205141430fd8c6e74340b304b81420008c6e02c414704b811a00d83ae00181420008bfa01981460a78fa5051c3ae1069fba07541437db80a9019c0667668c6e7b7413f67a816a76441337438866741412304892ad035c13e0508262035407f2199bfd01ec32e102885e6ff403700d800201e8006002801635d8bfa01f918e05492b101fcd7603d81227f580121c28bb60689a26097807e4b94123237815d03dcaaa03d407b00d807903dc26a04c407b000807a04a812612e403700d80ef2ca80a900dc0f6048803604da06635d82ca002806235080ee2ff8146065921e06b416b2199d89055c01205a817a05582de06d8c5a84b41af00486b605492e62ee92ee1ff9eb5065cd7600d80f6048813681982ca0028006350806203b81460048bf22ac819633481ba1ad839631684ee189419703d812200d81362ac8d7681982ca00281c5051dfd62569aee03788a629181c5048c03604ba38a043801d00dc12604a809a35d8006002810e00d8bfe2ca812205184ee06e4147002812a03c80127f581c5048c00a001812a13a80f276480122e39fd604040f7044811a03d801254981ae7e28bad03dc11a))))) (q (q (ReplayFast.packedGroup 4 0x2cf804e37e83b20bd821a00f802200485be63e80de188402300f802a0138dfa0ec82f67f2804a04d80020188bfe2ce8e9a35d821a2cf8b2a2c0a02a0028bf201480662e28b92008879600e84920eb86b5019c92a67d9baa6a885567758c9e885842a15d8f8a7748e5608d9c7e1249daa1e5823a058a38e038405300aa02a0188bfe2ca8b3e00f804e37e83b20bd9fca01281360008b3a3a68d760028bf213b840613a80222e2818606e98520199f6d008c92a0148a9e88582521ad8cbe0084053212800a040a1f20428cbe055404b1278536053a03d00fc09a04a80622ff8b3a0138dfa3a69fca0bd83b22cf8b2a80a800a00a804a014803e004806e01c894a006a33a845407370d840676f406f0269fca0bd802a134814e80f84921d880ce0ea405304a9d9200d9ec631884d20149edd012c0622ff8b3a0138dfa3a682f60ec806e00d830202e80122e2804901bc04e0bd83b237e803e0048b8a2e4804b026811204a9fca00281022ad804a1ad89d663e84d2248805305384a280f403f04a804e0bd83b280a806200a9fd6028803e008808a6329715013c0622ff8b3e2ca9a0280a800a00aa11a01b8d76014812a026881632180720049fd64f980ba028801a) (ReplayFast.packedGroup 3 0x9806a08f401b008802a00582ce87981d9005c0220bd8d5235d800a005801a7f28036000803a7f5805500ec02a00d8022006822a03086ea7f280020f98ae62b68012203805e2198ba605240370069fca0f98ae62b6822a08580220bd8d56354802a04a837211982ae00d8bb2004880e0cb805e2168149006c01600280220bd8d5600a822680281ea1bd985e2a3899e2fb98fa012803a04a832e00f818a053a03e1289f9a8ea8012252801900fc18205b8c22041403b0bd802a0088d56802985e08986f62a398fa07a8d520938069005c0220bd8016354402300a80622ff8b2a)) (q (ReplayFast.packedGroup 2 0xa802200582ce0a78026004a036006a00a3558d2a801806a002803200b8d2e2a08a6e1cc800e096838a00080ea00780761568b8a0108866257805a01184ee13680fd003c302002803206c8732063800e2768cf215a8ab6488811e176811a241402f0aa817e00b4027008802a0059fd6) (ReplayFast.packedGroup 1 0x6008802a00582ce2f0802200a80160b382aa))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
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
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3611:=zb 30 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3767:=zb 48 1 (by decide)
  intro h16 h56 h63 h70 h72 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30941 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1104,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1104,Z1104⟩,⟨Z1754,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1754,Z1754⟩,⟨Z2787,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z344,(zp true [28,31] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R u72 Z1235 72),(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90) u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2021 u47 47),(zp false [27,63] [40] 1 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z3070,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3070,Z3070⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,22,31] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1416,(R (zp true [22,35,37] [] 0 0 (by decide)) u102 102),Z1416,Z1416⟩,⟨(R u107 Z2241 107),(zp false [3,24,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3433,(zp false [24,27,57] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z989,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z989,Z989⟩,⟨(R u63 Z1576 63),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2522,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3686,(zp false [30,39,51] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [19,22] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1160,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1160,Z1160⟩,⟨bk107.1.2.1.1.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2842 56),(zp false [17,39,57] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z429,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z429,Z429⟩,⟨Z1312,(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),Z1312,Z1312⟩,⟨(R u56 Z2057 56),(zp false [33,51] [40] 1 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z3186 126),(zp false [20,39,57] [] 0 0 (by decide)),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z764,(zp true [11,26,28] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1434,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u102 102),Z1434,Z1434⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,30,63] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3498,(zp false [24,57,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1005,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨(R u63 Z1592 63),(zp true [28,35,47] [] 0 0 (by decide)),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3759,(zp false [39,53,63] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(zp true [19,31,47] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1869,(zp false [20,27] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨(R u56 Z2858 56),(zp false [18,23,53] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [11,14,26] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1329,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1329,Z1329⟩,⟨Z2155,(zp false [3,9,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u63 Z3271 63),(zp false [23,27,63] [] 0 0 (by decide)),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,31,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1468,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z1468,Z1468⟩,⟨bk109.1.2.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3575,(zp false [27,51,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1027,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1027,Z1027⟩,⟨(R Z1623 u127 127),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2628,(zp false [17,20,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (zp true [25,31] [32] 0 0 (by decide)) u90 90),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1197,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1197,Z1197⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2960,(zp false [20,23,33] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z559,(zp true [11,19,47] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1393,(zp true [22,26,35] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3339,(zp false [23,39,53] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z957,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z957,Z957⟩,⟨(R Z1514 u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2486 u80 80),(zp false [6,39,63] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3633,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3633,Z3633⟩⟩,⟨⟨Z1063,(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),Z1063,Z1063⟩,⟨Z1656,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [14,22] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(zp true [19,22,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R Z1781 u66 66),(zp false [3,39] [46] 0 1 (by decide)),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [28,41] [32] 0 1 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1255,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u86 86) u102 102),Z1255,Z1255⟩,⟨Z2041,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2041,Z2041⟩,⟨Z3076,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,22,41] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1420,(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),Z1420,Z1420⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,27,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3460,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z993,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z993,Z993⟩,⟨Z1580,(zp true [26,41,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3712,(zp false [30,53,57] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [19,28] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1164,(zp true [19,26,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1841,(zp false [17,51] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R u56 Z2846 56),(zp false [17,51,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1316,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1316,Z1316⟩,⟨(R u56 Z2066 56),(zp false [51,54] [40] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(zp false [20,51,63] [] 0 0 (by decide)),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,26,41] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1444,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1444,Z1444⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3517,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1009,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1009,Z1009⟩,⟨Z1601,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1601,Z1601⟩,⟨Z2574,(zp false [17,18,23] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3763,(zp false [51,54,63] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1185,(zp true [19,35,41] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1879,(zp false [20,30] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2862 56),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,14,41] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1362,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),Z1362,Z1362⟩,⟨Z2178,(zp false [3,17,27] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u56 Z3281 56),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z901,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z901,Z901⟩,⟨Z1480,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1480,Z1480⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3585,(zp false [27,53,63] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z1031,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1031,Z1031⟩,⟨Z1627,(zp true [31,38,41] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R u56 Z2647 56),(zp false [17,23,24] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨Z320,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z320,Z320⟩,⟨Z1201,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1201,Z1201⟩,⟨Z1960,(zp false [23,51] [46] 0 1 (by decide)),Z1960,Z1960⟩,⟨(R Z2971 u62 62),(zp false [20,23,54] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(zp true [22,26,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3355,(zp false [23,51,54] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨Z962,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z962,Z962⟩,⟨Z1520,(zp true [26,28,47] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨(R u49 Z2505 49),(zp false [9,17,24] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3652,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩,⟨⟨Z1068,(zp true [14,38,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(zp true [14,31] [32] 0 1 (by decide)),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1151,(zp true [19,22,41] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk43.1.1.2.2.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2832,(zp false [17,30,57] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨(R u72 Z389 72),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2047,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2047,Z2047⟩,⟨(R u63 bk45.2.2.2.2.2.1 63),(zp false [20,30,53] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.2.1 63),(R u63 bk45.2.2.2.2.2.1 63)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1425,(zp true [22,38,47] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3472,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3472,Z3472⟩⟩,⟨⟨Z997,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z997,Z997⟩,⟨Z1584,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,27,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3721,(zp false [33,51,53] [] 0 0 (by decide)),Z3721,Z3721⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1168,(zp true [19,28,35] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1852,(zp false [17,57] [46] 0 1 (by decide)),Z1852,Z1852⟩,⟨(R u56 Z2850 56),(zp false [17,57,63] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z463,(R (zp true [38,59] [32] 0 0 (by decide)) u124 124),Z463,Z463⟩,⟨Z1320,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z1320,Z1320⟩,⟨(R u72 Z2093 72),(zp false [53,54] [46] 0 1 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u63 (R Z3232 u47 47) 63),(zp false [20,54,63] [] 0 0 (by decide)),(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,28,35] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1460 u90 90),(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk45.1.2.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3540,(zp false [27,30,51] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z1019,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1019,Z1019⟩,⟨Z1609,(zp true [28,41,47] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(zp true [22,28] [32] 0 1 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1189,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1189,Z1189⟩,⟨Z1886,(zp false [20,51] [40] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2893,(zp false [18,39,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,19,22] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1384,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1384,Z1384⟩,⟨(R Z2202 u110 110),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3306 126),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z907,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z907,Z907⟩,⟨Z1490,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u102 102),Z1490,Z1490⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,23,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3608,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3608,Z3608⟩⟩,⟨⟨Z1035,(zp true [14,31,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u16 Z1633 16),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2670,(zp false [17,23,33] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R Z325 u8 8),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u56 Z1210 56),(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1967 u6 6),(zp false [24,57] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [20,24,39] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z589,(R (R (zp true [11,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z589,Z589⟩,⟨Z1407,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1407,Z1407⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3385,(zp false [23,53,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨Z972,(zp true [14,19,35] [] 0 0 (by decide)),Z972,Z972⟩,⟨(R Z1540 u14 14),(zp true [26,31,41] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3671,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u86 86),(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1155,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1155,Z1155⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R (R Z2837 u120 120) u127 127),(zp false [17,33,53] [] 0 0 (by decide)),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z398 72),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1308,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1308,Z1308⟩,⟨Z2051,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(zp false [20,33,53] [] 0 0 (by decide)),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R u16 Z726 16),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1430,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3491,(zp false [24,30,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z1001,(zp true [14,22,31] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u63 Z1588 63),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3735,(zp false [39,51,53] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [21,28] [16] 0 0 (by decide)) u86 86),Z139,Z139⟩,⟨Z1177,(zp true [19,31,35] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1859,(zp false [18,51] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨(R u56 Z2854 56),(zp false [18,23,27] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1324,(R (R (zp true [21,37,41] [] 0 0 (by decide)) u86 86) u102 102),Z1324,Z1324⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,6,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(zp true [11,28,47] [] 0 0 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1464 u124 124),(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.2.1.1.1.2,(zp false [3,54,63] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3550,(zp false [27,30,63] [] 0 0 (by decide)),Z3550,Z3550⟩⟩,⟨⟨Z1023,(zp true [14,26,47] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1619,(zp true [31,35,38] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,(zp true [19,41,47] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1890,(zp false [20,54] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,23,24] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,19,35] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1389,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1389,Z1389⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,18,23] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3325,(zp false [23,30,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R (R Z932 u66 66) u81 81) u86 86),(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨Z1507,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z1507,Z1507⟩,⟨Z2478,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,⟨Z3614,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩,⟨⟨Z1039,(zp true [14,35,38] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨(R u16 Z1639 16),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2678 u124 124),(zp false [17,23,54] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(zp true [26,38] [32] 0 1 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 Z1219 56),(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90) u102 102),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2015,(zp false [27,51] [40] 0 0 (by decide)),Z2015,Z2015⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,(zp true [22,31,35] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3412,(zp false [24,27,30] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R Z984 u81 81),(zp true [14,19,47] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1572,(zp true [26,35,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.1.1,(zp false [9,20,24] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3680,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1097,(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2734,(zp false [17,27,57] [] 0 0 (by decide)),Z2734,Z2734⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1106,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1106,Z1106⟩,⟨Z1771,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1771,Z1771⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z345,(zp true [28,35] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R u72 Z1244 72),(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2023,(zp false [27,63] [46] 0 1 (by decide)),Z2023,Z2023⟩,⟨Z3073,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,22,35] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1417,(zp true [22,35,38] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨Z2242,(zp false [3,27,30] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3434,(zp false [24,27,63] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z990,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z990,Z990⟩,⟨Z1577,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1577,Z1577⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,24,27] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3707,(zp false [30,39,63] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1161,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1161,Z1161⟩,⟨Z1833,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1833,Z1833⟩,⟨(R u56 Z2843 56),(zp false [17,39,63] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1313,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u102 102),Z1313,Z1313⟩,⟨Z2060,(zp false [39,51] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R u126 Z3189 126),(zp false [20,39,63] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z767,(zp true [11,26,31] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1435,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),Z1435,Z1435⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3500,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1006,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1006,Z1006⟩,⟨Z1593,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1593,Z1593⟩,⟨bk113.2.1.1.1.1,(zp false [9,30,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3760,(zp false [39,54,63] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1182,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1182,Z1182⟩,⟨Z1875,(zp false [20,27] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨(R u56 Z2859 56),(zp false [18,27,51] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [11,14,28] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1330,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z1330,Z1330⟩,⟨Z2175,(zp false [3,17,18] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,31,41] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1471,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u90 90) u102 102),Z1471,Z1471⟩,⟨bk109.1.2.1.1.2,(zp false [6,17,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3578,(zp false [27,51,63] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z1028,(zp true [14,28,38] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R Z1624 u127 127),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u56 Z2639 56),(zp false [17,20,53] [] 0 0 (by decide)),(R u56 Z2639 56),(R u56 Z2639 56)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1198,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1198,Z1198⟩,⟨(R (R Z1939 u69 69) u102 102),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2962,(zp false [20,23,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z565,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z565,Z565⟩,⟨Z1394,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),Z1394,Z1394⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3351,(zp false [23,39,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z958,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z958,Z958⟩,⟨(R Z1515 u94 94),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,51,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3635,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3635,Z3635⟩⟩,⟨⟨Z1064,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1064,Z1064⟩,⟨Z1658,(zp true [35,41,47] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.2.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1148,(zp true [19,22,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R (R Z1782 u66 66) u102 102),(zp false [3,51] [46] 0 1 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u56 Z2797 56),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [28,47] [32] 0 1 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1292,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1292,Z1292⟩,⟨Z2043,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z3077,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,22,47] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1421,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1421,Z1421⟩,⟨bk43.2.1.2.1.1,(zp false [3,27,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3464,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z994,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z994,Z994⟩,⟨(R u63 Z1581 63),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3715,(zp false [30,54,63] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1165,(zp true [19,26,47] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1847,(zp false [17,51] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨(R u56 Z2847 56),(zp false [17,53,54] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [38,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1317,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1317,Z1317⟩,⟨Z2080,(zp false [51,63] [40] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(zp false [20,53,54] [] 0 0 (by decide)),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,26,47] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1445,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1445,Z1445⟩,⟨bk45.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3519,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1016,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1016,Z1016⟩,⟨Z1603,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1603,Z1603⟩,⟨Z2575,(zp false [17,18,27] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3767,(zp false [51,57,63] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (zp true [21,59] [32] 0 1 (by decide)) u86 86) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1186,(zp true [19,35,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1880,(zp false [20,33] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R u56 Z2864 56),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,14,47] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1365,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨Z2179,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,⟨(R u56 Z3282 56),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z904,(zp true [11,35,38] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1481,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1481,Z1481⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3591,(zp false [27,54,63] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z1032,(zp true [14,31,35] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R u16 Z1628 16),(zp true [31,38,47] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2648,(zp false [17,23,27] [] 0 0 (by decide)),Z2648,Z2648⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R (zp true [25,37] [32] 0 1 (by decide)) u90 90) u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1203,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z1203,Z1203⟩,⟨Z1964,(zp false [23,53] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R u126 Z2978 126),(zp false [20,23,57] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1401,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1401,Z1401⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,20,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3357,(zp false [23,51,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z967,(zp true [14,19,26] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1521,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1521,Z1521⟩,⟨bk113.1.1.1.2.1,(zp false [9,17,27] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3653,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1083,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1083,Z1083⟩,⟨(R Z1673 u94 94),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,24,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1152,(zp true [19,22,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk43.1.1.2.2.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [17,30,63] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zp true [31,38] [32] 0 1 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [21,28,31] [] 0 0 (by decide)) u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2048,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2048,Z2048⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(zp false [20,30,63] [] 0 0 (by decide)),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1426,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1426,Z1426⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3473,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3473,Z3473⟩⟩,⟨⟨Z998,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z998,Z998⟩,⟨(R u63 Z1585 63),(zp true [28,31,38] [] 0 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,27,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3722,(zp false [33,51,63] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1172,(zp true [19,28,41] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1853,(zp false [18,20] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2851 56),(zp false [18,20,23] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z474,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z474,Z474⟩,⟨Z1321,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1321,Z1321⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [54,63] [40] 0 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u63 (R Z3234 u47 47) 63),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3545,(zp false [27,30,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z1020,(zp true [14,26,28] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1610,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [22,31] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1190,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1190,Z1190⟩,⟨Z1887,(zp false [20,51] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.2.1.1,(zp false [18,51,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1385,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1385,Z1385⟩,⟨(R Z2203 u110 110),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(zp false [23,30,33] [] 0 0 (by decide)),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z908,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),Z908,Z908⟩,⟨Z1492,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u102 102) u124 124),Z1492,Z1492⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,23,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3609,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3609,Z3609⟩⟩,⟨⟨Z1036,(zp true [14,31,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1636,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1636,Z1636⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [17,23,39] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1212,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1212,Z1212⟩,⟨(R Z1969 u6 6),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z594,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z594,Z594⟩,⟨Z1408,(zp true [22,28,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,23,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3386,(zp false [23,53,63] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨Z979,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z979,Z979⟩,⟨(R Z1541 u62 62),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3672,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [37,47,59] [] 0 0 (by decide)) u102 102) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,22] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1156,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1156,Z1156⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R (R Z2838 u120 120) u127 127),(zp false [17,39,51] [] 0 0 (by decide)),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1309,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1309,Z1309⟩,⟨(R u56 Z2052 56),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z729 16),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1431,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1431,Z1431⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3493,(zp false [24,30,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1002,(zp true [14,22,35] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1589,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z1589,Z1589⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3739,(zp false [39,51,54] [] 0 0 (by decide)),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [21,28] [32] 0 0 (by decide)) u86 86),Z141,Z141⟩,⟨Z1178,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1178,Z1178⟩,⟨Z1862,(zp false [20,23] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2855 56),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z481 u14 14),(zp true [11,14,19] [] 0 0 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1325,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1325,Z1325⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,6,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3264,(zp false [23,27,51] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3564,(zp false [27,33,63] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨Z1024,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1024,Z1024⟩,⟨(R Z1620 u127 127),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1194,Z1194⟩,⟨bk45.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2946,(zp false [20,23,27] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1390,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1390,Z1390⟩,⟨bk43.2.1.1.1.1,(zp false [3,18,27] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3326,(zp false [23,33,39] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),(zp true [11,38,41] [] 0 0 (by decide)),(R (R (R Z933 u66 66) u81 81) u90 90),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨Z1509,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1509,Z1509⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3616,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩,⟨⟨Z1040,(zp true [14,35,41] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨(R u16 Z1641 16),(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R (R Z2679 u120 120) u124 124),(zp false [17,23,57] [] 0 0 (by decide)),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z335 72),(zp true [26,41] [32] 0 1 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1222 u8 8),(R (R (zp true [21,25,38] [] 0 0 (by decide)) u86 86) u90 90),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2017 u47 47),(zp false [27,51] [46] 0 1 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),(zp false [20,27,53] [] 0 0 (by decide)),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1413,(zp true [22,31,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3417,(zp false [24,27,39] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R Z985 u81 81),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1573,(zp true [26,35,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3682,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩,⟨⟨Z1099,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1099,Z1099⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2737 56),(zp false [17,27,63] [] 0 0 (by decide)),(R u56 Z2737 56),(R u56 Z2737 56)⟩,(zp true [11,31] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [14,19] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1108,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1108,Z1108⟩,⟨(R (R Z1779 u66 66) u102 102),(zp false [3,39] [40] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨Z346,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z346,Z346⟩,⟨(R (R Z1249 u86 86) u120 120),(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2025,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2025,Z2025⟩,⟨Z3074,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩,⟨⟨Z618,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z618,Z618⟩,⟨Z1418,(zp true [22,35,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,27,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3437,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z991,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z991,Z991⟩,⟨Z1578,(zp true [26,38,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3708,(zp false [30,51,57] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1162,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1162,Z1162⟩,⟨Z1837,(zp false [17,39] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u56 Z2844 56),(zp false [17,51,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1314,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1314,Z1314⟩,⟨(R u56 Z2061 56),(zp false [39,54] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z3195 126),(zp false [20,51,53] [] 0 0 (by decide)),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,26,35] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1438,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1438,Z1438⟩,⟨bk45.1.2.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3501,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1007,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1007,Z1007⟩,⟨Z1599,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1599,Z1599⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,51,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3761,(zp false [51,53,54] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1183,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1183,Z1183⟩,⟨Z1876,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1876,Z1876⟩,⟨(R u56 Z2860 56),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1331,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z1331,Z1331⟩,⟨Z2176,(zp false [3,17,20] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z883,(zp true [11,31,47] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1473,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1473,Z1473⟩,⟨bk109.2.1.2.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3579,(zp false [27,53,54] [] 0 0 (by decide)),Z3579,Z3579⟩⟩,⟨⟨Z1029,(zp true [14,28,41] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1625,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1625,Z1625⟩,⟨(R u56 Z2645 56),(zp false [17,20,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.1,(R (zp true [25,35] [16] 0 0 (by decide)) u90 90),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1199,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z1199,Z1199⟩,⟨Z1944,(zp false [23,39] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨Z2966,(zp false [20,23,51] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1395,(zp true [22,26,38] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3352,(zp false [23,39,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z959,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z959,Z959⟩,⟨(R Z1516 u94 94),(zp true [26,28,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3639,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z1065,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1065,Z1065⟩,⟨Z1660,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1660,Z1660⟩,⟨Z2705,(zp false [17,24,53] [] 0 0 (by decide)),Z2705,Z2705⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1149,(zp true [19,22,35] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1784,(zp false [6,20] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u63 Z2801 63),(zp false [17,30,51] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1293,(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),Z1293,Z1293⟩,⟨Z2044,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2044,Z2044⟩,⟨Z3078,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1422,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1422,Z1422⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3465,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z995,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z995,Z995⟩,⟨(R u63 Z1582 63),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3716,(zp false [30,57,63] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [19,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1166,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1166,Z1166⟩,⟨Z1849,(zp false [17,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2848 56),(zp false [17,53,57] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z455,(zp true [38,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1318,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1318,Z1318⟩,⟨(R u72 Z2082 72),(zp false [51,63] [40] 1 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(zp false [20,53,57] [] 0 0 (by decide)),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z776,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨Z1447,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u102 102),Z1447,Z1447⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3521,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1017,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1017,Z1017⟩,⟨Z1604,(zp true [28,38,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.2.1.2.1.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1187,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z1884,(zp false [20,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2865 56),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1369,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1369,Z1369⟩,⟨Z2197,(zp false [3,17,30] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3283,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3283,Z3283⟩⟩,⟨⟨Z905,(zp true [11,35,41] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1483,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u90 90) u102 102),Z1483,Z1483⟩,⟨bk45.2.1.2.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3601,(zp false [27,57,63] [] 0 0 (by decide)),Z3601,Z3601⟩⟩,⟨⟨Z1033,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1033,Z1033⟩,⟨Z1630,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1630,Z1630⟩,⟨Z2652,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 Z1205 56),(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1965 u6 6),(zp false [23,53] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u126 Z2989 126),(zp false [20,23,63] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z579,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z579,Z579⟩,⟨Z1403,(zp true [22,28,31] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.2.1.1.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3359,(zp false [23,51,63] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z968,(zp true [14,19,28] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1524,(zp true [26,31,35] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3654,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z1089 u69 69) u81 81) u86 86),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1089 u69 69) u81 81) u86 86),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (zp true [37,38,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1153,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨bk43.1.1.2.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [17,33,39] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [31,41] [32] 0 1 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2049,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [20,33,39] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1428,(zp true [22,41,47] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3488,(zp false [24,30,51] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z999,(zp true [14,22,26] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1586,(zp true [28,31,41] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.2.1.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3724,(zp false [33,53,57] [] 0 0 (by decide)),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1175,(zp true [19,28,47] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1856,(zp false [18,23] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2852 56),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z475,(zp true [41,47] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1322,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),Z1322,Z1322⟩,⟨Z2102,(zp false [54,63] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨(R u63 (R Z3235 u47 47) 63),(zp false [23,24,53] [] 0 0 (by decide)),(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,28,38] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [3,51,54] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3546,(zp false [27,30,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z1021,(zp true [14,26,31] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1612,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z1612,Z1612⟩,⟨bk113.2.1.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [22,38] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1191,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1191,Z1191⟩,⟨Z1888,(zp false [20,53] [40] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,51,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,19,28] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1387,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1387,Z1387⟩,⟨(R Z2204 u110 110),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3317,(zp false [23,30,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1503,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1503,Z1503⟩,⟨Z2435,(zp false [6,27,53] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3611,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3611,Z3611⟩⟩,⟨⟨Z1037,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨(R u16 Z1637 16),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R (R Z2676 u120 120) u124 124),(zp false [17,23,51] [] 0 0 (by decide)),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z332 72),(zp true [26,28] [32] 0 1 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u56 Z1214 56),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,(zp false [27,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨Z605,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z605,Z605⟩,⟨Z1409,(zp true [22,28,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3388,(zp false [23,54,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z980,(zp true [14,19,38] [] 0 0 (by decide)),Z980,Z980⟩,⟨(R (R Z1544 u14 14) u62 62),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk113.1.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3675,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z88,Z88⟩,⟨Z1158,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1158,Z1158⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2839 u127 127),(zp false [17,39,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z406,(zp true [35,38] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1310,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1310,Z1310⟩,⟨Z2054,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z2054,Z2054⟩,⟨bk109.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1432,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1432,Z1432⟩,⟨bk107.2.1.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3495,(zp false [24,51,63] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1003,(zp true [14,22,38] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u63 Z1590 63),(zp true [28,35,38] [] 0 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3756,(zp false [39,51,63] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z156,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),Z156,Z156⟩,⟨Z1179,(zp true [19,31,38] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1863,(zp false [20,23] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2856 56),(zp false [18,23,39] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1326,(R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102) u124 124),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u63 (R u56 Z3269 56) 63),(zp false [23,27,53] [] 0 0 (by decide)),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,31,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1466,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1466,Z1466⟩,⟨bk109.1.2.2.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3572,(zp false [27,39,63] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1025,(zp true [14,28,31] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R Z1621 u127 127),(zp true [31,35,47] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,20,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1195,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1195,Z1195⟩,⟨bk45.1.1.2.2.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2949,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,19,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1391,(zp true [22,26,28] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3335,(zp false [23,33,53] [] 0 0 (by decide)),Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1510,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z1510,Z1510⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3619,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3619,Z3619⟩⟩,⟨⟨Z1041,(zp true [14,35,47] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨(R u16 Z1642 16),(zp true [35,38,41] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [17,23,63] [] 0 0 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [26,47] [32] 0 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1232,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),Z1232,Z1232⟩,⟨(R Z2018 u47 47),(zp false [27,53] [46] 0 1 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z3063,(zp false [20,27,57] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,22,26] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1414,(zp true [22,31,47] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3418,(zp false [24,27,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨(R Z986 u81 81),(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1574,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3683,(zp false [30,33,39] [] 0 0 (by decide)),Z3683,Z3683⟩⟩,⟨⟨Z1100,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u86 86) u102 102),Z1100,Z1100⟩,⟨Z1731,(zp false [3,20] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 Z2750 56),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1110,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1110,Z1110⟩,⟨(R (R Z1780 u66 66) u102 102),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R Z352 u69 69),(zp true [28,38] [32] 0 1 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1254,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1254,Z1254⟩,⟨Z2032,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨Z3075,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,22,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1419,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3439,(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z992,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z992,Z992⟩,⟨(R u63 Z1579 63),(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3710,(zp false [30,51,63] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [19,26] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1163,(zp true [19,26,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1840,(zp false [17,39] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨(R u56 Z2845 56),(zp false [17,51,54] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1315,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1315,Z1315⟩,⟨(R u56 Z2063 56),(zp false [39,63] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(zp false [20,51,54] [] 0 0 (by decide)),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [11,26,38] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1439,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1439,Z1439⟩,⟨bk45.2.1.1.1.1,(zp false [3,33,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3505,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1008,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1008,Z1008⟩,⟨Z1600,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1600,Z1600⟩,⟨bk113.1.2.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3762,(zp false [51,53,63] [] 0 0 (by decide)),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z165,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),Z165,Z165⟩,⟨Z1184,(zp true [19,35,38] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1877,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1877,Z1877⟩,⟨(R u56 Z2861 56),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z512,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z512,Z512⟩,⟨Z1360,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u86 86) u124 124),Z1360,Z1360⟩,⟨Z2177,(zp false [3,17,23] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u63 Z3274 63),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z894,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z894,Z894⟩,⟨Z1477,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [6,17,63] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3582,(zp false [27,53,57] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨Z1030,(zp true [14,28,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1626,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1626,Z1626⟩,⟨(R u56 Z2646 56),(zp false [17,20,63] [] 0 0 (by decide)),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z300,(R (zp true [25,35] [32] 0 0 (by decide)) u90 90),Z300,Z300⟩,⟨Z1200,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u86 86) u102 102),Z1200,Z1200⟩,⟨Z1955,(zp false [23,51] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2968 u62 62),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z573,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z573,Z573⟩,⟨Z1397,(zp true [22,26,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3353,(zp false [23,51,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z960,(zp true [14,19,22] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R Z1517 u94 94),(zp true [26,28,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3641,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1067,(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1067,Z1067⟩,⟨Z1669,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1669,Z1669⟩,⟨bk113.2.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1150,(zp true [19,22,38] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,27] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u63 Z2807 63),(zp false [17,30,53] [] 0 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u72 Z386 72),(zp true [31,35] [32] 0 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2046,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2046,Z2046⟩,⟨Z3105,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1423,(zp true [22,38,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3471,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3471,Z3471⟩⟩,⟨⟨Z996,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z996,Z996⟩,⟨Z1583,(zp true [28,31,35] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3719,(zp false [33,39,53] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1167,(zp true [19,28,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1850,(zp false [17,53] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2849 56),(zp false [17,53,63] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z459,(R (zp true [38,59] [16] 0 0 (by decide)) u124 124),Z459,Z459⟩,⟨Z1319,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1319,Z1319⟩,⟨(R u72 Z2084 72),(zp false [51,63] [46] 0 1 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u63 Z3220 63),(zp false [20,53,63] [] 0 0 (by decide)),(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,28,31] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1456,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1456,Z1456⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3524,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩,⟨⟨Z1018,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1018,Z1018⟩,⟨Z1606,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z1606,Z1606⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [22,26] [32] 0 1 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1188,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1188,Z1188⟩,⟨Z1885,(zp false [20,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2866 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1383,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1383,Z1383⟩,⟨Z2201,(zp false [3,17,33] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u56 Z3284 56),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z906,(zp true [11,35,47] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1489,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u90 90) u102 102),Z1489,Z1489⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3603,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3603,Z3603⟩⟩,⟨⟨Z1034,(zp true [14,31,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u16 Z1631 16),(zp true [31,41,47] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2664,(zp false [17,23,30] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u56 Z1208 56),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1966 u6 6),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1404,(zp true [22,28,35] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3382,(zp false [23,53,54] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z970,(zp true [14,19,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1530,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1530,Z1530⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3656,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1090 u81 81) u86 86),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.2.2.1.1,(zp false [17,27,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [14,38] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1154,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1154,Z1154⟩,⟨bk43.1.1.2.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R Z2836 u120 120),(zp false [17,33,51] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [31,47] [32] 0 1 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R Z1306 u81 81),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u102 102),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2050,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2050,Z2050⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [20,33,51] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z724,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z724,Z724⟩,⟨Z1429,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1429,Z1429⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3489,(zp false [24,30,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1000,(zp true [14,22,28] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u63 Z1587 63),(zp true [28,31,47] [] 0 0 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3733,(zp false [33,54,63] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1176,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1176,Z1176⟩,⟨Z1858,(zp false [18,27] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2853 56),(zp false [18,20,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z479,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z479,Z479⟩,⟨Z1323,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1323,Z1323⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,6,17] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u63 (R Z3236 u47 47) 63),(zp false [23,24,63] [] 0 0 (by decide)),(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(zp true [11,28,41] [] 0 0 (by decide)),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,51,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3547,(zp false [27,30,57] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨Z1022,(zp true [14,26,41] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1615,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1615,Z1615⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 52 1 (by decide))⟩⟩,⟨⟨⟨Z177,(zp true [22,47] [32] 0 1 (by decide)),Z177,Z177⟩,⟨Z1192,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1192,Z1192⟩,⟨Z1889,(zp false [20,53] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,19,31] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1388,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1388,Z1388⟩,⟨(R Z2206 u110 110),(zp false [3,17,63] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3322,(zp false [23,30,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1506,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1506,Z1506⟩,⟨(R Z2456 u47 47),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3613,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1038,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1038,Z1038⟩,⟨Z1638,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1638,Z1638⟩,⟨(R Z2677 u120 120),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(zp true [26,31] [32] 0 1 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u56 Z1216 56),(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2006,(zp false [27,30] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,27,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z607,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z607,Z607⟩,⟨Z1410,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3403,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3403,Z3403⟩⟩,⟨⟨(R Z983 u81 81),(zp true [14,19,41] [] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1545 u14 14) u62 62),(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3677,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3677,Z3677⟩⟩,⟨⟨Z1096,(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1159,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1159,Z1159⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u56 Z2841 56),(zp false [17,39,54] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1311,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),Z1311,Z1311⟩,⟨(R u56 Z2055 56),(zp false [30,51] [40] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z3185 126),(zp false [20,39,54] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z750 u47 47),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1433,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1433,Z1433⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3496,(zp false [24,53,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1004,(zp true [14,22,47] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R u63 Z1591 63),(zp true [28,35,41] [] 0 0 (by decide)),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3758,(zp false [39,53,54] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),Z161,Z161⟩,⟨Z1180,(zp true [19,31,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1866,(zp false [20,24] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R u56 Z2857 56),(zp false [18,23,51] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1327,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,6,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u63 Z3270 63),(zp false [23,27,57] [] 0 0 (by decide)),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1467,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,17,27] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3574,(zp false [27,51,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z1026,(zp true [14,28,35] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨(R Z1622 u127 127),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [25,31] [16] 0 0 (by decide)) u90 90),Z187,Z187⟩,⟨Z1196,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),Z1196,Z1196⟩,⟨bk45.1.1.2.2.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2956,(zp false [20,23,30] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,19,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1392,(zp true [22,26,31] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3337,(zp false [23,39,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨Z936,(zp true [11,41,47] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z1513 u94 94),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3620,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩,⟨⟨Z1044,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1044,Z1044⟩,⟨Z1647,(zp true [35,38,47] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨Z2681,(zp false [17,24,27] [] 0 0 (by decide)),Z2681,Z2681⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z343,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z343,Z343⟩,⟨(R u72 Z1233 72),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2020 u47 47),(zp false [27,54] [46] 0 1 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z3067,(zp false [20,27,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z615,(zp true [11,22,28] [] 0 0 (by decide)),Z615,Z615⟩,⟨Z1415,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1415,Z1415⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3432,(zp false [24,27,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1575,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1575,Z1575⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [9,23,24] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3684,(zp false [30,33,51] [] 0 0 (by decide)),Z3684,Z3684⟩⟩,⟨⟨Z1102,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),Z1102,Z1102⟩,⟨Z1742,(zp false [3,27] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
