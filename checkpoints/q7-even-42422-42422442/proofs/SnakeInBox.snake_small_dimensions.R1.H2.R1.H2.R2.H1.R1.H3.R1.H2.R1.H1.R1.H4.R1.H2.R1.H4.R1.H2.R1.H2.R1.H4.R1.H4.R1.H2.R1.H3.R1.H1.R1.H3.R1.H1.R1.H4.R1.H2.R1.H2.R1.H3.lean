import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s18249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024264971190296) (lf 57349) (lf 57349)) (node (lf 12819161231) (lf 1044923083876270092) (lf 12819161231) (lf 12819161231)) (lf 7852630117) (lf 3514795)) (node (node (lf 2885787659) (lf 774706001218994206) (lf 2885787659) (lf 2885787659)) (node (lf 1663171) (lf 855787293226024980) (lf 1663171) (lf 1663171)) (lf 16980484325) (lf 131954482479128)) (node (node (lf 10403094675) (lf 1144008871808286764) (lf 10403094675) (lf 10403094675)) (node (lf 12396716473473078722576) (lf 1098981674178215972) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1908953) (lf 1080973874818842696)) (node (node (lf 88253503491431971867082756) (lf 116009215295500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614427) (lf 134156257230956) (lf 614427) (lf 614427)) (lf 3359007) (lf 1008885487811117072))) (node (node (node (lf 1335443) (lf 1134993975837704220) (lf 1335443) (lf 1335443)) (node (lf 1369155862660448272) (lf 8707628891700623392780) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 7047274535) (lf 3506545)) (node (node (lf 95117487743109) (lf 900806791725006878) (lf 95117487743109) (lf 95117487743109)) (node (lf 57729259970569) (lf 765703206855852070) (lf 57729259970569) (lf 57729259970569)) (lf 140203773452495) (lf 123156241842204)) (node (node (lf 204823) (lf 113254932627508) (lf 204823) (lf 204823)) (node (lf 132506252353681) (lf 8560081977201117233194) (lf 132506252353681) (lf 132506252353681)) (lf 1711436585663037532) (lf 1144052856904466556)) (node (node (lf 26940786647049) (lf 1540179) (lf 26940786647049) (lf 26940786647049)) (lf 8389369941) (lf 3162411) (lf 131948911755288))) (node (node (node (lf 10000375941) (lf 1080958476085461020) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 1098981672567603212) (lf 64324987412501) (lf 64324987412501)) (lf 108807456308923179341512744) (lf 3441023)) (node (node (lf 113810124972175) (lf 94561490010152) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906513093) (lf 1098975076840013872) (lf 15906513093) (lf 15906513093)) (lf 13577312605488242360368) (lf 1144021518340046878)) (node (node (lf 10671579275) (lf 1144030862041055284) (lf 10671579275) (lf 10671579275)) (node (lf 729159) (lf 846774598292095024) (lf 729159) (lf 729159)) (lf 140204578824383) (lf 954842291477118992)) (node (node (lf 59926672416805) (lf 6125057697579801018376) (lf 59926672416805) (lf 59926672416805)) (lf 1826975) (lf 3506491) (lf 116553870016536))) (node (node (node (lf 1122313) (lf 1080977167783411740) (lf 1122313) (lf 1122313)) (node (lf 2089151) (lf 855771900063236116) (lf 2089151) (lf 2089151)) (lf 16040943819) (lf 10938974232)) (node (node (lf 10035389090457605750796) (lf 139646432919592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131405666967695) (lf 16375873652) (lf 131405666967695) (lf 131405666967695)) (lf 16980549875) (lf 131954482479156)) (node (node (lf 8191210140627843104910) (lf 1008922871206674490) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6510288981) (lf 1098981675117740082) (lf 6510288981) (lf 6510288981)) (lf 3293453) (lf 774698304234946576)) (node (node (lf 8707655931444491223180) (lf 104462731952136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1925349) (lf 3211601) (lf 116553870114840)))) (node (node (node (node (lf 1106053) (lf 1144030862041055256) (lf 1106053) (lf 1106053)) (node (lf 1071961176731369638) (lf 6272631652368769122316) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 6778560549) (lf 3228009)) (node (node (lf 13624254603) (lf 8264916051025648255006) (lf 13624254603) (lf 13624254603)) (node (lf 14295834821) (lf 129752305074196) (lf 14295834821) (lf 14295834821)) (lf 9298240007368016167084) (lf 107212987154460)) (node (node (lf 15944596496389) (lf 9298086849239174463532) (lf 15944596496389) (lf 15944596496389)) (node (lf 14027448465) (lf 129753378816036) (lf 14027448465) (lf 14027448465)) (lf 8389615675) (lf 1008919579315667022)) (node (node (lf 125355869642914) (lf 122606956314666) (lf 125355869642914) (lf 125355869642914)) (lf 2056413) (lf 3490079) (lf 8265096187314162008080))) (node (node (node (lf 1409359877) (lf 3892641820) (lf 1409359877) (lf 1409359877)) (node (lf 1974449) (lf 7231916387398939181068) (lf 1974449) (lf 1974449)) (lf 16040927463) (lf 3187075)) (node (node (lf 774698310208405636) (lf 1080950779504181278) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 128107132035269) (lf 103365502828586) (lf 128107132035269) (lf 128107132035269)) (lf 1974385) (lf 138551552344092)) (node (node (lf 86871553228934) (lf 138546787074100) (lf 86871553228934) (lf 86871553228934)) (node (lf 1728707) (lf 846774597889441834) (lf 1728707) (lf 1728707)) (lf 139104664527037) (lf 79168729710608)) (node (node (lf 1400875) (lf 720652915320127496) (lf 1400875) (lf 1400875)) (lf 1843421) (lf 3326251) (lf 774706000279355416))) (node (node (node (lf 13221666949) (lf 109955995041820) (lf 13221666949) (lf 13221666949)) (node (lf 1396180759832051734) (lf 129751768203276) (lf 1396180759832051734) (lf 1396180759832051734)) (lf 132506789388489) (lf 89619861536784)) (node (node (lf 13892837519) (lf 1008900880973791272) (lf 13892837519) (lf 13892837519)) (node (lf 15906611341) (lf 1062947379332612146) (lf 15906611341) (lf 15906611341)) (lf 132507057856721) (lf 10939220008)) (node (node (lf 1279072873654468628) (lf 1135039055815114804) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 778311) (lf 882808892869345328) (lf 778311) (lf 778311)) (lf 1148553160883421374) (lf 711647909451644944)) (node (node (lf 103915460059301) (lf 8560036922513145774088) (lf 103915460059301) (lf 103915460059301)) (lf 1585320401457348696) (lf 3195205) (lf 94561490010136))) (node (node (node (lf 40134926082057) (lf 1080987063388209180) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819341489) (lf 846766899831537684) (lf 12819341489) (lf 12819341489)) (lf 1941613) (lf 13086556184)) (node (node (lf 114908697059465) (lf 1135030259721961512) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781650092016033906830) (lf 6494019616045590200356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980549845) (lf 139651063988276)) (node (node (lf 15100813471) (lf 1080987063388209210) (lf 15100813471) (lf 15100813471)) (node (lf 6510288921) (lf 1044939579771912254) (lf 6510288921) (lf 6510288921)) (lf 3375377) (lf 8264916043329066860560)) (node (node (lf 11879669927) (lf 6493920523659648335884) (lf 11879669927) (lf 11879669927)) (lf 1925351) (lf 3490133) (lf 139646432870424)))) (node (node (node (node (lf 1597573) (lf 1144052852273938456) (lf 1597573) (lf 1597573)) (node (lf 26941055115281) (lf 90169349013516) (lf 26941055115281) (lf 26941055115281)) (lf 15638241445) (lf 3195245)) (node (node (lf 1155085) (lf 86865311334430) (lf 1155085) (lf 1155085)) (node (lf 15369674949) (lf 801730904363253796) (lf 15369674949) (lf 15369674949)) (lf 16175194347) (lf 10939170844)) (node (node (lf 46732801187861) (lf 9298113870836938735660) (lf 46732801187861) (lf 46732801187861)) (node (lf 132505178595473) (lf 846773498109362214) (lf 132505178595473) (lf 132505178595473)) (lf 16980599019) (lf 1008922877850550356)) (node (node (lf 10847144904496058220550) (lf 129757338665068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1728667) (lf 3227941) (lf 86863432089624))) (node (node (node (lf 4630618117) (lf 138546786926620) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 96766418878476) (lf 1466419) (lf 1466419)) (lf 16040911047) (lf 3416479)) (node (node (lf 43432789794823) (lf 9298086841542593069086) (lf 43432789794823) (lf 43432789794823)) (node (lf 128107132035209) (lf 1062942981286101034) (lf 128107132035209) (lf 128107132035209)) (lf 62129856913489) (lf 107212987383838)) (node (node (lf 10330573011789929414664) (lf 1080973869248479284) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 64327135043605) (lf 12617859114) (lf 64327135043605) (lf 64327135043605)) (lf 1139548161054572732) (lf 1080943082922508304)) (node (node (lf 1417261) (lf 846753704886501384) (lf 1417261) (lf 1417261)) (lf 2072797) (lf 3309873) (lf 954849988058529816))) (node (node (node (lf 2617368583) (lf 131948911951900) (lf 2617368583) (lf 2617368583)) (node (lf 16980091053) (lf 801728704132038670) (lf 16980091053) (lf 16980091053)) (lf 7449976939) (lf 89619861766160)) (node (node (lf 26939175854093) (lf 116553870114856) (lf 26939175854093) (lf 26939175854093)) (node (lf 1062970471896088716) (lf 1540256) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1085497268139327664) (lf 10939220020)) (node (node (lf 1302559) (lf 954873077803057210) (lf 1302559) (lf 1302559)) (node (lf 103367511432038938879508502) (lf 12617908272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3350935) (lf 7822131135164449013776)) (node (node (lf 130304812884139) (lf 8707628889501600137224) (lf 130304812884139) (lf 130304812884139)) (lf 1013431976714764496) (lf 3342661) (lf 954857684640038936))) (node (node (node (lf 79791760605869320014209028) (lf 1144046255204073500) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1548465) (lf 93468420816916) (lf 1548465) (lf 1548465)) (lf 16980484331) (lf 13086703640)) (node (node (lf 114910844559501) (lf 1008900880973856812) (lf 114910844559501) (lf 114910844559501)) (node (lf 44535523123217) (lf 846773497975144484) (lf 44535523123217) (lf 44535523123217)) (lf 1040503) (lf 116559171977274)) (node (node (lf 319523) (lf 1144046255204073530) (lf 319523) (lf 319523)) (node (lf 1777877) (lf 13960183888) (lf 1777877) (lf 1777877)) (lf 3408153) (lf 79168729939984)) (node (node (lf 11879637135) (lf 738678309214519308) (lf 11879637135) (lf 11879637135)) (lf 1925315) (lf 3391835) (lf 123151745237016)))) (node (node (node (node (lf 1597575) (lf 86865311154204) (lf 1597575) (lf 1597575)) (node (lf 1369121227708629008) (lf 6494019602851450667020) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 16443547845) (lf 3285391)) (node (node (lf 9887652997286160605194) (lf 1008893184392462366) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8486430125394151096454) (lf 1062939682751217700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114734831) (lf 109964249595932)) (node (node (lf 116558232961156) (lf 9298239971626505338924) (lf 116558232961156) (lf 116558232961156)) (node (lf 15101206673) (lf 104464745218086) (lf 15101206673) (lf 15101206673)) (lf 2072701) (lf 1135030264486920288)) (node (node (lf 57727112241189) (lf 14966620196) (lf 57727112241189) (lf 57727112241189)) (lf 9224371956932425629850) (lf 3211559) (lf 3892543512))) (node (node (node (lf 9463472261) (lf 900814488306286620) (lf 9463472261) (lf 9463472261)) (node (lf 133052920774802) (lf 855787292689154060) (lf 133052920774802) (lf 133052920774802)) (lf 1908841) (lf 3539325)) (node (node (lf 9731956875) (lf 9371954882630858309662) (lf 9731956875) (lf 9731956875)) (node (lf 1695947) (lf 855780696961564720) (lf 1695947) (lf 1695947)) (lf 62129722695729) (lf 1008913529518686238)) (node (node (lf 2080612379) (lf 1135020364117164084) (lf 2080612379) (lf 2080612379)) (node (lf 9003002018649834406036) (lf 8707908131370195288106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902398014) (lf 79167521783824)) (node (node (lf 24741897609229) (lf 738678308946083848) (lf 24741897609229) (lf 24741897609229)) (lf 778271) (lf 3424567) (lf 1144001175226662936))) (node (node (node (lf 11208302727) (lf 123151745237020) (lf 11208302727) (lf 11208302727)) (node (lf 8523341883) (lf 765699907515662356) (lf 8523341883) (lf 8523341883)) (lf 16846266603) (lf 1008913528579162128)) (node (node (lf 44531361882121) (lf 113254932627496) (lf 44531361882121) (lf 44531361882121)) (node (lf 100949364644900102929465414) (lf 1071984265401319528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9224480056519836713138) (lf 116559171977268)) (node (node (lf 10551960982613777367054) (lf 954876376337989690) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2023623) (lf 9003074054247129382960) (lf 2023623) (lf 2023623)) (lf 3326217) (lf 79168327188496)) (node (node (lf 103915460010125) (lf 846774595607740424) (lf 103915460010125) (lf 103915460010125)) (lf 843877) (lf 3359055) (lf 1144008871808172056))) (node (node (node (lf 109960357789828) (lf 86865311236126) (lf 109960357789828) (lf 109960357789828)) (node (lf 104466222547104) (lf 96766955749396) (lf 104466222547104) (lf 104466222547104)) (lf 132507057823917) (lf 116561319460888)) (node (node (lf 7674638256168252850316) (lf 927836086473277484) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62128917192777) (lf 846774597486788644) (lf 62128917192777) (lf 62128917192777)) (lf 17114783987) (lf 131952334995514)) (node (node (lf 1400995) (lf 9298167936022699835476) (lf 1400995) (lf 1400995)) (node (lf 761931) (lf 15973449838) (lf 761931) (lf 761931)) (lf 3391773) (lf 1134986279256490000)) (node (node (lf 16040419495) (lf 801728703997820940) (lf 16040419495) (lf 16040419495)) (lf 1876069) (lf 3408225) (lf 927851479636181016))))) (node (node (node (node (node (lf 90117) (lf 1080977167783411736) (lf 90117) (lf 90117)) (node (lf 16040583335) (lf 1062937482385784844) (lf 16040583335) (lf 16040583335)) (lf 7315693637) (lf 3539297)) (node (node (lf 2885804043) (lf 7379472335485979164702) (lf 2885804043) (lf 2885804043)) (node (lf 11953940559313576148996) (lf 1062952876085444628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104127590573) (lf 138551552344088)) (node (node (lf 12013707411) (lf 8855337969871575646252) (lf 12013707411) (lf 12013707411)) (node (lf 14027448521) (lf 12617809956) (lf 14027448521) (lf 14027448521)) (lf 135256306680024) (lf 1135017070347386952)) (node (node (lf 88255274378863047984037892) (lf 122606285062156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1007643) (lf 3408159) (lf 1134986279256539152))) (node (node (node (lf 1597587) (lf 1144001175226662940) (lf 1597587) (lf 1597587)) (node (lf 11216124826914660876304) (lf 9002776796880513089548) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7449927719) (lf 3277173)) (node (node (lf 9731940485) (lf 927828389891883038) (lf 9731940485) (lf 9731940485)) (node (lf 57729796874249) (lf 11141382182) (lf 57729796874249) (lf 57729796874249)) (lf 17114718439) (lf 123158389325852)) (node (node (lf 253975) (lf 116553870164020) (lf 253975) (lf 253975)) (node (lf 8855446076609906933904) (lf 8707655929791062081578) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 139105067245805) (lf 79166716444688)) (node (node (lf 57727649128485) (lf 1728700) (lf 57727649128485) (lf 57727649128485)) (lf 6241820701) (lf 3195179) (lf 138546786828312))) (node (node (node (lf 11074117765) (lf 1135001672419213340) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 12617613324) (lf 64324987297813) (lf 64324987297813)) (lf 16175145191) (lf 3473791)) (node (node (lf 13892722831) (lf 94561892663336) (lf 13892722831) (lf 13892722831)) (node (lf 14027366541) (lf 11812470832) (lf 14027366541) (lf 14027366541)) (lf 132507192107241) (lf 94568939094056)) (node (node (lf 86871821664394) (lf 1080987063388209204) (lf 86871821664394) (lf 86871821664394)) (node (lf 974937) (lf 8707664940288851722288) (lf 974937) (lf 974937)) (lf 1148555360443678942) (lf 1080943082922541072)) (node (node (lf 59926672416781) (lf 6493992579054663139336) (lf 59926672416781) (lf 59926672416781)) (lf 1843297) (lf 3350935) (lf 123151745089560))) (node (node (node (lf 22541666230281) (lf 1008922871206674460) (lf 22541666230281) (lf 22541666230281)) (node (lf 17114325151) (lf 1062937482922655764) (lf 17114325151) (lf 17114325151)) (lf 16040943787) (lf 13086457880)) (node (node (lf 10035389090457605750792) (lf 954873077803057192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781650092566125297862) (lf 6494001601647080685604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662549) (lf 138549404860468)) (node (node (lf 8191210140627843072142) (lf 1080980466318344250) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5973385289) (lf 12617924658) (lf 5973385289) (lf 5973385289)) (lf 3326221) (lf 774698304637599760)) (node (node (lf 8707709976289488486540) (lf 114358336749576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1990885) (lf 3375445) (lf 123151745187864)))) (node (node (node (node (lf 1138821) (lf 1144037459110920216) (lf 1138821) (lf 1138821)) (node (lf 1071961176731369614) (lf 6493992581253686394892) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 15906709733) (lf 3309929)) (node (node (lf 11476787339) (lf 8855211861385427648542) (lf 11476787339) (lf 11476787339)) (node (lf 15369576645) (lf 747687708834709540) (lf 15369576645) (lf 15369576645)) (lf 1957999) (lf 10939072540)) (node (node (lf 29139004497941) (lf 9371873825534146887724) (lf 29139004497941) (lf 29139004497941)) (node (lf 123709085573321) (lf 134151425392676) (lf 123709085573321) (lf 123709085573321)) (lf 8523833403) (lf 1135020366734786638)) (node (node (lf 1026915284114751620) (lf 116010289201200) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1810587) (lf 3522847) (lf 9298113855443775946768))) (node (node (node (lf 2483101701) (lf 109955994943516) (lf 2483101701) (lf 2483101701)) (node (lf 11879686289) (lf 8560081960708442816524) (lf 11879686289) (lf 11879686289)) (lf 16577798375) (lf 3219847)) (node (node (lf 1171471) (lf 1134993975837933598) (lf 1171471) (lf 1171471)) (node (lf 114912455598217) (lf 855777398426681386) (lf 114912455598217) (lf 114912455598217)) (lf 62129856946281) (lf 139651063988252)) (node (node (lf 1261021641035644936) (lf 139646432919604) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1990867) (lf 8707664936990316838954) (lf 1990867) (lf 1990867)) (lf 139104127525053) (lf 900799095143333904)) (node (node (lf 10994736873683535806474) (lf 6124949611188743929864) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 16980386013) (lf 3178801) (lf 86864908501016))) (node (node (node (lf 13221798021) (lf 113254932578332) (lf 13221798021) (lf 13221798021)) (node (lf 34638576115755) (lf 134149814779916) (lf 34638576115755) (lf 34638576115755)) (lf 15638241481) (lf 107212047581200)) (node (node (lf 7600770206283894702214) (lf 1135001672419213352) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062970472298791108) (lf 11946688562) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1085498367919587504) (lf 109964249595944)) (node (node (lf 1279072873654468620) (lf 1144046255204073524) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 974919) (lf 936852088397889584) (lf 974919) (lf 974919)) (lf 3187075) (lf 711647909854298128)) (node (node (lf 95119232770189) (lf 91268592222216) (lf 95119232770189) (lf 95119232770189)) (lf 1585320401457348688) (lf 3227973) (lf 94561892663320))) (node (node (node (lf 79791760533807327459983364) (lf 1135030259721961500) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819341473) (lf 90169885884436) (lf 12819341473) (lf 12819341473)) (lf 68727060930605) (lf 10939170840)) (node (node (lf 88520417976457) (lf 1144037459110920232) (lf 88520417976457) (lf 88520417976457)) (node (lf 1712209) (lf 846770199440212004) (lf 1712209) (lf 1712209)) (lf 16443547861) (lf 109964249595962)) (node (node (lf 15100813457) (lf 1135030259721961530) (lf 15100813457) (lf 15100813457)) (node (lf 5973286937) (lf 12752224318) (lf 5973286937) (lf 5973286937)) (lf 3408145) (lf 8855211853688846254096)) (node (node (lf 12819243179) (lf 846758103201513484) (lf 12819243179) (lf 12819243179)) (lf 1990887) (lf 3539285) (lf 109955995090968)))) (node (node (node (node (lf 1138823) (lf 86864103194652) (lf 1138823) (lf 1138823)) (node (lf 62125695672361) (lf 6272640659568023879692) (lf 62125695672361) (lf 62125695672361)) (lf 16443613413) (lf 3244397)) (node (node (lf 24740957921293) (lf 900806791724957726) (lf 24740957921293) (lf 24740957921293)) (node (lf 8412670170696942895236) (lf 103365100175396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735783) (lf 13086654492)) (node (node (lf 10000416900) (lf 9371900847131911159852) (lf 10000416900) (lf 10000416900)) (node (lf 15101206729) (lf 8560081975002093977638) (lf 15101206729) (lf 15101206729)) (lf 17114816755) (lf 1080980471888609364)) (node (node (lf 126455045701766) (lf 1826976) (lf 126455045701766) (lf 126455045701766)) (lf 2056395) (lf 3309861) (lf 2684583960))) (node (node (node (lf 2483200005) (lf 139646432772124) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 846774595876175884) (lf 3959857203) (lf 3959857203)) (lf 16040911015) (lf 3441021)) (node (node (lf 9961376916589078724614) (lf 8265096195010743402526) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8560262142083443769540) (lf 1098971778305130538) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856913457) (lf 900827138461597726)) (node (node (lf 1261056275853262856) (lf 1135017065582231604) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 102762974726248130400632852) (lf 104465013653546) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1139548160517701820) (lf 1134986279256260624)) (node (node (lf 26941055131685) (lf 8559919828922833928200) (lf 26941055131685) (lf 26941055131685)) (lf 794719) (lf 3326257) (lf 1008893184392282136))) (node (node (node (lf 4765048839) (lf 138546787024924) (lf 4765048839) (lf 4765048839)) (node (lf 16912982188) (lf 12617629710) (lf 16912982188) (lf 16912982188)) (lf 7315742763) (lf 107212047810576)) (node (node (lf 26939175854089) (lf 123151745187880) (lf 26939175854089) (lf 26939175854089)) (node (lf 1695823) (lf 1062953976402378814) (lf 1695823) (lf 1695823)) (lf 7852679219) (lf 13086703668)) (node (node (lf 10551960965571011592206) (lf 1080973869248479290) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1777863) (lf 104465416306736) (lf 1777863) (lf 1777863)) (lf 3211529) (lf 8855148803294062952464)) (node (node (lf 130303739125901) (lf 846773496096096264) (lf 130303739125901) (lf 130303739125901)) (lf 8302034753247350751392) (lf 3375433) (lf 1008900880973791256))) (node (node (node (lf 79174032212100) (lf 1144052852273938460) (lf 79174032212100) (lf 79174032212100)) (node (lf 1548449) (lf 846773496901402644) (lf 1548449) (lf 1548449)) (lf 139104127639725) (lf 109964249595928)) (node (node (lf 114909770817673) (lf 1080958476085526572) (lf 114909770817673) (lf 114909770817673)) (node (lf 62128917192783) (lf 8560081973902582349860) (lf 62128917192783) (lf 62128917192783)) (lf 2023667) (lf 116561319460922)) (node (node (lf 352291) (lf 1144052852273938490) (lf 352291) (lf 352291)) (node (lf 15101272265) (lf 15570796648) (lf 15101272265) (lf 15101272265)) (lf 3424537) (lf 954842291477315600)) (node (node (lf 16040468647) (lf 747685508469276684) (lf 16040468647) (lf 16040468647)) (lf 1990851) (lf 3490139) (lf 131948912001048)))) (node (node (node (node (lf 1204363) (lf 954849988058529820) (lf 1204363) (lf 1204363)) (node (lf 1369155862660481064) (lf 846770197829599244) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 16443547813) (lf 3375473)) (node (node (lf 9887652997285959254020) (lf 1080950779504132126) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1646665) (lf 1071946882005975076) (lf 1646665) (lf 1646665)) (lf 16175194319) (lf 113262784528412)) (node (node (lf 14228299908) (lf 9372026947921477763116) (lf 14228299908) (lf 14228299908)) (node (lf 16174948497) (lf 6567833617236861780010) (lf 16174948497) (lf 16174948497)) (lf 1711436586065756268) (lf 1144037463741677664)) (node (node (lf 26940786663433) (lf 14161362986) (lf 26940786663433) (lf 26940786663433)) (lf 6510321749) (lf 3227943) (lf 113254932381720))) (node (node (node (lf 10000343173) (lf 927836086473162780) (lf 10000343173) (lf 10000343173)) (node (lf 133052920774802) (lf 882808890453426188) (lf 133052920774802) (lf 133052920774802)) (lf 62129453998121) (lf 3359103)) (node (node (lf 87420906365063) (lf 9298239963929923944478) (lf 87420906365063) (lf 87420906365063)) (node (lf 1663115) (lf 1044931881311469616) (lf 1663115) (lf 1663115)) (lf 62129722499121) (lf 1080971123556745246)) (node (node (lf 3959660571) (lf 1008922871206674484) (lf 3959660571) (lf 3959660571)) (node (lf 9002984002601856041108) (lf 9003074050948594499626) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884494345342271550) (lf 774698303697944592)) (node (node (lf 59926403964965) (lf 765699906710355976) (lf 59926403964965) (lf 59926403964965)) (lf 1843423) (lf 3522871) (lf 94560953106456))) (node (node (node (lf 11208351879) (lf 131948912001052) (lf 11208351879) (lf 11208351879)) (node (lf 69823216705567) (lf 792721505279934484) (lf 69823216705567) (lf 69823216705567)) (lf 15906726091) (lf 1080971122617221136)) (node (node (lf 44533509398541) (lf 123151745237032) (lf 44533509398541) (lf 44533509398541)) (node (lf 100948774286038799349235726) (lf 15570567272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007157) (lf 116553870237748)) (node (node (lf 86441664369572064459407374) (lf 1080977167783411770) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630359) (lf 129754184122416) (lf 1630359) (lf 1630359)) (lf 3178765) (lf 954842291477217296)) (node (node (lf 130304812884133) (lf 97865662087176) (lf 130304812884133) (lf 130304812884133)) (lf 876645) (lf 3440975) (lf 3892740120))) (node (node (node (lf 109960827576454) (lf 1008893184392364062) (lf 109960827576454) (lf 109960827576454)) (node (lf 565315) (lf 846774596413046804) (lf 565315) (lf 565315)) (lf 16980517101) (lf 123156241842200)) (node (node (lf 7674638256168252850312) (lf 954857684640153644) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 53331750363153) (lf 97867541135396) (lf 53331750363153) (lf 53331750363153)) (lf 17114783975) (lf 131954482479162)) (node (node (lf 1466531) (lf 9371954912317672259668) (lf 1466531) (lf 1466531)) (node (lf 1007709) (lf 16376103028) (lf 1007709) (lf 1007709)) (lf 3440925) (lf 1143993478645448720)) (node (node (lf 12819193999) (lf 103364831576076) (lf 12819193999) (lf 12819193999)) (lf 7315726437) (lf 3440993) (lf 954873077803057176))))) (node (node (node (node (node (lf 90119) (lf 1135020364117164056) (lf 90119) (lf 90119)) (node (lf 16040386703) (lf 1098966279404814348) (lf 16040386703) (lf 16040386703)) (lf 7315693605) (lf 3178857)) (node (node (lf 10403029131) (lf 7600833264370896437278) (lf 10403029131) (lf 10403029131)) (node (lf 97926681115941660810297348) (lf 1098981673104474132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676909) (lf 139651063988248)) (node (node (lf 1220629) (lf 9298059827641410191404) (lf 1220629) (lf 1220629)) (node (lf 15101206735) (lf 104464611000356) (lf 15101206735) (lf 15101206735)) (lf 2056315) (lf 1144024269602144328)) (node (node (lf 125905692565637) (lf 116009483894820) (lf 125905692565637) (lf 125905692565637)) (lf 104576584825608356753915930) (lf 3440927) (lf 1143993478645497872))) (node (node (node (lf 7158066364012550996100) (lf 94560953106460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450157) (lf 93467883945996) (lf 1450157) (lf 1450157)) (lf 7986798631) (lf 3252619)) (node (node (lf 11611021453) (lf 954849988058759198) (lf 11611021453) (lf 11611021453)) (node (lf 99135754527527676485877768) (lf 792727003643379754) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17114718415) (lf 131954482479132)) (node (node (lf 10671546515) (lf 123151745237044) (lf 10671546515) (lf 10671546515)) (node (lf 696403) (lf 9002803834970951778346) (lf 696403) (lf 696403)) (lf 139105067245757) (lf 711647907975200784)) (node (node (lf 57727112224777) (lf 1540191) (lf 57727112224777) (lf 57727112224777)) (lf 8389369885) (lf 3244331) (lf 139646432673816))) (node (node (node (lf 13221601413) (lf 1144008871808172060) (lf 13221601413) (lf 13221601413)) (node (lf 4228276263) (lf 104463000387596) (lf 4228276263) (lf 4228276263)) (lf 15638257865) (lf 3506559)) (node (node (lf 10671480971) (lf 900814488306286632) (lf 10671480971) (lf 10671480971)) (node (lf 15906513037) (lf 103366039699506) (lf 15906513037) (lf 15906513037)) (lf 132507192107217) (lf 107213926793256)) (node (node (lf 1279038238836817932) (lf 1135030259721961524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 729111) (lf 97868346441776) (lf 729111) (lf 729111)) (lf 1148555360443547838) (lf 1134986279256293392)) (node (node (lf 59926403915789) (lf 8560027915313891016712) (lf 59926403915789) (lf 59926403915789)) (lf 12986944728738600517712) (lf 3547567) (lf 131948911853592))) (node (node (node (lf 40133852274697) (lf 1135023662652096540) (lf 40133852274697) (lf 40133852274697)) (node (lf 17114325151) (lf 1071944682177413140) (lf 17114325151) (lf 17114325151)) (lf 16846250155) (lf 89620801110040)) (node (node (lf 79724190736521) (lf 1080977167783411752) (lf 79724190736521) (lf 79724190736521)) (node (lf 8191291231262545068174) (lf 846768000416923684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576213) (lf 138551552344116)) (node (node (lf 8191210140077751713934) (lf 1135023662652096570) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5973385241) (lf 104465550524466) (lf 5973385241) (lf 5973385241)) (lf 3162383) (lf 7600833256674315042832)) (node (node (lf 8707709974640019669132) (lf 720657313635139596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1876163) (lf 3391829) (lf 131948911951896)))) (node (node (node (node (lf 1204357) (lf 1135039055815114776) (lf 1204357) (lf 1204357)) (node (lf 1071961176731336846) (lf 846766899294666764) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 16443580645) (lf 3342697)) (node (node (lf 11476885643) (lf 9297933719155262193694) (lf 11476885643) (lf 11476885643)) (node (lf 13490495621) (lf 765702107344224292) (lf 13490495621) (lf 13490495621)) (lf 69826572574799) (lf 13086556188)) (node (node (lf 46731190542357) (lf 8265096202707324796972) (lf 46731190542357) (lf 46731190542357)) (node (lf 132505178595529) (lf 6494019617145101828134) (lf 132505178595529) (lf 132505178595529)) (lf 17114833147) (lf 1135020368882270286)) (node (node (lf 125355399856260) (lf 122607358967856) (lf 125355399856260) (lf 125355399856260)) (lf 2056415) (lf 3178789) (lf 9371900831738748370960))) (node (node (node (lf 4630585349) (lf 123151745089564) (lf 4630585349) (lf 4630585349)) (node (lf 16174686381) (lf 8707655913298387664908) (lf 16174686381) (lf 16174686381)) (lf 15638257863) (lf 3375485)) (node (node (lf 43432789811215) (lf 1144001175226892318) (lf 43432789811215) (lf 43432789811215)) (node (lf 128107668906181) (lf 882798996190953514) (lf 128107668906181) (lf 128107668906181)) (lf 62129856946257) (lf 89620801290270)) (node (node (lf 10330573011789929414664) (lf 954873077803057204) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1728659) (lf 97867943788586) (lf 1728659) (lf 1728659)) (lf 1139548161054703836) (lf 927820693310210064)) (node (node (lf 11611234443) (lf 6272523563778688778248) (lf 11611234443) (lf 11611234443)) (lf 1810645) (lf 3211569) (lf 86865311154200))) (node (node (node (lf 1006706695) (lf 116553870114844) (lf 1006706695) (lf 1006706695)) (node (lf 11585104751532957909018) (lf 720657313769357326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16175145161) (lf 107212047613968)) (node (node (lf 1187857) (lf 1144008871808172072) (lf 1187857) (lf 1187857)) (node (lf 990906280788394124) (lf 107764757299268) (lf 990906280788394124) (lf 990906280788394124)) (lf 1085498367919390896) (lf 116561319460904)) (node (node (lf 10478164980977407000588) (lf 1144052852273938484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581655) (lf 1062952877964492848) (lf 581655) (lf 581655)) (lf 3227907) (lf 7379409277394614468624)) (node (node (lf 130303739125925) (lf 6494019600652427411464) (lf 130303739125925) (lf 130303739125925)) (lf 1585320401457315920) (lf 3260741) (lf 900814488306286616))) (node (node (node (lf 79791760605864921497911300) (lf 1144037459110920220) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564849) (lf 6494019607249497178132) (lf 1564849) (lf 1564849)) (lf 13429734148749317144620) (lf 13086654488)) (node (node (lf 97316510998665) (lf 94561892728876) (lf 97316510998665) (lf 97316510998665)) (node (lf 53331750412361) (lf 8707628904894762926116) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461525) (lf 113260637044794)) (node (node (lf 123156108132496) (lf 1144037459110920250) (lf 123156108132496) (lf 123156108132496)) (node (lf 15101272277) (lf 1062957276816310340) (lf 15101272277) (lf 15101272277)) (lf 3457297) (lf 9297933711458680799248)) (node (node (lf 11879669903) (lf 8707529812508821061644) (lf 11879669903) (lf 11879669903)) (lf 1892547) (lf 3359063) (lf 113254932627480)))) (node (node (node (node (lf 1204359) (lf 774706000279355420) (lf 1204359) (lf 1204359)) (node (lf 62125695672337) (lf 6494001588452941152268) (lf 62125695672337) (lf 62125695672337)) (lf 15906676933) (lf 3309933)) (node (node (lf 80999653353768227677749252) (lf 927828389891833886) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 5302198343) (lf 855774099891798052) (lf 5302198343) (lf 5302198343)) (lf 16175194343) (lf 10939219996)) (node (node (lf 116558232961156) (lf 9298167914032467279916) (lf 116558232961156) (lf 116558232961156)) (node (lf 16174948553) (lf 855787294433984550) (lf 16174948553) (lf 16174948553)) (lf 17114816747) (lf 1144030866671910996)) (node (node (lf 26940786663461) (lf 116011094540324) (lf 26940786663461) (lf 26940786663461)) (lf 1663131) (lf 3326245) (lf 94560953008152))) (node (node (node (lf 4630683653) (lf 94561490010140) (lf 4630683653) (lf 4630683653)) (node (lf 12013813906) (lf 8707664920497642422284) (lf 12013813906) (lf 12013813906)) (lf 16577781927) (lf 3473789)) (node (node (lf 9961593089371192508422) (lf 9298113863140357341214) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8560262138234951729288) (lf 11409817642) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856716849) (lf 927848736225869854)) (node (node (lf 1261056275853246472) (lf 954876376337989684) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9003002018649834406084) (lf 8707746001783609655338) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1139544861982818492) (lf 1143993478645219344)) (node (node (lf 26941055131661) (lf 6493920521460625080328) (lf 26941055131661) (lf 26941055131661)) (lf 778319) (lf 3359031) (lf 1080950779503951896))) (node (node (node (lf 9597689991) (lf 139646432870428) (lf 9597689991) (lf 9597689991)) (node (lf 1564735) (lf 738678309751390228) (lf 1564735) (lf 1564735)) (lf 7449960491) (lf 89619861815312)) (node (node (lf 44533509398543) (lf 131948911951912) (lf 44533509398543) (lf 44533509398543)) (node (lf 61028331806735) (lf 12751994942) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147) (lf 113262784528436)) (node (node (lf 10551960982613777399830) (lf 1135017065582231610) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2023641) (lf 8707746005082144538672) (lf 2023641) (lf 2023641)) (lf 3227913) (lf 9371657637358869921808)) (node (node (lf 103915728511141) (lf 7010555456314998652936) (lf 103915728511141) (lf 103915728511141)) (lf 1013431976714764448) (lf 3424585) (lf 1080958476085461016))) (node (node (node (lf 900799099506311300) (lf 774706000279437342) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12685025441) (lf 7010555462912068419604) (lf 12685025441) (lf 12685025441)) (lf 139104396091621) (lf 113262784528408)) (node (node (lf 6493974569610265067656) (lf 1135001672419278892) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 53331750412305) (lf 8707655926492527198244) (lf 53331750412305) (lf 53331750412305)) (lf 2089207) (lf 123156241842234)) (node (node (lf 1351843) (lf 9298086864632337252424) (lf 1351843) (lf 1351843)) (node (lf 1843417) (lf 1099008064067895404) (lf 1843417) (lf 1843417)) (lf 3473689) (lf 1008885487811067920)) (node (node (lf 16040468623) (lf 765699906978791436) (lf 16040468623) (lf 16040468623)) (lf 1597603) (lf 3318163) (lf 138546787074072)))) (node (node (node (node (lf 1335435) (lf 1008893184392282140) (lf 1335435) (lf 1335435)) (node (lf 11216124826914660876304) (lf 7231889365801174908940) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15369543845) (lf 3457393)) (node (node (lf 9887652997286160605188) (lf 1134993975837884446) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 57729796874309) (lf 1098968479770247204) (lf 57729796874309) (lf 57729796874309)) (lf 140203773485263) (lf 116559171977244)) (node (node (lf 1237015) (lf 9372080991117006307372) (lf 1237015) (lf 1237015)) (node (lf 132506252353737) (lf 846773498377797674) (lf 132506252353737) (lf 132506252353737)) (lf 1711436586065756252) (lf 1135039060579942512)) (node (node (lf 57727649128487) (lf 116011094638640) (lf 57727649128487) (lf 57727649128487)) (lf 8389402717) (lf 3309863) (lf 116553869918232))) (node (node (node (lf 11074084997) (lf 954857684640038940) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 936852085981970444) (lf 29140480991253) (lf 29140480991253)) (lf 13282160193960349040712) (lf 3383707)) (node (node (lf 9731956871) (lf 9372026940224896368670) (lf 9731956871) (lf 9731956871)) (node (lf 14027415693) (lf 1062946279820984368) (lf 14027415693) (lf 14027415693)) (lf 62129454063665) (lf 1134996726899245086)) (node (node (lf 3959676955) (lf 1080980466318344244) (lf 3959676955) (lf 3959676955)) (node (lf 9003002017000365523092) (lf 129753781469226) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718) (lf 79168327090192)) (node (node (lf 59926403964941) (lf 936836692550746120) (lf 59926403964941) (lf 59926403964941)) (lf 1827023) (lf 3359035) (lf 3489988632))) (node (node (node (lf 11208417415) (lf 138546787074076) (lf 11208417415) (lf 11208417415)) (node (lf 8523341855) (lf 801728704534691860) (lf 8523341855) (lf 8523341855)) (lf 15906726059) (lf 1134996725959720976)) (node (node (lf 44533509398537) (lf 131948912001064) (lf 44533509398537) (lf 44533509398537)) (node (lf 100949364644900102929465358) (lf 1071986464424575084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329169461) (lf 123156241842228)) (node (node (lf 88521357582479) (lf 1135020364117164090) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023575) (lf 134152230699056) (lf 2023575) (lf 2023575)) (lf 3195149) (lf 1008885487810969616)) (node (node (lf 130303739076749) (lf 855787292420718600) (lf 130303739076749) (lf 130303739076749)) (lf 876647) (lf 3457359) (lf 109955995041816))) (node (node (node (lf 109960827576452) (lf 1080950779504033822) (lf 109960827576452) (lf 109960827576452)) (node (lf 1614019) (lf 7010564470111323176980) (lf 1614019) (lf 1614019)) (lf 139104396091565) (lf 123158389325848)) (node (node (lf 7674638256168252833928) (lf 1008900880973905964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62127843385361) (lf 855787294299766820) (lf 62127843385361) (lf 62127843385361)) (lf 2023657) (lf 954873085252239432)) (node (node (lf 29140078370853) (lf 9372026976508780085344) (lf 29140078370853) (lf 29140078370853)) (node (lf 761883) (lf 127556100358206) (lf 761883) (lf 761883)) (lf 3490077) (lf 900799095143612432)) (node (node (lf 16040583339) (lf 855771899526365196) (lf 16040583339) (lf 16040583339)) (lf 7047258181) (lf 3473761) (lf 1008916274136809496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008922871206674456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855780697633505422) (lf 10738565132) (lf 855780697633505422) (lf 855780697633505422)) (lf 7852564549) (lf 3211625)) (node (node (lf 11476770955) (lf 7822194193255813709854) (lf 11476770955) (lf 11476770955)) (node (lf 11953940565910645915652) (lf 12617678868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980484269) (lf 89620801110044)) (node (node (lf 15944596496403) (lf 9371846803936382615596) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174948559) (lf 107763145932836) (lf 16174948559) (lf 16174948559)) (lf 8523849851) (lf 954876383787122766)) (node (node (lf 94569074278532) (lf 122606553661476) (lf 94569074278532) (lf 94569074278532)) (lf 1810635) (lf 3473695) (lf 7822320286348798918672))) (node (node (node (lf 872488965) (lf 3489988636) (lf 872488965) (lf 872488965)) (node (lf 1450129) (lf 846773496364531724) (lf 1450129) (lf 1450129)) (lf 6912794663) (lf 3449251)) (node (node (lf 11610988677) (lf 1008893184392511518) (lf 11610988677) (lf 11610988677)) (node (lf 128106595147973) (lf 801734202898137130) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762366017742) (lf 138549404860444)) (node (node (lf 10671546503) (lf 131948912001076) (lf 10671546503) (lf 10671546503)) (node (lf 1745107) (lf 96768432144426) (lf 1745107) (lf 1745107)) (lf 139105067180221) (lf 79168327057424)) (node (node (lf 57727649128457) (lf 1827004) (lf 57727649128457) (lf 57727649128457)) (lf 15101305045) (lf 3309867) (lf 86864103194648))) (node (node (node (lf 11074183301) (lf 3892740124) (lf 11074183301) (lf 11074183301)) (node (lf 4228177943) (lf 9003074034455920082956) (lf 4228177943) (lf 4228177943)) (lf 16175145189) (lf 3539327)) (node (node (lf 10671480967) (lf 954857684640038952) (lf 10671480967) (lf 10671480967)) (node (lf 15906414733) (lf 855781796473192498) (lf 15906414733) (lf 15906414733)) (lf 132507192074449) (lf 13086654504)) (node (node (lf 10478164980977407000588) (lf 1144037459110920244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 680007) (lf 855787295105073200) (lf 680007) (lf 680007)) (lf 1148555359906676926) (lf 1143993478645252112)) (node (node (lf 103915728511147) (lf 6494001586253917896712) (lf 103915728511147) (lf 103915728511147)) (lf 12986944728738600517712) (lf 3178821) (lf 138546786926616))) (node (node (node (lf 40134926016521) (lf 1144030862041055260) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564861) (lf 10738630676) (lf 1564861) (lf 1564861)) (lf 15772246187) (lf 107212987154456)) (node (node (lf 88520417992841) (lf 1080987063388209192) (lf 88520417992841) (lf 88520417992841)) (node (lf 8781650092566125297806) (lf 8560036937906308562980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980549861) (lf 139648916504628)) (node (node (lf 10805829777) (lf 1144030862041055290) (lf 10805829777) (lf 10805829777)) (node (lf 6510288969) (lf 129754318340146) (lf 6510288969) (lf 6510288969)) (lf 3293455) (lf 7822194185559232315408)) (node (node (lf 8707709976289488437388) (lf 6272559594774731063308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1876131) (lf 3424597) (lf 138546787024920)))) (node (node (node (node (lf 1335429) (lf 1144046255204073496) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 8707601870102859120652) (lf 1450033) (lf 1450033)) (lf 15638241477) (lf 3178861)) (node (node (lf 13624500363) (lf 9371720695450234617886) (lf 13624500363) (lf 13624500363)) (node (lf 125908377215173) (lf 792723705108496420) (lf 125908377215173) (lf 125908377215173)) (lf 140203907735787) (lf 107213926793244)) (node (node (lf 46732801155093) (lf 8855392013067104190508) (lf 46732801155093) (lf 46732801155093)) (node (lf 132506252353743) (lf 8707628905994274553894) (lf 132506252353743) (lf 132506252353743)) (lf 16980599027) (lf 1008922875703066708)) (node (node (lf 1026915284114751620) (lf 104464342736958) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 2056403) (lf 3195173) (lf 9371954874934276915216))) (node (node (node (lf 2483134469) (lf 131948911853596) (lf 2483134469) (lf 2483134469)) (node (lf 16174686353) (lf 9002803818478277361676) (lf 16174686353) (lf 16174686353)) (lf 15638257831) (lf 3391869)) (node (node (lf 43432789794827) (lf 9371846796239801221150) (lf 43432789794827) (lf 43432789794827)) (node (lf 128106595131529) (lf 1044928582776586282) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946225) (lf 89620801339422)) (node (node (lf 1261056275853262868) (lf 1008916274136809524) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1744981) (lf 1062952877561839658) (lf 1744981) (lf 1744981)) (lf 1139548161054703804) (lf 954842291477086224)) (node (node (lf 1053936882281627786) (lf 6493884492663606050824) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 16980353237) (lf 3244337) (lf 927828389891653656))) (node (node (node (lf 2617319431) (lf 123151745187868) (lf 2617319431) (lf 2617319431)) (node (lf 11585104751532957843482) (lf 846758103335731214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1080992019110461640) (lf 878288798419763216)) (node (node (lf 9346855575561) (lf 3892740136) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062970472298791052) (lf 134153036365940) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1085498367650955440) (lf 123158389325864)) (node (node (lf 1279072873654419468) (lf 927851479636181050) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 974871) (lf 1098981674983522352) (lf 974871) (lf 974871)) (lf 3252619) (lf 7600770206279531741200)) (node (node (lf 103915460059277) (lf 846770197561163784) (lf 103915460059277) (lf 103915460059277)) (lf 123709622460577) (lf 3293509) (lf 927836086473162776))) (node (node (node (lf 79791760605869320014209030) (lf 1135039055815114780) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1564833) (lf 8707628896098669903892) (lf 1564833) (lf 1564833)) (lf 139104396091627) (lf 10939219992)) (node (node (lf 114908697043081) (lf 954857684640104492) (lf 114908697043081) (lf 114908697043081)) (node (lf 62127843434569) (lf 93469494558756) (lf 62127843434569) (lf 62127843434569)) (lf 1135041812513980628) (lf 113262784528442)) (node (node (lf 303139) (lf 1135039055815114810) (lf 303139) (lf 303139)) (node (lf 14564368585) (lf 13154877508) (lf 14564368585) (lf 14564368585)) (lf 3375385) (lf 9371720687753653223440)) (node (node (lf 16040468651) (lf 81373255860236) (lf 16040468651) (lf 16040468651)) (lf 1990891) (lf 3490135) (lf 116553870163992)))) (node (node (node (node (lf 1335431) (lf 86864908501020) (lf 1335431) (lf 1335431)) (node (lf 62125695639569) (lf 8560036924712169029644) (lf 62125695639569) (lf 62125695639569)) (lf 15906676901) (lf 3342701)) (node (node (lf 9887652990688889487364) (lf 954849988058710046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 13893181639) (lf 882795697656070180) (lf 13893181639) (lf 13893181639)) (lf 140203907735759) (lf 13086703644)) (node (node (lf 14228299922) (lf 9371954890327439704108) (lf 14228299922) (lf 14228299922)) (node (lf 16175079633) (lf 12617826342) (lf 16175079633) (lf 16175079633)) (lf 1144052860663513322) (lf 1135030262339436640)) (node (node (lf 22542605918217) (lf 14161313828) (lf 22542605918217) (lf 22542605918217)) (lf 2056347) (lf 3162407) (lf 3489890328))) (node (node (node (lf 4630814725) (lf 94561892663324) (lf 4630814725) (lf 4630814725)) (node (lf 16241811618) (lf 97865930522636) (lf 16241811618) (lf 16241811618)) (lf 15503777959) (lf 3506557)) (node (node (lf 87420906365067) (lf 8855446048566051340318) (lf 87420906365067) (lf 87420906365067)) (node (lf 1663051) (lf 801737501433020464) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 954870333990141982)) (node (node (lf 1269787) (lf 1080977167783411764) (lf 1269787) (lf 1269787)) (node (lf 8117540287063797563540) (lf 107763548586026) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093884496544902529118) (lf 711647907975233552)) (node (node (lf 59926672416811) (lf 8781316786604770230280) (lf 59926672416811) (lf 59926672416811)) (lf 1040479) (lf 3408183) (lf 1134993975837704216))) (node (node (node (lf 10134560903) (lf 116553870163996) (lf 10134560903) (lf 10134560903)) (node (lf 4228341791) (lf 747685509006147604) (lf 4228341791) (lf 4228341791)) (lf 16040960235) (lf 107212047859728)) (node (node (lf 26939175837705) (lf 139646432870440) (lf 26939175837705) (lf 26939175837705)) (node (lf 61028197556295) (lf 1062977066146562152) (lf 61028197556295) (lf 61028197556295)) (lf 16443662515) (lf 116553870114851)) (node (node (lf 10551960982613777399822) (lf 1144024264971190330) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1777815) (lf 107763951239216) (lf 1777815) (lf 1777815)) (lf 3293449) (lf 774698303698042896)) (node (node (lf 97318390243469) (lf 8560081958509419560968) (lf 97318390243469) (lf 97318390243469)) (lf 1013431976714698912) (lf 3457353) (lf 1135001672419213336))) (node (node (node (lf 900799099506311300) (lf 86864908582942) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450145) (lf 8707655917696434176020) (lf 1450145) (lf 1450145)) (lf 16175177957) (lf 116559171977240)) (node (node (lf 7674638247921714299016) (lf 1144008871808237612) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62127843434513) (lf 96768029491236) (lf 62127843434513) (lf 62127843434513)) (lf 2023655) (lf 123158389325882)) (node (node (lf 1368227) (lf 9298239990318203011150) (lf 1368227) (lf 1368227)) (node (lf 1777865) (lf 15839232108) (lf 1777865) (lf 1777865)) (lf 3375389) (lf 1080943082922737680)) (node (node (lf 11476983951) (lf 792721504743063564) (lf 11476983951) (lf 11476983951)) (lf 8929278100447367282850) (lf 3375457) (lf 139646432919576)))) (node (node (node (node (lf 1597579) (lf 1080950779503951900) (lf 1597579) (lf 1597579)) (node (lf 1369155862660481040) (lf 8560054939110678544396) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 7449944167) (lf 3482023)) (node (node (lf 9731940491) (lf 1144001175226843166) (lf 9731940491) (lf 9731940491)) (node (lf 44535120437257) (lf 11007164452) (lf 44535120437257) (lf 44535120437257)) (lf 17114718443) (lf 116561319460892)) (node (node (lf 2080579607) (lf 109955995090996) (lf 2080579607) (lf 2080579607)) (node (lf 132505178546321) (lf 7231916403891613597738) (lf 132505178546321) (lf 132505178546321)) (lf 1711436586065690716) (lf 1144046259834699888)) (node (node (lf 57727112241161) (lf 129756533588076) (lf 57727112241161) (lf 57727112241161)) (lf 6510321693) (lf 3326247) (lf 123151744991256))) (node (node (node (lf 13221568645) (lf 1008900880973791260) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 1062952875548573708) (lf 64324987412517) (lf 64324987412517)) (lf 13282160193960349040680) (lf 3408255)) (node (node (lf 10671497359) (lf 9372080983420424912926) (lf 10671497359) (lf 10671497359)) (node (lf 15906463885) (lf 1071953479075741744) (lf 15906463885) (lf 15906463885)) (lf 13577312605488510795824) (lf 1135014319085289502)) (node (node (lf 10671579283) (lf 1135023662652096564) (lf 10671579283) (lf 10671579283)) (node (lf 729171) (lf 134151828045866) (lf 729171) (lf 729171)) (lf 140204578889967) (lf 79168729743376)) (node (node (lf 26941055082509) (lf 10738532360) (lf 26941055082509) (lf 26941055082509)) (lf 2089183) (lf 3391803) (lf 3892641816))) (node (node (node (lf 13356032135) (lf 139646432919580) (lf 13356032135) (lf 13356032135)) (node (lf 1564831) (lf 103364831641620) (lf 1564831) (lf 1564831)) (lf 16846282987) (lf 1144021517400522768)) (node (node (lf 10035389073414974177288) (lf 138546787074088) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100949364644900102929432590) (lf 15973220462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676543674628493180980) (lf 123158389325876)) (node (node (lf 8191210140627843104918) (lf 1144027563506122810) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9076798002143725928598) (lf 855787295239290930) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244301) (lf 1080943082922639376)) (node (node (lf 8707709976289488486564) (lf 12617580552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1892581) (lf 3539279) (lf 113254932578328))) (node (node (node (lf 1006739467) (lf 774706000816341022) (lf 1006739467) (lf 1006739467)) (node (lf 1630403) (lf 97866467393556) (lf 1630403) (lf 1630403)) (lf 16175177901) (lf 131952334995480)) (node (node (lf 10134659219) (lf 1080958476085575724) (lf 10134659219) (lf 10134659219)) (node (lf 62128917192721) (lf 1062952877159186468) (lf 62128917192721) (lf 62128917192721)) (lf 2007273) (lf 1008916280780783688)) (node (node (lf 55528894341157) (lf 9372081019704308629600) (lf 55528894341157) (lf 55528894341157)) (node (lf 680011) (lf 129755123646526) (lf 680011) (lf 680011)) (lf 3522845) (lf 954842291477364752)) (node (node (lf 16040419471) (lf 882793497290637324) (lf 16040419471) (lf 16040419471)) (lf 7047258149) (lf 3490145) (lf 1080973869248479256))))))
set_option maxRecDepth 524288 in
private def p18249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eec09088c10b1223341db84d515c2264c46588c918022fac60988c691970e7c1b48c03025e230e2fd85738c4e15ca279c4f709e60fda241c48318091b0e1df826302be0e5c2a24589918613d41df84d50d8623043dd82330b12140c1ab837106ea231c464810f0d8a21d41318545072e1434289815f119608dc1398bee8d8b04845af45899186230411984f5077e135436186c50a021624139826f0a8a306c2868513118e232c11b8bef89ba2d825afc2571851162646188c104661eec27a86c3104a30945f788750772095c5f18b5f06f616225f7c3bf04c615142a483970a1a058412981f504f116065f7858098530da41d9813d171a0552613c5150a260fda5afc3bf0a8a2d7c289823696bf0efc2a28b5f0a1a094a612c8c102161eea611c327075a0ce2610c32706710cd61448334983f0c9c19a45ff8c0217fa60ec1030469306e19383bf0a8a15241c485150a2610a419a840f07ed30662bc86310ae2305e090812e982713744654c1182760522607c14917ef2f6c2b84be38272047c5ea8154971b2e34097407d877e099424c854880f701ec004807c977b10a42058bbc8c5f138c27585e5893e128c1fb449389ea0efc27084e70a1a124a26acbe3119a304427a83bf09b6135443a816904c623242a283b30a0a143431788ca89ab20942f288c709d2135446545e59186303c09e83b91822136c2f288c906c22fdc4624be5821a23161928be489ab2f8c46688c30a1213d41df88c50d8623042c4854509aa095c6094589827a0ee412a8b87090308cc2c484810c02170260ac5090a39304e11b823316bd30464628ad08927150c247c48f09260fda606c3b3171217dc31e8581170d2f9e1db8be697df18f42fb4be7879217dc31e85810c762fba5f1c8c30a160edc26d88250f76303c60688cb17ce231c4608be3119214745ca8c0297cf20944618c0f0f7604ec26d832517cd30364128c0f0f76230c09d84db1819303e1d183a5118e13a44654c0d89d2231c460832502220d945f24c0b87763002604c23309012fce1b2832517e516ee2e285ba8eaf17dc2f3c63d0c75179609c83a3064a05ac5fb87570f760d9408f83330bca179c31886270b0615c42bd8153025a033c0a34c07876211ec2994c05876e13c412e85388c5f0e7428e862f0c6217e41e483690f752f8e1d283bb0a0e30040b488750f7604e4085814917c615f2462c8c5118e13a41294c0386d20f22600c371074e0f525fec13d0a120ee4091823304ae09342df86310b0605525fcc3bb17d52fa6318862e8c6718cc5fd8332918b0c9426d882507462fa44668bf917fa23245fb88c510ea05a45f588cb0a0e1eec1b283330bd317a45f1c6010c6e1472462c82517ee0dd41d1832502722f8c1998363172223125ffc3a907a92ff641283a3064a136c1b08bfd17ee0cca5fec36117d2233441283a30bca18c42fc83b707912fe641283a3064a136c1e083bb10ea232409c836117f22f925fdc6270bcd2fe64128bf7821a1eea5fac32506c20ccc5cd8b8897e70ccc0978bf18bca18c42b84bef82aa0d3c29c4be989ea0efc41283a3064a136c461813b17d2232c29288c10a8a044412a826304d621d41dc8beb11920d841998b8717db1794318858297d70dd45ec4be98a32094a5f3c365021a2f961998be38bce189c2bd814897c310a42a14b95972a18ba22fc32709d6117c1fb4bdf8c0216225eecb9702912f6e318857897b30eac1ea4bd7877e13d42a24bd582922f4e2c08bd18c7a15da0c1c037030510de1d68289066d10d621b843506bd017e0bb843700bd2f3e04380a8979b05e404381cf035d2f2e22e808703a606ba5e4c21917472e8c2c743cf88aa2f221a9c35306aa0f3a5e4c08303552f1e1d38338850f09ec143423b82f608ea2e7c5f50b9d0b2615f82c907312f160208112978709ec19882849783163c5d1821a977f01fc0688094977b130c227405f80be064a304c6250c111576315855c97770ec4298462381a208622cbc5970c5216ac10c4619882e12222e6c6250c2502262958527011114d65d98220831f05d4023818e8a5f14bc1c4853489bf09ec14384df0b9a18643114bb9974618420ecc175008607640c3454b88a605cc2a545a18b4218a42e34bb78aba2e8e31585ac8a9702042a5461782ea2e8a2a5c46d0c1e152c2d081aa8aa3154430b459b8c52165a2a7c175009610740c6445b8a9e166a22cc45908b60e625dac21b1767165c31485aa8b4718ac2d14bb18ab62ebe31485a0975b18542b0c5f50ac12eae2af8ba98c4a172a5d3c175009610740c545918c26119e3128590811f119c04781ae8477135c11d4ba588da1684314860e974708d411b800d07c6063a5d0c63d0b012e7e027842103210f3e1dd83cf0a860e4c17145d78c3e175a4e2c19d032a2712156c3bb06ea0f52153c2ad054e0d7a5cec45f094d11860a0802488bf118422f8398973717e45ccc6310bc92e5e2bc8b958c6217e2181c3bd052e0ae418182e497270a5c1dd830b05c92e461dd831307520f425c7c133171b160431e856e8bc314e4241c5890c021912240c13b0499023604681ae86030a7c14183010b9218ac2f0447188e212041fb447388e6120c1fb4b8b846609225c4c3b306c20e6c1e44b87824605525c2c3b305fe0da41e643c586d20f12044c08501120e625c1c16f0305) (ReplayFast.packedGroup 6 0x2fa46444ccb8bfe0f2a664c47b06361342663c0ad02ad031e1498415059d031606280c7004933162c083c69987143427a854289c7123427145fd8bba17f2660c34d05b532fe12b813d190132f624682df05ba0d3465dc38102a532e618b83d6996f2f6c0a34cb586b20ba21dbc25b18cd0d461db812109e20d44322853698370b6460d85369967047c056812d060315cc1804cb186ba057a2eac295015a0c042ea82a497e3043c5f88caf8742043c26e8332995b13a460f4cab87260b42654c36f09d60a3c60f4ca7802a044a652c5dd0b0d328e283853699430e4c16782cb008a0a4a64fc041015130965d085e70baf30942eb4c9588a20fec220846d0bde181a2edc01b02250c062c285db0601301612e8c951809189e26d862689ef13dc3018530993b04840994c9b8826122264cc3ab1925325e1ba83d2992b19145ef815899270dd41e84c91823e04e40a94c8f8a4e0e62646c39f079204e42fb8ba102a51d5e3ab83c8991704940124c89989a1472643c0bf01e932161328bd69907095c0aa4c7d87020b6a5cdc3c717360cca5fac3a518292fc65f8812c97cb16c410c4be388c606ba5e3cbc70265107620e818a978f15cc2fd83cc973f2f6c30049c5873e31fa465c57317dd21d61ba863d87520f42318c25517ad18ae2c98561013918a614b82b28c3f0dc430f403f807600fc19b46258522307a30fc3a707a1138e278853688bf138c22f4301876a31f213dc27b060118461d988ca87730ee45f144df87462f92203c40709bd18361cd8bf48c030e945e3454b837a152a2fac3b310e9060e20481828be7066c4e245f1833e2e7a0abc3b902ad0f361d983cc832305c40c841ab82e606aa141c27b05050a1613d828485b70ed416d4333864a0cca1e5c3b3079514e61db853882b70ee40ad41538772054a0acc3b902b114de1db85368a7b0edc29e42df876a0b7a16cc3b505b10b761da82dc830305bc0c043858c020e121a8c60106a115f6300857c800f189400345558c4a15522e4c62b0b91163e315858e8bdf18ac308456d8c3e15b22a6c6310a9916f631e85bc8b87170c30645d18b8617422b3c5f50acd155e2fa85568acb18a42b243858be60e122a6c5f107090d462f78350800f15340034c3d8a1604f461e4c81824605561dc815498ff0da41e3c3b3078d0cd61b783ad066914ee1db853a97c30efc5f043d387760f4a60ec16b064113660bd8c1c879f05cc1e7418d82ea0632149c27d05250cae19584d8811b05e4046418982ea06220c5c1750315061e0ba8186832705dc0c943d787760f5a1eac3bb07a90f461dd83d0867b0c9c19e4337864e0cda19dc32706750b961de82e4853309fc14c41af82f206ba173c3bd05cd0b8e1de82e285d30ef41744543877e150a2a3c3bf0a8d08e60bd8238846b05ec11a423782f608da0b1c3c102c5057e1e0815e82c30f040b04545877e15122a4c3bf0a912f5e2868bd6979705e45e5408f82f2023a0b2c3c102c931f60a9838105b531ee09083c586d20ecc09988c3078931e61bb8c77889a140a63ac03900e52f8627d8be098e716fc2c14c7182422fca319c4dd0c652e461bb8b90988f04342e6c3b3188d172e23685cd0b9530461d28c10918b13744624c6f8272120a319c325074a18ca5ffc3bb17fd2f461dd8bd098db04e40a44c6b8822113a412c507074a1472319c51d022218ca05dc3b3104902de05b80bb004923161d288c487930ecc1e44c69981e04aa633c3b9023e0552463c175118d189e0828c208c07144428783f68bab189c2ea446f88ea11ba2e2c603182215fe2e2857e98cb0eac18e446f88de0fda631c1390bad18ee31e83b70c7614e25ecc3bb17b131861d9882518bf17dc31e863b18b7142c1db825918b531761cf850b0276096c5f3cbe7068a0d0c2f04c5b89e214e262cc50b04b2302262bc47b0a5d028e051802498ab0e8c0868bf298a70a54152433986e20ce2628c4e911dd313e0888148918b04444624b87873e04e42c5c3b90b15175e1dc825d170d15e62fc86310af2052a2bac5d70ae9176631e85d8826b00e4054412b826a0d140954c4b877e312a626c38306f6052219cc32706710cd61938334886f0c9c21b4c4b8932151a30ec61f0c3931261d8847b0a5913de27b84430a05311e09088ca988b0ec4296433989d20ce25f7c36517dd310e086814898830e940858bc7187f2fdc0974c3d84b617861db85e0987704ec5e34c3989ca0fda61bc2b908f60b3a5f5c3b3073a141c5f54c358afa180431b4c338746043408f8bf28bc317840aa4c03877e300a618c10502910c861dd8320985f14242f44c2d827a30ae124824d0b6f16dc2dfc6310b7d16d631e85b4893f127c61445ed8c7a17b41a84c2989f213ec1fb4c258706301218ec3bb063a0dcc1e84c1b8c86177630f85dc982711ec18d82ce980714342a24c0180ca04ca5f7c10d025d120e1dc825d09052fae29c875707910c8619083d697a30ea418b83d0978f042c0a44b5f87760dd45ff48cd80ca04b2464c46f0a2214b2463c411031123060a48bd10c75120e2838483170d21d61b382fb078d0ce61d78338904b0e7c60147bb864e2f1a2c5cc03023e180c0aa85898b8a162a1e9c3a906320f4a26ac825184a1eec0908589119a0edc26a827304de232c464816910ea09745b545b98492189c2dc44d5984a)) (q (ReplayFast.packedGroup 6 0x4341b288f3827223ca603cc590b7e18fc62d4c0384be02fc0b14bf397e60f541aa83570d852fce1c5838904c632c45f8c2630a892fb60858a668b0311a42c04bd58932132a5ddc3a919712e360868a6696af04e46334acf81920582562cba10bce316c65f889e8bc7043c2f1415b9a02056a48ec48b123709842a4491987422fca477c29511dd17a62f483329227119c2af491186ca0e8426e8c2f195d243e0d981c1165d24360dd8b4c920703fc09448ff808e23ee20d818a91f311f40ef48f3823e2e3463343c580ca0f12477c065196516e628585b8885b10b4215835e8ffb0d841b283630ff905ce0b981b30305232e5bd8b63047e2c0a442c885159d2306278863b8c760f1a445c41703ba062a444c8c30791178e1d085e2910b22145624887861e0f5a442c23f152516e62dc85388b7716ec32345b98b7219022dbc121049308cc12c84f118b216dc12445a38b4616b241ec13b074a052a3ecc2ff079514ee1cf8c6c825b20f429d812d121e33643e88cdd1a0e221c44287d88c23042c30848858242339c48988ef04d615bc2de8c5911f51f663ec890e9107154423647d99222243466e87d5122613c45f5825911f51f5627a807c8ed709745c3426b821604ba096c53b04d604b466c87d48bd731941d5831708f63284603412d84d620f429d8cd90259160624584ca825b0d94086816902d61dac445811f11fe16041db85850ae604b40328b91120516060b4888b0b0217ac48c458182720d9446288f284d720f4685826b0b0118ee31d85f68b030e8c67387d90f961f2409d8c59022205242be85c089bf160467d426b9a1620f426f826a8257018c095411b876211ec16541178236003408b47cd821a1842135c26b107a14ec3e6488181920c0a3e7c06318d11f360908bef11e615bc2de8c5911fd1ea6465858484d720f429d8cdd1a1609ac26fc10d074609cc63884db18ad09ae48d8c8504d6222c26d84de8ecf0ddc22682b28bc7048426e8bf288ef0a2c23b82ca89bf04e426f45d787462fc45c4453b907a175c29d87d10bc605a4443811f19ce244c2788c3d11f51d8e31b857d0c01178e3e88169110e24441d288fb04ae0ee408588ee8a77175c41e81690bc61d8c3d487670fb2318c5ef864504ba13c429d848d0f9e0eac1828c928ecf339c2f1476382d217ac3b1810d074623044404763821a0e8c12e83b88bd705a42f58ce7111d17ae2f5811f02720d9408683a306ea1d9c5eb826b04aa136c0aa8bed066517ae0b58ce70edd178e0b485e30f5204e43eb8b910f9a0d8c68645e382d205ac2f18365064a0dd42f5888d0a0e0ea45c883d111060c14442848d052a0d422f5c365021a04e42f5811f0906318c2c28b910ae633c22f5c4830ed9178e08681690bc624744478121190615da2f1c10d02d205ac27a85e304ee09cc26a85eb0ec3085c5a845eb86ca1db465787608bc7178c2f58ba10afe1d8c6088cbf11191d8e44087630272047c0a980ad11f11d9e1d48b9107a2241c175830500ca242c14a8cb28baf20f43b385d7121a0e7c3e88cdd079217dc2fc85e717b622244898c5b11f5222613588fb187631423e9c043015109ae5eb826b0a1a2eea2ebc767107a175c44487d3021a321448b83a311fa230609d88c118b522265c485f70bce321462387d918b61f2a2ebc3a30bae1f4c444810d02722f5465f88fc8baf175c62387a88baf2e242fb8d050bce2e842eb8c0309ea1f623b3ccf31a16221c0b3890d0ece0bfc5ab84d49a17337441e8d0b0fae1f2c09d8d0d918a1f22685ccdd107a311c48a88fd02762314478461988ba1862679c83d19e6341e3e8890d170e095c47d4cf3907a341c3e98b890bee2e846794bdd821a0e8c5ee491d923a30444804d0998222e5c05d4d07821a0e8c68288fd04ae0ee2682c10d074602ec5f8c5f917b631b25eecbdd017520f65f8883d19b22102680cca505bd33661ba8bd0907b336441e879519ba0484673884509e220dc12c8d011069340e61285f69a03043c119812f049216d42b74c7580b231d267fc281073133665f88841108620fc41e879519ba336442284f117d6096441b4cd989ea336403e881499b320dc65f8cd90b0533f624c854899f70e6c1e34cdb892e0b8a5f8ccdb0f2a2fc40b4881519ce211408f84f1187a20da5f8ccdb107a05a40b588430f2a0d9440a811f0e762e4441c806517e220d267cc4dd182923e665f88f919ef0984252854899eb10a46134cf3997e1f2a678c12d00ca2412641c5e71742175c480813d190533be5c48cdf84ae04f42fb8ba11901300e2eb87d918060954640813d0f95336e66f8cda99db316c41b4be7827a096c2858be699d7010c0c54cdf99ce20fc41e8795171217dc1cd8cdf19d30bfc63d84d4982f2e242fd8573021e305a66fc5e71742337c2eb884499cf09bc5eb4ce584c21512671cbab050532ee0568cbb05b93386056815299b7337466d43b7827a0eda66fc73b02ce205266eccdd0fa20da44864cdd86ca0d843e94cdb8f2a20f4421883f171217e466cc835173232ba66bc06307360bfc1e24c7b80c631ea66ac5d10b292d5e3b387d112222434031839d18f512865ab833114f11276250849d07ed334e09c815485330a641af4cd182222a1a667c123187933066608152999b2e5c1e44297852e0b8a238c4710c0614b2644c5f917b6) (ReplayFast.packedGroup 6 0xd3620c82ca82b317645d080ad02b2055c1a68c7c9b3b0b3c168828b064533fe1948cfe9b370bfc1e642e781860c2415cc2b905cd2e565ca851e9b3311ac28f429785720a5a5e3c2fb00ca2f1a65ec0ad1979365e2e486069b2b02b465dccbb069a0b7a660c0ad1981054e0a98cbb06fa17642fb8c7e9a27161c5d085dd0bee344a66dc31119b5304e1d88c12812f157c04b4d93821a0cca6c8c10d0a75363e12b8c2e9b1b003c01081129b172a7c0ca8aa29aa3071455e4c73808e061a629c2ed09bd30c66188c2086430eac19047bb89b61eea607c19b1aa12bce1d18bef021a303a2bac855021e219a02dc05b0325104e20a8413183d04c6098857518a5177e2ef858902a5256e26d833a92a7095c2c5494f929e0be4176895a929f253c17989529007047c5c781528fff0e846c5458b873a162a3fccc73049d031e06382cc8a8704f457943538126052a187c353092e0c3c1c3838905c60d642a1472d873a0f22177c2ef05ee0bf43fc42ef8e560bbc39646358ffe200c17887308c3b187431a4887958626fc0d08a9e86e70dcc185c30b07a11eee1b687ba8abb15a407145538aba154a1a9c497061e221c1a983d09b17043c2f44d8983662c0a6c3c0431aed10d621a81928a2f0fcc1f882810a2d1f063e080670e5d36160238d2a9b07023c1cc4d8188ba06ba6bfc25704ba25b26bec41703190b6e05682da976709745d94d7b80aa01ca6bcc11f19c135de20d818c9aeb2e5460a45818452160227cc4f919f90c361308cfc852f0c3414b4d73823e30f2485c88f121602b43b74b4f835e0f840c54b3584fe0ca41af4a2f945e0cc44f44b1f963e070c0da8b34963f2d540de8b1e96932d245a7833114e51a7602a803900ed01c631f85bf0499009634e869f004901be037800100e10a5e24d82968d7f1af435f80248b2307142c84d2f833a34ba48cc4dd123109ae090826a980b048c6024d71836a32b2692c03b00e52e6e1cd8b9a921b06cc4864ce787523492481c057120532be01e818683070d94657416f82de060a290c36d0a412fce0b48bf28baf339c5fc44fb8222175a27cc4fb09f2309c247854695cf23141c18632939309845eb49c186d20d9438845e989ba17a22f9c36d074e307a28bc5170731065e4e081970be62b9c0d089c8998f096c29c834f02a92c4e008801f01520c6c08d4af384b6331a4ebc2eb023709f4140811a832f27044eb8af3032e2c4a3b3c27d04fe1d9a6b7c371066d35b64e28b97187535ae087810b0d3d137e26f81548c530c343144521874e0cda25fc215097d146e28d837b0a4112fe23584be892b0dec1c1858a8923125424883f69767095c3c245f180a22eca0b8c1710be135a60768c749acf01640394d6581de02a24c6c179035e0fc40124989930e26340d989889ac710446754991930e26440e0898c9ac304f46334d5f882200f40c54d31836a34c26aec4330325356e15880768a97100c2a54d59885e355e02c81929aab114c0d54d5388a211b22d1c5a3043d2e8e5d18622999f13c46674d51809e35026a7c0830355353606982189a9711540d54d498966351e20f84409a8b01446a04d4380a206426a0c423032134fe02884210321239617a82ff11c934f62c4864718b533ee1b08cfa9a7715542d74d398322110469bc5c30b3d34d60158b828b231014699859108d934c60408d309a6700bc5c14d3188aa08742d181aa9a5f01442108bb3843a2ecc0c84d2d87b20f742364d238ba21562656c0810355311e12f8167188d2d361b883af19590a4614882ca95bb102c20985028c870d9c1e645fd85e61234321853706860d2c1e385fd05b1190e32186450bba17fc16c8341078d2b665138af1038a2d3255fcadd157e12e456c40f381d603cc1664b29839a13b24e3c00f003a02a24e1c415083214ba4e0c9c3034606740d389c09387270c0d28199138d2b8e5948b5093872b8c4e14b29960606fc5214a3395f22ca40dc8a329a3f348c5814b2f965e347c50d81bb1419347e0de8d1e965f28fc57f81b9165d34ae20b818a9a531bcc65f86b697370d845cd4d2784962cc226fc36109bd349618283d09a47290c0dc8b3095cb09145724d218836062268fc1c515d5347602181869473092c51c4d1b810e2f8a68ccaf71422070c5844d1784962ad25bfc08f08c60236046839896672bbc11f81c1167e14a459e4a4596662d4c0d981b7036a2c145bf888b14892b8e0cf8ae29a2b095c5b24c3f8242244e1b48c3e89db105c0c4414f92262e0a0a2c14506fa053a23ac3af08ea13b42964d1385ba0de41e34d11808e0cf2681cd03079132de17689c4872b32dc2c1435b82c60e541ad82e89a17307c6858c2087ab09cc1ea4d0f84b22daa686cc21183e040c685c049022530a64fe8a9511162b4a21bc32306df0dbc21b44618082011419b40b7827e02dc093c13f02c605840938460817b30a42a440b9817202f4012488b8086222a683cc27093f151424f8546878b0bec1e24d0585e618ea601c167180533ce0868a6099e3095c4954cdd84de2b425f5c27316c5057e2788bea827f04fc092815e8c1b13743064cb999aa0a0a659c11f0c21328611987f4991711040368c838aae182a638c5f9017531b60908610987f042c1cf8c3f187531960858a869233043c48c4c578726151a628c1271915311e05f8160985f))) (q (q (ReplayFast.packedGroup 6 0x3382180c36b11990bc605682f1052a047c1808c00887b01942ea4155827214ec5e981548743048c21e433387420cca546cbf717dd2a2e00c802302522cd2199c3630665280627a87c119ea15124f9c45f0a0526f612e84f10242345a4ddc3690267048409944f7969a13a41d789c309ed01f61318c4b00fa0e5c65849b997be32fa4d4c16302c20d741cb8bf0925b007c011814319fd171e62c813b0b8215f43c6455d815a35d42ae443d846630b2208c139023e31020eac343185503c61cc850d173900d601a8411037a06dc55a81b101e22a4c5d38acc81e303c40ec8ba713fd03c61388a8e806b10440de8ab503622b4401a8a9f118e0764500403595a210440de81b7156a06c401a829b05420a7407881d9030e00f44d440f1951e27c44dc80f1002700e400940f181da03c44de403595a210440de81b7156a00d454781d913ed00d6568843d03b21044568843d080606f40d88db5030e07540c48a050012011c4d483df13ca00d42e3859b02e2064c4f9443d956a10440de89f1125a2a2c20181f3153610f4141802d1ad226e221ec41f0956173c21e492d956a24b42cc89b8925b2ad420881bd13e206c407680391b5e02a22ccc2a1005a166221ec60b087910466578aad125a2ad454681b11b6a2acc0c3818900120034023803d07be0f8c2088a5913762abc1988aa71786067c0c98aa097870cd44684035806a2f0a657cab5151a107602581b1083924b655a8a8d036224b44638aae925b2ad454681b118e632bc4dd8ab5151a06c45d38aad054229640c3800d1a42062455983e3066224b4553c24104722a9a496c92d075a3442684c02d1a1132be55a8a8d036232ba009c0130151015e02b807280a3066421080511a71313e2108051189d2ad60dd8ab49b6b06c46904db38842313a554caa903722a4a4facdb313ea06cc4f84db3837e06d4546498b931606cc4c24aa59b66070c0de8aa49b672ac40da8abc9b6327dc50181b713e9367e1b88c2099ab33540b74d1180963442460c39b1181364e1cd839d127d32d60b582ac807f02fc05b8461007e03d262bc3a31b250ace14482b297b3315c65a430b874e0db418542cd87520c141664147874604340a3453982d22f621e4c57717b6179c2fc853906860f226ccc22704f134f609e858a9a130ff46cf4c4f832234dc21f4b1d827202b44014aff875a0a2416541fb818a07ec09f408d811e11740464af1858214ba575c57304d52ba65d5809a885710ac547490f837a2ba2215caa5037227da153c42b085a0a9c1b88292921b2bac487890d16392bae5788aff036e2baa5c7c06306ca2e3c6b0415b852a0bc4056815a8f1b0e8c62741d583aa32ba3c5c405038a34ca3c4c3a51b311dfe12d8d3d1ac11dce0858d088ea305a45fc4741874a186a038c50b04b201c2397c7730efe1cbc0908db10ea21d0448985b717fa1e243c685d70f1536c63bf87730e5e1d0409089130b6e1e245f9878c80e308cc0388c5a9a9f2ddc58185eb83762cc21a6c31708f60eac299852f0bd60e4c1a64d4586d209aa3fdc21b0b5e116c6a247c189ea15223c3c2c706791d6e3e0875b00d2018c3c347c18f821fea5b0c4531a9d2c0614f8282953b0d5c02e405f847a090454e405d80be064c02e835e8027004c0058076950b07346af4a69950a29a4580824115f12a165b08a7b047e2a125b0c243047a2d826d7c013001601ca6d6c4af1aa536ae2568d52835b002c0d6818a8b53167c2d48191000a06aa6d4cad115aa09a45614c0186d63002567c25f159d369e27881231a2f04f428582331855134e56a8d171595101e26984069b4b299c11e8aca9b47277c1508b6e820304040a14cc18d2e095c3444c8f972e30425bec6370bfe33ea58ccaa3048a2b2a582cb53163206740cd819516fa27845828c39807a2b66208818c865b2ae41228ab682330cb419381188a5b14ac64744d789ae08da23ac3af08ea30e42964a3f809a009c067806c896f0fec21082a3096e11022ccc3fd0b3205c2471ca3f11c51eee23281ae8c5b15dc3168c1117ea04143dd4a97834634ca51fca9715b206fc51f4a97838a070451348e395fe238c56c4621953a29541988a968c37042c1dc45df8bb22e8466043418c3618842ec85ff07960f341bc834105b115361d7850d0a590d1e080811285af0d1c16b854c85cf126c17342dd85ea35d42fb85df05b90fae006800904720fac0c945998b3217241414da1801a002c0e481af07de08e26cfc2a1050536561b18632889713d467b4445889611146134d758bb22e846ca4d138b0e344c2ee834105bd0b761e583cd06f20b7265dc39d079505660568ba10bb2056412a8549091632ea0abc2f502b217dc0ab462589d60dc43124c4b84c2312a34ec0e50d39340e0908c4084f700b413d4ccb89ea0c3265accb50a91331e26782c109950d2e1a5853c994b0e746ba872c98fb13a419a4b95873a2e525cdc4e90a5d0df609e85e71742142c66342db824631f20abc0ad05ea2e6c1e6837d06f20d040ab8ca505b50b761a282dc8bbf0df41e542dd815a177c16e464385f6190a5cdc2f5079605642fb4a0d821e2e6a471c1c3141917a61ce83610bd11d6e3ad806511c531ee5a881c1160504ce03181328bc30bfc63d449586d2047c12e84f11a0612541be85e098fb13c42f04c2386e2308a20ccccb0c89) (ReplayFast.packedGroup 6 0x8ec0c0819507e627941f68a6487e708f412f813f046a2b2a11dca5b151e08f41218ab704762b02019cac315be06040ca803313ca0fb6531878b095e2f020c0ca95048a08d45484033832a00cc0c0858f0b5a086c257823515a60914564426584ca12940648bd8871b0d84319434b827e08d456341d58466095c09e81230c3623cc1bd81d481c3024c070405787da015c358834b06ea015c1c686970ce2256c3798365021a0ea465a83d10cae0bac4778b910dd50fb6482834b8696015c37b42df8a0e3012071c0e309660b7a1a5c0570d2e015c338812106961f34379434b84fa00440118113075a35ba1a0cb9f0bf1054e08f80ad05ea344c0a94315873e310a124c10509b6092215ac11f171d09261d28c110afe18e460a412f96622d440db8b7682530c5423f8afe8237024441e40f18a4223fc2f94057871a046c1f682f50492033407880110032015c03a812f025219ca097c11b00ae09241f680f1019a004400c8075071a0bd429e806500c61b2a094c66900ce14f202bc249071a046c1f682f5069613d41df80cd04fa004413f801906ee2cd408e805700e60ad421c8129091613fc19a83f3025e1c7437089190e2504be1b482f5170a0d042fd84c10ae6085c09786c7021e1b321f9c6830cda2a8433c4129804600642a4826302510fb6124811b019a03c41c6801107e6008c00c867d09be098c11c807307da0064367819300c6272c4f0824513b5015e1bb827d002209fc2268057056914f6665869a89bf13d41df891d0cfa1ae408f813d1516095c1bb815b0dfd0d2e4e48248864b04ec1cf89c5012615e2124c38d01e2046c124834b0c9e1acc33e431f89e2096446642498d0a1c6c17a86ab073e0c9208dc0f1071a09241a5811b0d0a197c38d86ab063e0c966b686e8863f0bb41798705063e1c7a08dc0f1071a0c9419b85850cc61a8c29e869f0242137c326811a89bf059c08dc11b0d12330426f45858b0a0cde008802302260cda2c2c13b0b0a0e3407883250dbe192c33c865909ea0efc545866706ee048c12b8c530ce5193613186528c9703c41c683250b0a1b7c325810d0c9a196613181670ca702fc4d4464d89ea0efc5458d2906ee2e8437e85f7196d192e078834b138204ec60c81488b0b161401183f30472004408983370cf2198c119811114fd1616011801102260cdc6b5802307e608e41198a7e866f13d41df827d06e20cdc1c48bf1151514f617682f30d320c7c35243b58ae63512192c64b0cb219341a586531ada0bcc665865a8493092435a8681064a19342db8652864b096427881210a160c943448c47026e30ac1198692864b03c41c6850b06d213c412c834b1a0a1adc09083b50276057c3818c7f0bee17e42f3853d05ae17b4192858502ce097c4c746b798c21a9235ac24901e21ace35185b70dbd1a063bf824981e219f432582490d02199a124cc03023a198c124866c8d033174331464f85ea1062323c4f51235106620c8c5a8b133314669458584fa0044011801f00321adc5a686be86970d2c35183a507461ad21a5c39d0e0d046e09e813b0d1103c608d895b069603c448286668697241435b40f1871a046c4ad85430022008c08a83bb05020ca400f83ed00320ea466c8b91055a01d40b481430d12193c49686bb0d6604341a5850d00ca03c4360848d136d150e1ba83d382d60f4a28bca8d18210c661ba83bb0631046e0a8811b06970ea41ba83bb0652008c00f81430a2e0c6627a8a8a823705441dd827d169a0eac64c811b0632192c397892d0c9a14341d1865f04b6186c329411b871a146409e811b1722150c08f8ce10b0a15cc1a586ef0e020c0408686a48697326417583ab077604f408f8ce10b0a15cc056851902a224b4282850d06961aac36a876d0e090d2e2c486470b0e1774246825b06960b7a2a1cb91023602b464c82eb075605441dd86810ce60a54496850d0d0a123468085428e0f0e7c1cd80248e070e3417682eb13ae1d9c381470184fa1c4c5a6871c8ddf33645c88700863f0c7c3b346d584fa1c545a687208d6b09f438c8b4d0e21009613e80110046007c00c8025169a1aa234dc32313c519d61b287fe82370c5c08d438d8cea1bbc3838acd0e121a6c1ba86d506ca178c135870d0ade14e45d0838d0d692b3637786d50cea1c1c1b08c16956b043454346ef92b61c2413e8b4d0e1a0dc4377495b84fa004401181130a411bbe33a839d0daa09f400880230d36044c4ad8aac871b32fc377435f871e0e341af4ab3873e35b2506c4dd14192abe1ba8502955b02ec0858c88954f114c6b84aa1873a2df467c44f789ee09f45a644f786e213da442c54f11092a6e1b0863a8417097c0a0c3c1017e311c601822715260e440a0835706ba01741f48433035e082a549c0bf188e089c103820d02822f8a48ac22702f205dc05f825f040d1f5e4228795106a20dc2ddc25909e216ec62d43d78c220f5c3eb490986da2f421ebc3ab07ae04b45a684e904e62bc247ac3190c3d1f5e5fc861087af0f5c30f812c8edb043418046118eda18443eb45bb8b7623323b6c76d122923360908b8a911b2e5c0a2461182421842421c37519cd1db64218b5f02d205ac446812d0eda1f5c30f88cd11ea0bac1b588ef060a2422482c37502d22ffa47acb911209233608588f48c2323d430888428bab0a5424680ad1a02)) (q (ReplayFast.packedGroup 6 0x1f021dac2f10f2d0d66178806917e61e443cb8bfd0f310cde5fe8812861713d41c78389077e0cdc1b88c21183e140c6858049088a0a3c07f82a7089d0bc61788261061605ec0bc8695064a134a185c30b04c21f0427a8cf705e201a400a835910ae043c306435989ea33dc13087c1002a045c185836905e201a42898ca5063a090411b8beb15950c76543830f84e6299a185c30b17e613d467b82610f820bc403485050d42005433a8862861713d467b82610f820bc4034831d06b20c3c00a830a861f098427a8cf70f820c74178830f00d10d6603482f10a0a19d218ec2f100d21a5440c8015023e246442b430f97fa1a1a00ac3710946015c27a8513072e0e241df85e508be0054610430b97fa206a178c06905e2213c185881706d20e5c623873d0e5a17ec2b989bb104d0c2e178884f108e0bec03442f1908e0e245f982ad06ea32d440b83d10e7a047c175827704de0bc441387c110a2018c10b8257091627542ae8b8f00f6212c185884c85e32fcc40b831d061e3074424884b05e21cf2192c23317d50c361398b6a85f704f44a942cb86360b2a034c2610a1a01a43d1885d064a144c1cb8237024208cc17d811710ca043c53e8257104220c45f98c470faa21ac3a28cd710dd0bee28686a70d521f0428984a10bc90a6620984cb051f103c2068c1e80d301a4323411d84ae17046044069864a143403487f50a82144c1cb823719421f1c68a87b70932311c4068733042e047413b82731681047631281f5156d01a629f83250a1a0474147896b19ee0c342868bf311560e241ba83d105d62e44034428f823a0d64192850d0e2e1c6409d85130bca128417d8978802b0f7c1c783891a16307c00a80ff051e0a621acc3590c3e0c942868bf3060a10dc16983b4886f042c0ea88b0876b0d64605832502d62fcc1c4854106da15e427586830216144c28685e5002e05dc00e81791b1a1af432e80cb015a081c13a8a4e86b30c9409d810b0a1a2fcc17d81d511690bee1b2878d15d615ea08ec32505f6126425285410a1a0474489895d12de0bcc1ac411d8a1a0e5c08e811f02ca22ec45583b515650bee17d8359076a12642868c3f12dd0ed61b4839f0a1a0bcc21b895c85f70bec1b4839f0a1a0ed421bcccd18750ed605583690f060304455811f19190bee25285130a1a0e4c1c4805706b20bac17d82f505fe25dc4ba870b08ee123a1acc9c5076a17ea192c50d10a609841ac889d08c61f0428687790fce2fcc4a2839f125204ec37186e50a260e4c1c4853f04ca33f42f2893905ea271419285f90c222f6c242814902960c540828091127e10dc16744638a1a0e5c1ac8c4711390d66130850d10a624a41c983890d3624cc34f87e7023e0dac12b8cb5128a118c17c82ed129224e466d849706b2152234fc50d0d3624cc3f3877908960bc449c469b9722143449482570a1a25142868853073e1f9c61783b9127e04141b745f5873e17d234cc23311b51a2609d876317e91a0e011801104fa044c6b745799842307c2bc827d081e3634500468198ca1fba21dc205162d04c61d2850507122f6c5f481490c4e1472034c7f512de237c4aa895d0216047c034843b026110c61b884f5072e0e241df843113e517064dc85c08cfb2c545a38195033a066c57e8b691872277233cc11719a119ce5db821c8cd3211412e88148ccf067469f46098c1210fa305c5cf0c2a182c69684408cbf365c220465b8aae2f920ccc3ff033210842204659896a087232bc40b0992113a329c851021a24f2327c04d01a601b2326cd2d087d046602081188c97192c0df81c3036a2bb2325c64b141e06cc510464b836e07045044639804e03640364635853a083230dca2f14510f365ca83cc885727d421540e1842a03821aec35d15390d261d1861a85af0d2416b463386d62f1a106c0370419189613189a88c33100c5804589837e2a5a143c409050d16160db8b608aff073430c457989ea2aba26fc36518ad075e0eb8d6289430eb4312413186d604c217bc2f719790bbe177863488e3011c0894287806e0a1a231c39f0b1110f608f843c87e704e41a9432d8bfe1f620aac12302a90a363f4810d10a908ee01c80871ac908362048cb902dd07ee2028b82839f07040e189f0830312845ae4033806606040e3c3b104a506060198267011606bc1f8817904e2118c10681fb019211741f783e907c22a4c3dd81c703a2023c15681cf030200e40cb825309fe11c2045c1790016007c045812683a306240c383e1001606ba0e4c4051a69071e01981c717f2094a0e3c0330392022c0d7845d0f7607b40ff84d5017e032412981cf038e074427f8c4483a32afc0e884af09662b5a0e8cabd09562aea0e3c75f11ce23940e341cf899613fc62482528393097c01983c102c20e2c1c8839716fe09c410641c7905e239c3e2832511b906061678323051a0b42019caa30066072412f813f030100ce55183f3006607fc0e381d10392073c0d8825f027e08d411d89f9048a27f211dc13f046a0cb411d823d032a2b2426f8a50865b058c1ab8161071604fc11a83d5135214f40ca832c8a7b234c41388cf0f7a318446b44df97461e2a260cb8307b2350a1f9c033038e07440e481cf0362295c0ff8a5b13ca298c52a8a4d080a06545d18d3287db099c09f4033838e07440e481cf03622a8c12f813f0066) (ReplayFast.packedGroup 6 0x1e9c61f887682bb09640af411d82ba047409c848311c2061627a800719c904760ae8257030a095c284811d0f7a04e42c541858f861d04469415d905220b417d87928213124c084415b8c962bd459181b91459054e1cf85c5171104c634c88d282372a946d8410986ee13d463b410784e62b0a071c4ab1aa5032e2018031050502c62558c94815f0ffc0d28b82814f13841954097806a280c55881b9153101a602b8d07094d005e20b81db031d00561c983890521001e003826101c6144c1cb80af046e00541928160802b098400b84f519ee015c05e806905e2038c00380970f82005408b80af072e311c289823701620d5c56e81250a1a05740fa81ff018a09e41298185014e0782058c7c109ea0e5c361816504ee09cc0ff80b106ee111456e8503150e106c0858111121a077c3e840b1827601ec196875b13ba273c12589d8815f098400b84f519ee1f0400a8117012e001c178806901c6144c2828389046e02bc1d2813b029215dc5d08233197e29ec18987b1048a1eca057c10b022204743d84097800e005c13082f100d2038c5f9809709ea1f041dc8cf7002a045c543810b17fa1ec204bc00705e2038c19781170222144c1dc8237046629ea003c01704c20bc403480e302760e941c78389077e13d43e08cf7094600540038bf3055a32d41ba83b904ee017404b80af0f561d2443b810d0f9d02be0918cbf04ae1ea433e87bc812f225c46882570cf9001e00b84f519ee015c13087c10946309c00a848b1996038c1788069019604ec003894317ba24f2003c117072e0e4c2828389000e311c18e810d126a24ec179836901760f342fc846917b6046c6ce4007863a04ec1d2810d0212041c36d86d7126a24ec44b82f302a60da405d811f191a0f342fc80b1015e11ac5ed8007012e052a065c01709ea33dc02b82610f82128c613801519960bc403480e3074a0e5c1c9850507121f943f087df0fc60bcc67d85f70bf22e845ed8be90a3e11a408d82cf05a20a2c1918c47063102f628985150bca02f200bc1310cd60bc4071813b002e1b640658bdd0db9032e5f98d8f0d59005e27a8cf7026219ac0bc801d02ee005c13082f100d2038c09d838906e2056c36e8bf3196a0ab406583e68263332c178806901c604ec1cb850507961dcc33f811d071a199433b8371188e04c432443cb80d2038c1e5806901c6363417883d107120dc461084db0d110f9e13b820687a305d41f3817b0a2614341c484ef14d209cc156867b12221c3a1e5c67b17e62ff433243b987120c2a1daccb50fc50c361868ad486bf01ec3ad89de86b32dac6938b62841305dc0bc8208865b1ff44624319997e1eaa189cc3f122222cc185c37507a90b5e08581d485670024653428f82161f3a098c2ff074a0f2c09885f8848b0d84462415b826231c20acc00b0bb5038e66580e300d20bc40ad815912d2091445482630fe61f0437c86fb0a2635142f1857312c617ec185837109d6271427f849d05d610c4159894e848b1fcc1b4841082b3038c66586f90df6056c178806907122fcc45487f30e82095465a81590f81060e1b8828e82b7038c665892681c7144c1c484f503061b4436980e31122098c3e0815b06e209120adc18301c6224417887db1246045c0868a6702ce1dc40ad8217119d056e13b8a7881c7060c27a806905e20e941c4813906320dd465a87db0ee2047c071832d124633dc3d48ce11241038e1c487db07a204e42828c670b0e15b42ee8583023e0bac1898ce7123e24841b5806502b602b416b80e308790c661788183124a0c641968b870fb50cb636986d1071213d41b8828f0a2609542f287c086330bc40c189250272248c5c485f917b60c5618a87da848b0a3c2f2418385e20cb409c806903060dd412287411902160c5ed878d02621fba122c06905e213d41968389030632d4156837507a20bac1ac8513046e054418c838f077e09543e0827304ee056439487bf042e2d04251824500ba2c420acc38905e204e403483a50a26042c08f8601082231a448c857706d605643be872f195217920acc37507120f4417584f500c6056418288d886b304e433786550c0215dc0ac8cf70dd9060e178832d027201a40c186f509f61bc41b881310bf202ec337418389ea060c67b80568307060c1ac82f1065a13ec1af811717da1fba1afc35915a2099c3e084a906bd0d66178832d00d213ec09c84a9074a09cc13b8b5106b20dc4185813109fe17e45b984bd07950d6608b868083070bc4034832d027212a41d287f102160ee430082550af61f045fd818307690cb6196840d06b21bd45f986ae881b1bdc5f986b086b30cb41ac88a70fe2098c3e080690952178c1dac96106bf18bc1854359865a01a4178838917e60ab41ba8cb506b21d2c08585e3114a09cc254830b09ea09dc13784ff10f21f0403182170862274c539890306bd0a3e14784eb0a050cb628983b504c61f04196862515aa08dc1028b18865b0bc403485050712059c19684db09ba10346c68d9f0de11036034850505e2059c19684dd09b612a418581170fde042c18e432d874a14745568637065a1ca21dac6af00d20bc425483a50a0a1eb40858aad0bd2136c18588a486b31fc45f987ac85e30bc43cc8513046e01a41da835905e219843cf823309ea332c3d08b63081a33dc3cd801505e62a843ce440d84ce)))) (q (q (q (ReplayFast.packedGroup 6 0x5044038863022e24ec0858273048608cc0ea88b304c604fc11a8a7e828305041438b5f04de001a143c0fd100e218c08b8c651275050607e814104860ea45c88cb506bd090e40385bb12f5050607e893b12821f841d48c5b04b219145ef8d61112e05a415640fd81fa0504121426999be366a121c79d04d2206c12182fb13922192134c0fb04871e7443385bb109908c61be85f71b360d141a18c3c842b0e7c3ec41e185fe10620a0c0fd030a05020ecc13b06a5073e114831b05ce015c48a8167016e02fc03c41418282250461f88088283318460387e081470ba402b409f813e028a07ec8570fde31b449140fb84c6001a07cc25b1b4d03d660d837f06a1030666a828681431484161861e811f010c56c408994862ddc0de8b3080f303ec01c80f8801f08bc0078251011e23e423e852f03c602846bb400f811e0d74139832101ea003c044807901232a7c56584d709b22b841218a668113073c18887c911da31844e488f680f308c41398267153e08f4269801591fa1f2c2e68836801f08bc0ec80f5011e08bc0078117075e232403c8b13063611ec6248269002a022203cc47b02b5003e1178cc906ba03d4139808f045e01e458984fd18f20ce4223844318920e241c985270c06003c14982ca80f3056c29585270992030407e80f909fa015463c844300f2003c00682350121030602b8141077a030449641d989fe332207ac35d04e6023c11784a9019a2e9c30b81d91a42231c0c384ed01ea31cc01e84cb040a078400b83b505420c4c10a83b7163609045364215842a28621dac2f3076a0efc0db89af142a28a42cc8a2a877f291c1208a34876b06d40de8b4304822d62150c3bf163e00c41db8b2316422734586840305420ed21dbc1c316722c3c1db89d0877f287c4d68a130b3228720ecc1d906b90ee669588fb0a5d0ede0d3853502e10ed6027842119150e5e29a8d3e82830a040a0435d845e0d74664439196a208461088b3080b710bc02d438f816a159c2d84377966236245a8435d88f60d72171c27f05020b8c02b435d89fe14ba195c08717961eec2994311802e23c2047c311045e0c6c23d808f099a346c60941cf839e20d218ac087035d0c46117825108fa14bc0bc84ff09c2139c188423782f208da188c237099509a6266842909a1093e1d7850f09ca14c20a0c27f0282015a11bc49b00ae12420a3c139023e2a340a34215842a06740cd89b2842b26ac0d38a16842306d45214089822e363404441e189aa2b0c55181e1033a231c56d41e19b162b0a0d2c8f111ee20d44768c5d10fd03d60ec8187007a03d2048c5290a4e02420a0c31105c90246195846e8113180c23a4017811202440e78017034a05041398bbb0f5631743f14089839e005c0d28141012209cc04487ab0fca1c9c12d82151b51022604881cf002e06940a087ab18ba1f8c1d58088839f06940488141042106964e48855002e1fa2093c11102161fba062c0c5024d058e2dd879e820316ec42d408987860ed200bc271002e06a4048814104e6094408081170112043452d816303a229520b1c1bf038227945e58a628203023c19383af169a0ce45d38159020236043dd89910731022644b89c902c6250200bc27317f205040488251011209c4215811b174e005c5a681cf021a27240d241cf94b2296c0da89e4834b225c49d8c5d12810226048813b028209cc133827103b22f5c4c480350a5614a429381e1133602240e78a590f0e043444b81a51281078629385290a562f5c0ec80910276050413981e11316069404481cf0f0e0cb46798896806b00d412782371579093e01a8ab083c309cc0d4803503c2046c55e81d9046f06cc54c41e18352050413982510a5614a429384ed131610ac4c48089039e1e1c4a082c7021a18840d98a5a839f040416441a58a160edc12d8583157216fc12781b5036e06cc61441638a1608da0b0c161039e2a640df8a0282c32a3c6a889f6828302441398315022e050413481a503d200ca0a0c315022e09cc1288161062a09cc048825104be321409f82350282045c42a87e91282043452e8a59049629820b0c03304be07dc1e0808b02c2058c0d7839107d20d720a0c13f046a0ddc0a08ab904962ada0a0c1b704b205040f0847b15a50dde12c8aaa82b7192c0ad40918fb609cc0488891108e0c54491833d822e2e3218ac273075e13a41b883ed1a150be609b8c468123211c09c827304a20ddc3b8833d0b062e845ed85f7038e325c492839f0a76052c082809105f2247c1b7831512450be61b383c705d60be41768927186e24821bbc13901260e3c4918c0b124a0e7c1bb438f82720e8c1bbc14b0aee2e8419ec13918c63204318892a859f0b3c480432d84b209744484325875e0cf2191c1110216202218cca6d0386279a189cb251446070c59d42f385e606d40de8a7685e727a40db89ec85e306cc0db8b0885a306cc0df8a2485230a4457b415b82b60b440e2890e85a3282c0dd8a18859f223c1198d14846f096c11b401b803600340544291964e06e4518428b94222bdc0da8aee848b14ac293808c846f04f43fc8cbe8423333c40b41f5846e08d41f7801b035d07860f0877704261d620f0c211042a23520edc20f1a3207040df8a48828b18dc2be8144834b04fc11a84d2800f13d4003854482bf0eb41b88c1e823b047443d88791026) (ReplayFast.packedGroup 6 0x2dc45688b6f01e609ec4ef414582b206c46c28047169e04ba089c03b01c203fc0858a870226056408b81b1193e290c04984a1031e0514581411382b2045c0d88c0b01e223d464f810784ee2b8a07fc03b01fe005c08940ff81c203fc08b810b061d03fe01d80e102160c9c08983af06e20ce42748d0b01fe0acc1338273061a041c4c98103086a2c62089c2d70075041e533810708e2044c54f8041037e281a0a8c159193d05360d8801704a5052e1b58898828b05f43ae40e186fa053401d814501c2081c00b83ab027206c42a18b910e4e1f740498a4302a203f41a683a30fca052c17e857716e22e842ec830505ee1f7a0a8c36d076903860a2837519b22e4442183d305de0544637873301c220120a8c37507a633640a88730828b05141ba8bf90a7209cc19e87aa828b075407e837517222d7c66c83d302d20a4c3d587b70f6a0444283814485270d1439941d5874e23d46058c9302d20bac1828cd90f6e1c943da87af0a0e07520a8c139184a0b6c2bb8292829b00ec0a8814d10150b5e0d8825281c304e405680e10ad215ac2ef8bdb06f20d4a0a6c7e9029a2044103c33d04e62fe20a6c37505ae1fa409c83a5040e03f419184dd029a15ec5fd83331722200216bc0930621081e1ba87e903620e9c10384db0be634345d38300840f23d44848735040e203a0a8c15110150ab647f8b0282a324143dc403b80760ab416b815106be04e4478848307ad0c061ea88ca82a3047c09c8151122e23dc1eb810b07e6180407e85770af60e9c47a8ba10ae61dbc648830112160dcc48342d780760b5c1c3815118de0d3c1a18ad0869f09441a7438780760ab41af82d780760ab416b8947070e2534128892b04ae0dfa1c3c38701fa33c4617438782a224ac562862c85af00ec15682d7072625fc01d82ad05ae35fc3a042d7870e0b5c1c9c25106790b5e16b8972870f042c08f813907e61d0430080fd0aee15ec1d388f5174215cc5d9830119c20b5c4ab837312bd0d7e085835e855b0ab41be437f99ba2daa1b5c37f12890d7e09c82db184a15dc62642ad80760ab428c83d704a20cf43f48ccf0fb50cf615d80f581ea0ce216dc25d05b50ab601d833d05590d3e6678928867b31bc1e842ad8fd20ab401d431187a61cd2156c81117fa1fda01dc3cd00760cf4156889911e209441e086df052a0ebc5a684e913860d7c29842ad879a00ec19e831105590cf628c83d704a20cf414a836d0a72227c1b68539181609441a1c32d04de2daa19ec51907ae0c46128810b05762a1c07acb4d09d2136402489c3031a232a01dc3cd01ea00ec4a38945124a316c31f8be9104a136c5ed8c11028304140868c2301f900ee1e680f500760c444bf403b879a03d41f382ad02820cf41a1822b0a0e19d407e825f02ce04fc1a78113008200ec643434f82ce0dc4623838b007e09f46b7433d82160cf40668a87056613646928b6313be018c098433d844a09cc1338bed027e13642388113159600ec443813085b309dc5684141922e05043c7822b12da142433a80fd06e2059c38d825f188e0e2c01f4141874a25b409d838681eb0b640a0889d113e141c1ba8cd911362e44421863d1126225417580f4852b03f408b8ab482830b640a088bf0b7622aa0a0c2d9067a141c33a80fd11ea0a5466c875302822e443a641418a0e19d407e88f50c3e0bac0a088430e9d0a5666c8b91108616ec45188a1052a22a219ecb91115e0dac456813b1a050b660b48c0b067a03f214ac29505fa042c24683f7069e0c042b785710bb22f6c1c982d887ef141c60d853707022e7c31f43f386ca2b9a1f7c25f02d209e2156c91711fa04ec15643cd879a0df21f3c8b9180e229a1e6c90507990f463fa8c070fcd0d6e12f8acf01920d6a1bec37d10150f363dc87ab180e1eb21e5cc3913bd0aee33c80fc855b23c403888fc818f002c063420788d60ab410340c78576031a033c06500ce1efa1d0c2570741038e1fd80e2820f09c4083419f833e12da057c02b015d0f1e0168618876f0ffc2c442a787be0a9a1d0c509074101461ff80508163107c0584207874a0fca078cba701e100fe05f8207007d0ed623080a10036044a1c9c3810c01028e13f82810145060e1608b76817b02f424f40a7969a09f419c84e9075e0dc427a8cc30a1a15340c1850308ae2f8426c80a71b1a0fda1c3c94710160a3c4754289889a0a24314437f98de251a188c31112d50df63f88c070fc50dee1c5813718610b96172805686bf144419c84e906e20c9c6858d8d01fe180c279842d0a0509261b782490669081e0bb8179040d0d7608284db18450d4622c84888173015c05c43458e4e1cac2838d9486871dd460387808643333c4b44145812605143c4428d82220a32188cc0712890bee62f8b8885d3077c04781e285cf077c6c381e285972e4449842ad986a146a150c11d11d10a4e1bd835281bf161c2b680de826715cc0994287870e0e4c2984243845a11e45ea41418a0e03d61b58295091a13c407a40fd81fa33640a080fd12c62d7c0a087ef10ae03f40b581690e5e229409c811f04862e444a882fd1392259c2ea884312b1090e0a087ef01fa05a4452811f10ae04e40b5872f12ca248c300857710862e84670895881fb03f40a0896083ab123412141cf84be073a0a0c1d507520c2c0a042438f12187425f41d581fa)) (q (ReplayFast.packedGroup 6 0x252074cdad08022dea02ac05501d106b615882ee82ff036c017862b076d053e52981ff1662029622988830b5100de5bb8b51006e2dc425d8b03038210140528b17032a053c5bc80d514a607fc598845308da183c3098baf08ce355400181fa81ab12ec06a85f1043a2ee4696414f832a07042028dab0c1e184c2cd84671a8200040fd40a596ee2d4401b8b7109762c0c0e08405014a08140fc8a53166203062298ba50b0902965bb8b51006e2dc425d8b030382133402981f703be2102029cb7916e2294c15c82d510c100de5bb8b51160600dc5218053162e01845b984b903461644228845316f207e45984053805e2d440e08405032a07ec2c685930b2a2ebc2b08551154e014a030cd590129014e5df8dad052900de5bb8b5116060704202809505862dbc01b803916e612e40d181fb0b2a15442e1864c80732c0c01b8b7716a20704202843900722c5c0ca81fb041a03042c6859506c6166c2a88dad16f2014c0ef84d480a70bac03089a1134a07fc5298d4300a6109415285d30bda091c0fe8b6a8073016401c409596a2053c05280950362222c0bf419f974e2dba0bfc211082e05c60d68d80812b02940a789df16a205c45b880dd1116290c013809d0abe156c22d8555175e05fc0cf8b73034e0a8c31c8095040d067e0a780a516a2277c0b8888b1486009c5b880dd013a157c22d855b175e05fc0cf8b31195a0f741498b17009e066c0c84293898610a422b841702ea08be1028bbd0606080c034419f814a053c5a889df02e2222c521802716e2037404e855f08b6156c5d7817f098615940e681ff0afe294c07b81f90a32013403f8b1707ae066c3b4809505da02d20bfca4313be2d445bc8c0f162e05fc5bc8b5113be2dc406e81cd03ee294c07b82b905aa1d920b8c2c1058a2dbc521802d01ae02742af855b0ac2116c5d48baf0b6234245b98171162e013c0cd8c0f16f2067c5988cad07ba06420b8c2c514860b045b7842f0cae0a6c14183db195a2ca459840a5829e277c5a88b77014a290c0e1802701ae02742b185510ab615842d88baf154e2cc40e1817116f2067e06b81f9162e066c10c41719b5a100c2008b6f16f6012c6bb40a596ee053c4ef8b51014a06c4097829316e208bc0fc8b171ac62dcc0b88d37033d08be5bc8ba7045d0a4e4ef82c316de08bc5bc81f9162e16646b18b72845f2dbc20189df1ac62dcc0d38da31a12365c14940a596ee2d441178b710976029442084d11ac6053a052cb5113be08bc5b880dd16ee12ec0a780a503961d0c59884cd0556294c2d185848557277c5a88205162e066c39c422f96ee053c4ef8b5105862dbc201822f1ac62dcc25c81a71b46182c684422f85862dbc201814f13be2d440e58b3108a608bc5b984b90b963422117c08f029f277c5a88b030056068418082ab14862b8c0a780d716de0274160855f0ab615845b8846708b62ebc2d88d3507b20f6c1828b79045e07fc0fc8a531a862c5a182c0d70cb10aae5a88b03034200ac16282c716e22dbc06e8409053e083414183770ba21564327806d14a6013c155430196ee277c1808b0316a207044ef81a109a90c065a88b77160610140e0802b034207ec2ca85511b5a2de42c785ad03be0bf60ff8d4d14a50bde2af846702dd0bbe26381b885b712f41cb419987fe10840cc86050c0e166c2c7819100022e0a0b9c1730b1a2ebc1e7869d14a50b5e4ef8b6f1b4600b41fe864f1906352201cc03901de356a156c4210882170c2d442ab83ee2c5a149c4ab1a8d07ce0f98b78812b009c04a85530c9d08be6568b3083ab0a6c20180cb038607542e7829304f6034430a8b710102294c1178b30852b2de40678b30852700c406d8ce3013909ee0188ae9050508be15881ff16e6038c5bc4207809e10ec52941d58062070c0658bab013903a6074807682ff2cc40408d4a82df2c0c0b783b702fd06e62148c6a829f290c0138b5101ae2c0c57181a10812053c04e418f83ee294a0c1c09d175a36aa0bfc19516e6356458b40eb81d62b420a8c2ab16dd052e39c879300ca20aa02ec4fd00b9033e0ff8a52812b01fc0678094828b05c44ef4053884e014c0c8410b9aae277a081c19d032a066c5b983cb160503fe2dd881681c32ec46a5409f89720fec6d9408b93ca27fc1988a048077022c6c04013807606c407f80f30a32269c4d1814b0026038408b82b31b1a0cbc1d788f50dbe0514020809f07720d1c0818b0316c6042c16382c916de148c01b840716f5042e0d88b77065617aa070c0f301fe042c0704113844e0dda085c3390529004e0a580f301fe038401d81b10026045c0ac8c9f1486024c08587750c3e0b045a6401383620a5408987750126290c1b78012829703cc07f833c828b06c4521810b1b0a089c571410b83622ddc29781c5055903ce07980e101fe0a5401d810b11ea089c0a5816704be09e2085c1b102161dd40498a43002605441b740138eea24bc032801313bd042e0d8861f01e22c0c0898159193e290c0e281b902162ddc59885f3062e117464d4113836203c4581861f0a42042c0508a42821707140c140f381fe268c4d380e1007606c40858a87022e044c079822716a205145818ae3038201045bb83ad09420d1c1a840f38226033401d80e101fe042c5438117095208bc5a8814516062b8c0bf81c116ee0eb418d82c7057e) (ReplayFast.packedGroup 6 0x290c14d82a9010606f45b781ab0b42032a01ccb3116ee000401b82d916a204bc01c81e300aa08145298585007a2ebc5b985ab0436087c0d380cd18ea277a02ac2d900022ddc598803716a204bc01c81e316f200f45b983fb00aa01be10d85ad0bde36b202acb51034e277c00080eb047500f60008b77166200dc16c8b51025e0ba401ccba709aa2dbc01c8d6319d62dcc1ef81a7021500e62a58a42806f2ddc5988001160606ec16c8b5103be1354017c1a1034600bc5b940298a6a303a013c08703961f4a000c2d916ee2c5c5a88099004e2dcc25c819d005200dc01e800109aa00e452181e300de075452981ff00aa2de414d80b080df2d440ce8a4316ee12e45b880db1a5e1d7c0718a5280732d445b9819d09aa2ddc25c8029006e0fec07781cb16e22cc4052845305360ab2000c2d9162e009c5b9802916a206745bb80370362070c5d38a4316de03bc0008b70806f2d440ce8b7709722c0c0e084d503ce066410d829b0b5e1a7422d866714a500a65a889df033a013c04f8b76804f0b6458b802713be30e401389df16ee2d4404a810309aa2c0c0f3802916e20b0c01c8b6e80530254052829b055e08345b740278132000c5a8810316ee025404e802916e2026c5bc81b905360aa45b7808f1486035c0138d23019500a60278103012a12ec06e88e700a6088c5bc85af0372155401b829b00da01bc014888d017502765bb8b51012a040c26a8b0303be07242c6858f0b3616b460782fd16f1026e257805281332d445bb84a901322dcc26884cb08420fec0ce8c4f087e294c302859b175e051404d81ff01de2cc45538a4281332d445bb844d012a040c26a809d13be02642638b710182078c06a80ce81832dc45a88b77014b1a7406a8a52813b040c04a84a900a62de42638b7101ba088c2d78467175207241e38b030a9e2dba04dcb51033a2ddc58181c109aa077c0ff8a53176a199a04ccb7716a2025426a84a9099a2de415887fb14a6015434e803d03cd02560d881c30382290c6b18b02804f013c0134061871232aa02cc06100b1020612c825d115101de628816480c3037406b8a3c80bb04744184027804e01b202cc9b101b6278a029cbb5181d0146217850100b900de14d8ba90aaa032c31c8b6f05522dc2018c41f13be0b141638b7116de368c25883fd0cbe3422001c2d9000500be6ac89de800b2dbc1638a4280070254001802f007a105c01b80048003108425e83fd053a0002002cb51000a2dc40288b73097a00bc0188003012a222c52180db014a2cc404080990ac216c410e819d048e2c5a000c4410c0a181c2cd85c903220004141405183f600be018800516e2000c5a88b03005e2dcc25e805315c60ddc0fc81ff058e2c5c5298b6f053a0142029cb0316a200bc5b981a3000a2dc402c8002805f2c0c001805316a2000c0188077162e06540028b7100c22cc404d8a43005e036c04e855f0ab6119c5d78b8307b635c204dcb5100ee2c5c0ca82c716de083414d8bbc80ef130c214840b08ae05dc1174061806200145b8800316a22f2c521802f01b602742af846708b607fc52981f9162e065426040318006025401881b100a600f4695405395c62f2c1bb4031800a2dc45a88b79000600c40308b311116014a030c00516f200c403084cf00062dc45a884b5039a2102030c00516e2000c04a8b51150a357c59881dd00a711545218cad01b6020402985a6806300145b8800316a22c0c0188b73034601660bf8a43058e18d45b74031960600145b88b5116f212d4001809500c22c5c0ca805914860b1c0188b6f1662083414d817280b300bc06d8673013900c60e984d4800b02540028003082e00f401880378362062a018c003000a105c04a803d058a290c1608b6f00622d4401b8b79098a115c0d68b7307fa03045988081013609ec2af829b08b6016458b866700aa294a02cc03d02ea0164219807704060c2403440c1812a001400180a5882e00f405240378006001420b8095007a0b1452182c116de00c401b8b31014b07340c540378102038404d400580060b1452182c116de02545a88ae305ee00145bc8003058a2b8c52182c116de00c45a88bbf0136294c04080e4800b000c1628ae31606290c1608b6f006202545a8816f0b1a164c2cd8561177e026c529800501022cc40fb8b17032a3502001cb5116ee07f45b984b907f602945b880371486070c06d800316f2030458b819d084234bc0a740e381ce2b42001c3fb01c6060c30a800300a7158404c4037814a2dc45bb81fd16e60fec5a884b9006e014c0608b17033a10840a881b1025e07fc52986670b3e170c220829d033d054606a814e81cb07fc59840c196ee2d441028a5303f22cc409780c080a72ddc05281fd09a22d445b984b9012a00dc02980e5007a35ea052cb7703fa2dcc1fd8b51097200dc04a80ef1486070c0a88b79048e2c5c0ce8421014a2cc40ff8a5303ab0344697415196ee025401b81fd01de290c0a88b5103862dcc25c80e30c2a15442b085b303aa2c5c0ce821a83ab00f402c805500ee294c066807f0131054604a8b5103aa0542077cb7716e603bc10383fb16a212e41238b17033a10840528b3103961352123c0591ab903be5bb8b7316a22de40778b17040e067420f83fb0972038c304861281df03bc11dc03d1acd081e0d8823b025d07f601b81fb9872))) (q (q (ReplayFast.packedGroup 6 0x1dc5c485f917b613ec6c887da80ef01643d6810d063901ce07e8cef01fa01cc02c80b1113d01ce04780fc80df097c0144067841e09c404d405981f6019c05d85fb0ae60da4135805900ce02ec2fd8573078626ec29e405980e6019c1b48059073e1dc4037877a80e731b4033c0fb00e601dc3f980b300b21ca405783c306e2019c05287f5075e03d427480b71a1502963fb84f1073e141c05285f70bf2179c5f485370b02147a033c729089a1fac03d8067000209cc4df40a58fee0dc465d85f505ea027c14480a480ef01cc05987f7015e097c02c8729042a17e45f48bdb0bee179c1cf837100ee1fd41d7833909d2342c0828125016a052203bc3710ce219bc283851d09c6136c0528c2306f6057c0648159009201da05ac13707020e0c0b285fd01921fb2039c0b300b20f0c1b880b5075e0ce45a684e9056601246858073000202de13983ec816b02cc1b880af075a02d4124809f06ce32943138052816b301c40840b3815e03f4088811714ce09cc15d40b18222054a057c0fb015e03f402c87270fb61fa412c850b02760e7c1d98c5b00de10641e48645067e0d9c17f81d9070a027c3f287c9056e04a2057c0fb06c21f6c1cf806f0fd1016607d81cf00b1029660387ec80b30164042c08504a2082a02cc0a5017617ec2b9836902ce09ac02c8c61015e249a02cc227129a24ac3748058815f02ec2fd857306d209ac2fb85e718c213c44948ca3091612341ad892080b300fc02c80fc814b082c115816704be02fc48a809505d602bc40887f70fd21a1405240af873e02bc60387f50ce2141c01f838d01f902be2788167122a097c05f809505d619b43ed803f04b2142c54d80fc814b2a8401f80fc813f1f744008c070fd502762248242807f059c12f8c03007e311a04dc2d916a1021612f81671b3101a60428068809b08a4026409980620fba04ac05500f202da047c361073e01ba041c36700dd01fe1b4806e80b7142c02d406f8eae316a036c29105a20a2a035c36902b901661b0805880b70bac31d4059821a014e647872c80a304ec1ce8369017632942fc84db17b605040a4404f94ee2d541988b58807f0e2c1ab803e809b126413082090932312c1308cfd017a0e24035404b8a522d6a01ec105067215d2018c3a9061500be5fe8854805716ec3d14029827e0312002c11f02722bca001c10d0a2d000616c802913be00045a88003095200140d081a716062dcc44584c30992290c5bc8b71005e00ac52981f71662084422a85a3195900ae44584a9009a01fc16a80b50aca16ac10f803d042100160018b510052277c000800514a600c41028b790952016c26781f716a200045988d310135001600184a916a2277c069804b16f208842d785ab0aaa15940028b73198e0b5a002c04d000213245b882d5005602d414f807f0009012e069804d0952000426284c316e22dcc151802b0aae16c4110403181ae037452182c516e1000e5a8802913be000c000804f16e6069c01880ab040a01bc5bc84b311ce012c036875e8097059c43e87c5023e0da4646403196a2277c0278b73034e00a40008a5301a6012c5bc84b305ae1d7c01882c101ed012e5a880d3009a069c21981f904062cc4041805116a2000420b888b00b2290c02582d3071e188a028c37716062f24057404f8052269c4d180508053014c114805309522c5c4ef800116a2066c0148b73009e2de4607859b0b560884036c0d700d9013e58b89df00a62d440148b730842066c254804f000213145b880dd072e294c04c80948053066c00084c309922de40148b7080db00c4521405385b22c5c4ef800116a2066c0368b790846303c014859f16e2170c04e8b730966014c04783f9082a368c6a4409d96a2066c027800108160274047c001058a012e025800080db2c5c04789df16a2066c027800100da2dcc2108099013e2dc406e84bd0546088c69d802a813f066c0278001013b025406b809b858a290a04ac597032101b65a8819b009e000404a8bbd16e20a6c06e809b0cb600ae000863900da290c015888b1605023e4ef8b510336000452980d3013a2dcc205808f16f2303c014859b16e216ac10c82c500970e440258ae2813b2d444ef80d30336000433382db0b3a166c5b885570b56086416281b113be290c5718a3f174e368a047c00108ae2ef42148303011d00a606e802881372d44000809983fe0ddc4458210812b115c1708429011f06142534029896a00a2037c20104f101ae1aa829880d3006c0a1405988ae05d420b806880ab09fc14082e4809707340b8403d839a102c0b8403993d628ec1988a40805f01644e98a2701b22d2a016caa913f50006000802d03f20004016818f16ee0004016802f03d22d445bc84af007a06c40e58a4301a2087c2d685ef00722dbc0258d7701d100f60f48b5103ee2e9c5298b6f0072290c0438ceb07c206ba01cc403095e070c0688dad1772087a017cb0316ee00e40168001005e2d440e0840503f22de4257806e805f2c0c0178b50807300b40f48000806f0714521402d80062ddc0008b31007212a401b803d16a212ec25c84af16e22dcc5bc81ad037208144ef829b0552294c0268b6f010616140698403005a16942d38ba90aaa159c065828500d6051c059403d806e00e45988b77000207cc2548453095612b45b98b71085e07c40eb8c6b14a6) (ReplayFast.packedGroup 6 0x3ec40a40638fae20dc02e883f190a205409e8c0d014e03f202ecb5f009a1e540b5883f02ce205424a8845025a20dc0538d3d0c210136038883f009a1cec031881500d6211461285f70c86017441c82ff052e2102035c44b0099018e026806b00c601c441f804d0e76190c440883880e3210c026406b84ca2112026c04d120a205441d873b015a01341eb818505be2112026c83b0e7620fc026881505ba055c24586470cd1013641f883b0e760bd4026884100d621143ca89c90c220e74674406b8e7620ec41f82f500d5013641f868f106e01344228c5b0c8a17fc02e404d809a04b403e406b80ba018e2fb85e719d9017667d8cbb0c8603f43088c7d1071016e40f87a11ae6216a024c161009200d2029c8e3179e2432024c087193d00fe0f781ed014500de5bb8037160500f602c8053187e020a017c139072a2d5a015c0c3017100a6285848118c50096190897c8007000c2a1802b0052004c0158049004900ae0148003004a00bc0158085103900ae42c884f046621b412c84f1005500be0128003010a00a4012802f014a0bec062402f9032217c24a87988057048c2dc4029939200960c2802500a2004a012c025000608ac01780fb02ce00ac3cb86930d22215412c84f104be00a401f80bf00f2213c6c9836900b500ae07d802b0a1200f433a80fd0b761aac01f403d8f4a0be4038402f804a061401580b1005e018c427402f816202cc1ce8be7005d009634b869510b22174001822b108e1e640c2885f092a206412f8167017e00fc04a80fd05d62832002cbd70025000e00280b7000500160128005000620a43c988270bae2fe44198169137a204a012c005000620a44188793104e244407e8c0b02d20cda001c005007a009402e806b00ee048447488db0542000c07e807b06fe099c1398131069501ee3678259009a23aa035c05d00fe014202ec005105a009401e80050e7220a402e81210c6620ac0358c85106616ec413406b8d161a34084808e80bb20a4345868d024220c402e839d078a20ac03d806b106501ee131809d09f10096002802500f61f0c03fc251007a08b405a84f700e501ee0028792804b001401240638b7621b201ec03d000a018c03bc251013e01cc15d88d280c7018c01e80050e7220a4416882f06d22e1413485f71026179c6428c5b1065018e002803d0f261f0c024c251013e01ca01ec005007a009402888d311b623a409d86010a1215dc2de8131049a16dc12a800711d500f600280250e72209c4148831105a20bc2848369170a329433a85fb09b603f42b9833502963272012c79300a21f0a002c07f04a2026405d809f01fa045c0128bf904de09dc0b4803d00c60014090804918a900160028077199e1eaa03bc11100ee096c540400580f600146c7889e800b04ec1d1828f000a1d5203dc80f0ec21cd2031c06300f6026c448832d185d026e086809b025615c45cc84df0093136c024409b8e962ecc1a4407b8fe61f6c39487ad024e085c05e4063851a22b44b887850fee04e4619821700c60d9440184db136a2c74055828700f62e4c4af403d818200f412c809b015e1cf415a8816815f096408780af14e9026e12c87971b4e1e4201ec7a50136208c01e825714e9030642f873f108e216c3cc8819042e043c05ec25d14e9009603f8251013e02ec04c802500e6004a05dc07f04a208b423e852f09fe139c27082e7046e132a012c2250049029612880c0813f13a4024c4870a5d009603f8099019202ec1288519017a05b41e0809f01fa00941938371075e13a45a68339049e14bc685854f1b1a0acc692804908e6049421a82a7032d027e0658365013e029439e409f821e027c095856f0b6a0c7a065c79f0e461e841cd81e08193094443687470f4a21c42f0839b0183121c5cd80fc817b026405d807f04a209e412f80c5017a1cf442788170462214205ec27904aa02f407e8371075e13a45a68d0d110902f619781170182142c05e810f14b602be4de80ae817b1c8c05e87a0818b21b43d28823007a1b12060c36106ca1e7a05ec79f05fe230205dc8590e7e216c3cc83691376230c6cd4099939201fe03f8099016f061405b40a5814a316a05bc3c3002502d60ba817908fe077a04cc22500fe061404c8cd9016902c63d2879101621e5a05ac03116be09bc05a885d10e6214c3d189bd104102d605a8d0f005f00bc41140b58e7e217c40c885b04ba085c5a940b381fe208a058c4f1074102be39b8217103d026e3a3821710e101fe112809b030a01fc00940a58266190204dc07f10b20614427816310d901fe02880b104ce09cc0c2809b014a00ac1ce807f073a08cc05780f904b216ec3c88b0516ca198433183eb005102c60c2805101360294058802b90e600ac429407f8f2e01fc42a40b1873a02bc12c837e815f1e941b48889137502963a3873d013f16ec391409b8f321cfc42e83691376230c396408f90661e4c24a881281071eac60387b880a30614028405380b2020a028c051015e04e402989730fee023c495405380a6204461f894c80a3014462e8c6f0149014602c805101071eb405d85fb0ae63514448405180b2026c039839f04920144041809e80a701cc124805110020d9c029835d194902be02c88ad117e01443dc40a58ed61fd204dcc610f6d023e1a080ba80ef1ee42e387ac80e7061403980fd022e)) (q (ReplayFast.packedGroup 6 0x545e5802d15c6002c6be40158012000c1c8888b06ed00460088000802700245bb400f80120222006cb5f19b2003c009800c801f000c006802f001e00c400b8015001a000c0178019002f00342a1800300360122006c00f0006009413b800c802b010c00b400d803e0ea464980030a8600c400e83a9002a00340058021007205a41dd82bd004611940a18398804700c400e804d0041007e001803100762e441d4800300620ddc0018bcb018e00b2007c01f082e00cc0078b5e803f2d7c00f8003006221d41628106803f0f840018031008a000c00cc031006d001e0038b508013002401f400783b6006400f8a431b6a001a00cc1c3036a2ddc59e80191b6a2e0401180471b420102003c019004600ac6d0800680932f140504045806a353a021c45d1a3d01065b38241151100f6021818c80770b14571400f86ea00c40018277003a00ec20e802b001d00ee6da8002806700cc001401d91c6007201cc995133e07044ce401f944a06dc5244019829a000a003ca3713de09045254005800a006400f800710e1007e00f800500b200e40028cb30076203c6598c6f101900ee002803b067201ca01dc005020a00ec0aa825704ba25c201dc00500b200e645e8c07115100460d88010806b06c418a40158362014a001c003002900ce0d88d1c805f06c4078401b8362006a016c1b11b0100ae0d88c72805306c46af402583620622011c1b1030d00760f38014802f06c424440138c3e00c42748af1169900160028013120a21c4278805a800f04043d0400592d2001412c897d002e001a002c003000a094c1bf401784be22dc1308024800b00144e4897c800b25a4002825510d2007c014825f116d00160028868801f000c00a833b001d00460768134801f00e407e400984e609c400880310006005400b801d001e0024138802304e600ac41488db10f232cc3df402b84660242011c2730006005400b817d151e084c1338bd7152a020445e825712e10076138800904e6000c00a802b003a261c4c28a9100460584122842a804709cc4c289870006005400b80690046071c52a805f0a5214946c180348057000c00a81f5046a006c215401d84e209cc0018015002e00ac55b823f047a2b0452d8529003900ae0018015002e09c40048273037e36941398003002a0074293852b004610ac4c189810119008e139801d0a4e000c00a806902322f2c4c482c8803b000c02480148023000c00a84ed1a3a074408d400984e200ac13980230012000c0e3801d002201040228d1d0a521e1c02580fc805709cc0118009000634740154009803a000c5e680870022082c1f48c9f0012064c019402384e2000c00a801700762e9c2768189030e31cc69081d1064a0f8c00680fd0472008c027802f005a0efc12081b5062500ee139803d000600540b0800304be00ea01ec273007900e65a4803903862a0c5b6833116e90046008806e809b000c18a404b809a012a01ec003007901360018015035201b43c380fd030206cc5858b07066229aa025cb3f14e20cc459b403d88560052011c03d0626008c1988318807b06dc0de861a805f2d0c51a81b5165500b61798a6e805700d400a4023963e2872010c1df121a005200ec02304ce09c40158003002a005c0bc817500da29141d8802d003a2bdc593823f0376012c5ae401d82f205d4599803102ea008400e82f10366092c29382bf132e266437a8695073201640a1402d82f205d40bd8afb165a06cc5a2402b807e008e011802f005600b2017c003002a05e40ba826d06ed00b60168003002a05d40bb86c902fa2b9457e402d82f6000c00a817515f205f4364402b82f205ec1ac40238046000c00a817902ea044a011c6d100561ab401182610dce13c46b9866a80471b443288003002a05e40ba817b004500ae3688651000600540bc817502f6097c011c691138e008c0498a391465008e3288003002a05e434889c70126286a00fc01f113600644a18169181600644a1801f113605a43f28019128600c408b865314bd007e00c89430596008c00c894310a2187c175836d0006005409c87e5003e1ddc04980650056339c49b402b815a037c6bc402390a2000c00a87e5003e1ddc0498185129624f432983a304ba00ba00fc0190a86250a00cc01900a2214200cc01f113600644e4894a803f01644284019924e317442840118032015c18483f50022008c01580548033000c008801f004600644c6804d07e20f940018063007a12243a880110032015c440807500ba0f940018011003e02a400a818b00ee09c4016403d8006004400f80a9002a0f9401e40638006004400f80a9002a0f940388063007b00f4035406380e201340018011003e02a400a827d07e2008c1f28489169a018c1d880fd022a05b40c58057077a09f414083290046007c0a1892d0a5a148c554808a80ef000c00a801107ca062c21540718006004400f80230032263201ec18b007a09d404b406b8006005400883e50316056a01fc00304a500f600a803d007e238a031c05704fa0a04166404d80ae0c1c24d82e2807b07945978015802a0614009804c802b0134039818500a20ce4082805900c6069426c803d01ea099c00a8c5d059d018e02683d70786061428c80f280bb09cc000404d809a0174105881480bb017412b883680bb1f5c41b805d107e1e5403186111a7a) (ReplayFast.packedGroup 2 0x6800100160014004800318f6004a002c0090016000c000812f000e00d41f0803c800300440058003000200cc007400180120044005800303de005411481eb083a004c0008b7900522dcc03084ab0a8e001200ac227004d0046004800b0006353c01b80870021002e03380090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18249 : (runProg 6 (evenMask 217) (s18249,get4 s18249 0) p18249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5028 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1191 87),(R Z6927 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u49 Z2527 49),Z3763⟩,⟨⟨(R u1 Z200 1),(R Z5211 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7257 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u102 Z2777 102),(R Z4108 u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z5463 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z2075 u38 38),(R Z7459 u30 30),(R Z2075 u38 38),(R Z2075 u38 38)⟩,(R u124 (R u92 Z3098 92) 124),Z4608⟩,⟨⟨Z904,(R Z6038 u16 16),Z904,Z904⟩,⟨(R u45 Z2310 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460,(R Z4854 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5071 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1226 u23 23) u32 32),Z6967,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,(R u49 Z2579 49),Z3831⟩,⟨⟨Z285,(R Z5259 u93 93),Z285,Z285⟩,⟨Z1853,(R Z7307 u16 16),Z1853,Z1853⟩,Z2830,(R Z4170 u78 78)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5601 u90 90) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z2095,Z7573,Z2095,Z2095⟩,(R (R Z3184 u30 30) u64 64),Z4732⟩,⟨⟨Z1001,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1001,Z1001⟩,(R u45 Z2335 45),Z3517,(R (R Z4917 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5098 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,(R Z7007 u30 30),Z1317,Z1317⟩,Z2651,Z3883⟩,⟨⟨Z335,(R (R Z5314 u84 84) u90 90),Z335,Z335⟩,⟨(R u102 Z1981 102),(R Z7341 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2865 u64 64),Z4252⟩,⟨⟨(R u109 Z659 109),(R Z5642 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z2212 43),(R Z7634 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3252,(R Z4762 u78 78)⟩,⟨⟨Z1108,Z6779,Z1108,Z1108⟩,(R u109 (R u107 Z2421 107) 109),Z3595,(R (R Z4946 u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5174 u78 78),Z141,Z141⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z7180 u16 16),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,(R u113 Z2719 113),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R Z377 u16 16),(R (R Z5372 u84 84) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z2032,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2032,Z2032⟩,(R u124 Z2973 124),(R Z4456 u90 90)⟩,⟨⟨Z774,(R Z5738 u93 93),Z774,Z774⟩,⟨(R u43 Z2243 43),(R Z7703 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3378,(R Z4800 u90 90)⟩,⟨⟨Z1144,(R (R Z6862 u64 64) u128 128),Z1144,Z1144⟩,(R u113 Z2507 113),Z3690,(R (R Z4985 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5046 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1196 87),Z6933,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u49 Z2532 49),Z3795⟩,⟨⟨(R u65 Z227 65),Z5217,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u102 Z1768 102),(R (R Z7289 u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2782,(R Z4124 u78 78)⟩,⟨⟨Z470,Z5492,Z470,Z470⟩,⟨(R u102 Z2079 102),(R (R Z7485 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R u45 Z3115 45),Z4656⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z6244 u16 16),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,(R u109 Z2316 109),Z3465,Z4889⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5077 u78 78) u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u87 Z1236 87) 96),Z6975,(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,(R u113 Z2602 113),Z3866⟩,⟨⟨(R Z294 u78 78),(R Z5264 u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1875,(R (R Z7323 u16 16) u30 30),Z1875,Z1875⟩,Z2840,(R Z4184 u78 78)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5606 u90 90) u93 93),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7579 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3202,(R (R Z4740 u76 76) u93 93)⟩,⟨⟨Z1042,(R Z6715 u16 16),Z1042,Z1042⟩,(R u109 (R u102 Z2357 102) 109),Z3525,(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5118 u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u27 Z1383 27) u28 28),(R (R Z7033 u64 64) u128 128),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,Z2666,(R Z3974 u76 76)⟩,⟨⟨(R u87 Z346 87),(R Z5322 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u102 Z1989 102),(R Z7349 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2878,(R (R Z4270 u84 84) u93 93)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5648 u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z2219 43),(R Z7653 u30 30),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z3262 u128 128),(R Z4771 u90 90)⟩,⟨⟨Z1126,Z6801,Z1126,Z1126⟩,(R (R Z2458 u16 16) u64 64),Z3633,(R (R Z4953 u76 76) u90 90)⟩⟩,⟨⟨⟨Z161,(R Z5183 u78 78),Z161,Z161⟩,⟨(R u96 Z1653 96),(R Z7193 u30 30),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2734,(R (R Z4060 u76 76) u84 84)⟩,⟨⟨Z386,(R Z5410 u84 84),Z386,Z386⟩,⟨Z2048,Z7411,Z2048,Z2048⟩,(R u124 Z2984 124),(R Z4468 u90 90)⟩,⟨⟨(R u96 Z813 96),(R Z5743 u93 93),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u43 Z2249 43),(R Z7771 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3392,Z4808⟩,⟨⟨(R u87 Z1175 87),Z6905,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u113 Z2511 113),Z3713,(R (R Z4990 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5056 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1213,(R (R Z6945 u64 64) u128 128),Z1213,Z1213⟩,(R u113 Z2552 113),Z3811⟩,⟨⟨Z247,(R (R Z5236 u90 90) u93 93),Z247,Z247⟩,⟨(R u102 Z1774 102),(R Z7296 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u87 Z2817 87),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z478,Z5497,Z478,Z478⟩,⟨Z2085,(R Z7503 u30 30),Z2085,Z2085⟩,(R u109 Z3139 109),Z4676⟩,⟨⟨(R Z959 u23 23),(R Z6280 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 Z2324 109),Z3491,(R (R Z4904 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5086 u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R (R Z6981 u64 64) u128 128),Z1254,Z1254⟩,(R u113 Z2613 113),Z3875⟩,⟨⟨Z318,Z5296,Z318,Z318⟩,⟨Z1882,(R Z7328 u16 16),Z1882,Z1882⟩,Z2846,(R Z4212 u93 93)⟩,⟨⟨(R Z589 u28 28),(R Z5621 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2175,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2175,Z2175⟩,(R Z3207 u128 128),(R Z4747 u76 76)⟩,⟨⟨Z1095,(R Z6722 u30 30),Z1095,Z1095⟩,(R u109 (R u102 Z2363 102) 109),Z3550,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5123 u78 78) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1560 96),(R Z7057 u16 16),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2682 49),(R Z3998 u90 90)⟩,⟨⟨Z356,(R (R Z5346 u84 84) u90 90),Z356,Z356⟩,⟨(R u102 Z1994 102),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R Z2892 u128 128),(R (R Z4426 u90 90) u93 93)⟩,⟨⟨Z724,(R Z5719 u93 93),Z724,Z724⟩,⟨(R u43 Z2225 43),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3328,Z4778⟩,⟨⟨Z1130,Z6814,Z1130,Z1130⟩,(R Z2482 u128 128),Z3641,(R Z4960 u76 76)⟩⟩,⟨⟨⟨Z167,(R Z5189 u78 78),Z167,Z167⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (R Z7226 u64 64) u128 128),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,(R u102 Z2768 102),(R (R Z4080 u76 76) u93 93)⟩,⟨⟨Z395,(R Z5438 u90 90),Z395,Z395⟩,⟨Z2056,(R Z7425 u30 30),Z2056,Z2056⟩,(R u43 (R u27 Z3018 27) 43),(R Z4530 u93 93)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5749 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3433,(R (R Z4827 u90 90) u93 93)⟩,⟨⟨(R u87 Z1180 87),(R Z6917 u16 16),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u113 Z2516 113),Z3735,(R (R Z5007 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5062 u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1222 u23 23) u32 32),Z6959,(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,(R u113 Z2556 113),Z3823⟩,⟨⟨(R Z271 u38 38),(R Z5242 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1833,(R Z7303 u16 16),Z1833,Z1833⟩,(R u87 Z2822 87),(R Z4156 u78 78)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5504,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u102 Z2090 102),(R (R Z7545 u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3158,Z4704⟩,⟨⟨Z993,(R (R Z6348 u64 64) u128 128),Z993,Z993⟩,(R u109 Z2328 109),Z3500,(R (R (R Z4910 u76 76) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5093 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z7001 u30 30),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,Z2628,Z3879⟩,⟨⟨(R u87 Z329 87),Z5306,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7335 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2853,Z4236⟩,⟨⟨(R u45 Z622 45),(R Z5636 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2204,Z7623,Z2204,Z2204⟩,(R Z3234 u64 64),(R (R Z4752 u78 78) u84 84)⟩,⟨⟨Z1101,(R Z6764 u16 16),Z1101,Z1101⟩,(R u45 (R u43 Z2395 43) 45),Z3575,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5143 u78 78) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1585 27),(R Z7175 u16 16),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2712 113),Z4032⟩,⟨⟨Z366,(R (R Z5366 u84 84) u93 93),Z366,Z366⟩,⟨Z2017,(R Z7389 u16 16),Z2017,Z2017⟩,Z2942,(R Z4446 u90 90)⟩,⟨⟨(R Z749 u16 16),(R Z5732 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z2238 107),Z7683,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3359,(R (R Z4786 u84 84) u90 90)⟩,⟨⟨Z1138,(R Z6830 u30 30),Z1138,Z1138⟩,(R u49 Z2490 49),Z3680,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5197 u84 84) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u96 Z1675 96) u128 128),(R (R Z7237 u64 64) u128 128),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,Z2773,(R Z4100 u76 76)⟩,⟨⟨Z403,(R Z5457 u93 93),Z403,Z403⟩,⟨Z2066,(R Z7435 u30 30),Z2066,Z2066⟩,(R u107 Z3037 107),(R Z4538 u93 93)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5855,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z2299 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452,(R Z4836 u90 90)⟩,⟨⟨(R u87 Z1187 87),(R Z6921 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2522,Z3759,(R Z5022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5038 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1192 87),(R Z6928 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u49 Z2528 49),Z3764⟩,⟨⟨(R u1 Z206 1),Z5213,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1754 u38 38),(R Z7261 u30 30),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2778,(R Z4116 u76 76)⟩,⟨⟨(R u65 Z440 65),Z5477,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u102 Z2076 102),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R (R u124 Z3099 124) u128 128),Z4616⟩,⟨⟨Z906,(R Z6040 u16 16),Z906,Z906⟩,(R u45 Z2311 45),Z3462,(R Z4857 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5072 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1227 u32 32),Z6969,(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u49 Z2588 49),Z3847⟩,⟨⟨(R u102 Z286 102),(R Z5261 u93 93),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1856,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1856,Z1856⟩,(R u87 Z2831 87),(R Z4172 u78 78)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5602 u90 90) u93 93),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z2100,Z7574,Z2100,Z2100⟩,Z3189,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨Z1002,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1002,Z1002⟩,(R u45 Z2336 45),Z3519,(R (R Z4919 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5100 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1327,Z1327⟩,(R u124 Z2659 124),Z3884⟩,⟨⟨(R u87 Z336 87),(R (R Z5316 u84 84) u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u102 Z1982 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2867,(R Z4254 u84 84)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5643 u90 90),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u43 Z2213 43),Z7639,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3258 u128 128),(R Z4764 u78 78)⟩,⟨⟨Z1111,Z6781,Z1111,Z1111⟩,Z2435,Z3613,(R (R Z4947 u76 76) u84 84)⟩⟩,⟨⟨⟨Z158,(R Z5178 u78 78),Z158,Z158⟩,⟨(R u96 Z1608 96),(R Z7184 u16 16),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2720 113),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R Z378 u16 16),(R Z5384 u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z2043,Z7399,Z2043,Z2043⟩,(R u124 Z2975 124),(R Z4462 u90 90)⟩,⟨⟨Z775,(R Z5739 u93 93),Z775,Z775⟩,⟨(R u43 Z2244 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3380,(R Z4802 u93 93)⟩,⟨⟨Z1145,(R (R Z6873 u64 64) u128 128),Z1145,Z1145⟩,(R u113 Z2508 113),Z3707,(R (R Z4986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5050 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1198 87),Z6934,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u113 Z2549 113),Z3799⟩,⟨⟨(R u65 Z232 65),Z5218,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u102 Z1769 102),(R Z7293 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,Z2787,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z471,Z5493,Z471,Z471⟩,⟨Z2080,(R (R Z7488 u64 64) u128 128),Z2080,Z2080⟩,(R u45 Z3121 45),Z4666⟩,⟨⟨(R Z932 u84 84),(R Z6246 u16 16),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z2317 109),Z3467,Z4892⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5079 u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1241 96),Z6977,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2603 113),Z3868⟩,⟨⟨Z300,(R Z5266 u93 93),Z300,Z300⟩,⟨Z1876,(R Z7324 u16 16),Z1876,Z1876⟩,Z2841,(R Z4188 u78 78)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5607 u90 90) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7584,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3204,(R Z4742 u76 76)⟩,⟨⟨(R Z1065 u23 23),Z6717,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u109 Z2358 109),Z3545,(R (R Z4924 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5120 u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1477,(R (R Z7036 u64 64) u128 128),Z1477,Z1477⟩,(R u124 Z2668 124),(R Z3976 u76 76)⟩,⟨⟨Z348,(R Z5325 u84 84),Z348,Z348⟩,⟨(R u102 Z1990 102),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R Z2888 u128 128),(R Z4280 u84 84)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5649 u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z2222 43),(R Z7654 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3318,(R Z4773 u93 93)⟩,⟨⟨Z1127,(R (R Z6805 u64 64) u128 128),Z1127,Z1127⟩,(R (R Z2459 u16 16) u64 64),Z3635,(R (R Z4955 u76 76) u93 93)⟩⟩,⟨⟨⟨Z163,(R Z5185 u78 78),Z163,Z163⟩,⟨(R u96 Z1654 96),(R (R Z7201 u64 64) u128 128),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2749,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨Z390,(R Z5411 u84 84),Z390,Z390⟩,⟨Z2049,(R Z7414 u30 30),Z2049,Z2049⟩,(R u124 Z2986 124),(R Z4520 u93 93)⟩,⟨⟨(R u96 Z823 96),(R Z5745 u93 93),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u43 Z2251 43),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3393,Z4809⟩,⟨⟨(R u87 Z1176 87),(R Z6908 u30 30),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u113 Z2512 113),Z3715,(R (R Z5003 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5057 u78 78) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1214,Z6946,Z1214,Z1214⟩,(R u113 Z2553 113),Z3813⟩,⟨⟨Z261,(R Z5238 u90 90),Z261,Z261⟩,⟨Z1781,(R (R Z7298 u16 16) u30 30),Z1781,Z1781⟩,Z2818,(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z5498,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z2086 102),Z7507,(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u109 Z3143 109),Z4680⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u109 Z2325 109),Z3495,(R (R (R Z4905 u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5087 u78 78) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1255 27),(R Z6983 u30 30),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u113 Z2614 113),Z3876⟩,⟨⟨(R Z321 u23 23),Z5298,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1884,(R Z7330 u16 16),Z1884,Z1884⟩,Z2847,Z4220⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5623 u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2178,(R (R Z7611 u64 64) u128 128),Z2178,Z2178⟩,(R Z3208 u128 128),(R Z4749 u76 76)⟩,⟨⟨Z1096,Z6726,Z1096,Z1096⟩,(R u45 (R u43 Z2383 43) 45),Z3551,(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5125 u78 78) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,(R u49 Z2688 49),(R Z4000 u90 90)⟩,⟨⟨Z359,(R (R Z5347 u84 84) u90 90),Z359,Z359⟩,⟨Z1996,(R Z7373 u16 16),Z1996,Z1996⟩,(R u49 Z2902 49),(R (R Z4428 u90 90) u93 93)⟩,⟨⟨(R Z746 u16 16),(R Z5721 u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z2228 107),(R (R Z7666 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3352,Z4780⟩,⟨⟨Z1131,(R Z6820 u30 30),Z1131,Z1131⟩,Z2483,Z3652,(R Z4961 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5192 u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z7229 u30 30),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,Z2769,(R Z4088 u76 76)⟩,⟨⟨Z397,(R Z5439 u90 90),Z397,Z397⟩,⟨Z2057,Z7429,Z2057,Z2057⟩,(R u124 (R u107 Z3028 107) 124),(R Z4532 u93 93)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5752 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z2273 107),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3434,(R Z4832 u90 90)⟩,⟨⟨(R u87 Z1181 87),(R Z6918 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u113 Z2518 113),Z3739,(R (R Z5008 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5067 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1223 u23 23) u32 32),(R Z6962 u30 30),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,(R u113 Z2557 113),Z3826⟩,⟨⟨(R Z272 u38 38),(R Z5243 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1837,(R Z7304 u16 16),Z1837,Z1837⟩,(R u87 Z2823 87),(R Z4164 u78 78)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z5505,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z2091 102),Z7567,(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R (R Z3180 u30 30) u64 64),Z4708⟩,⟨⟨Z995,(R (R Z6446 u64 64) u128 128),Z995,Z995⟩,(R u45 Z2330 45),Z3501,(R (R Z4914 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5095 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z7002 u30 30),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,Z2647,Z3880⟩,⟨⟨Z331,Z5308,Z331,Z331⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7338 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2856,Z4240⟩,⟨⟨(R u45 Z628 45),(R Z5638 u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2205,Z7628,Z2205,Z2205⟩,(R Z3236 u64 64),(R Z4753 u78 78)⟩,⟨⟨Z1102,(R Z6766 u16 16),Z1102,Z1102⟩,(R u109 (R u107 Z2409 107) 109),Z3579,(R (R Z4937 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5144 u78 78) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1588,(R Z7176 u16 16),Z1588,Z1588⟩,(R u113 Z2713 113),Z4036⟩,⟨⟨Z369,(R (R Z5368 u84 84) u93 93),Z369,Z369⟩,⟨Z2018,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2018,Z2018⟩,Z2946,(R Z4447 u90 90)⟩,⟨⟨Z750,(R Z5734 u93 93),Z750,Z750⟩,⟨(R u107 Z2239 107),(R (R Z7684 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3372,(R Z4793 u84 84)⟩,⟨⟨Z1139,(R (R Z6838 u64 64) u128 128),Z1139,Z1139⟩,(R u49 Z2491 49),Z3683,(R (R (R Z4980 u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5203 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7239 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u102 Z2774 102),(R Z4102 u76 76)⟩,⟨⟨Z404,(R Z5458 u93 93),Z404,Z404⟩,⟨Z2067,(R (R Z7443 u64 64) u128 128),Z2067,Z2067⟩,(R u107 Z3042 107),(R Z4540 u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5856,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z2300 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454,(R Z4837 u90 90)⟩,⟨⟨(R u87 Z1188 87),(R (R Z6923 u16 16) u30 30),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u49 Z2523 49),Z3760,(R Z5023 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5040 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1193 87),(R Z6930 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u65 Z225 65),Z5215,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1755,(R Z7263 u30 30),Z1755,Z1755⟩,(R u102 Z2779 102),(R Z4120 u76 76)⟩,⟨⟨Z459,Z5479,Z459,Z459⟩,⟨(R u102 Z2077 102),(R (R Z7467 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3105,Z4620⟩,⟨⟨Z928,(R Z6234 u16 16),Z928,Z928⟩,(R u45 Z2312 45),Z3463,(R Z4858 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5073 u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u87 Z1229 87) 96),(R (R Z6970 u64 64) u128 128),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,(R u49 Z2590 49),Z3854⟩,⟨⟨(R u102 Z289 102),(R Z5262 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1862,(R Z7320 u16 16),Z1862,Z1862⟩,(R u87 Z2833 87),(R Z4176 u78 78)⟩,⟨⟨(R u107 Z551 107),(R (R Z5603 u90 90) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7576,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3191,(R Z4734 u76 76)⟩,⟨⟨Z1005,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1005,Z1005⟩,(R u45 Z2339 45),Z3521,(R (R Z4920 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5101 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1371 27),(R (R Z7015 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u124 Z2662 124),Z3885⟩,⟨⟨(R u87 Z340 87),(R Z5318 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u102 Z1985 102),(R (R Z7344 u16 16) u30 30),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2869,(R Z4256 u84 84)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5645 u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z2214 43),(R (R Z7642 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3260 u128 128),(R Z4766 u78 78)⟩,⟨⟨Z1114,Z6788,Z1114,Z1114⟩,(R Z2456 u64 64),Z3620,(R (R Z4948 u76 76) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z5181 u78 78),Z159,Z159⟩,⟨(R u87 Z1618 87),(R Z7185 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2725 113),(R Z4054 u76 76)⟩,⟨⟨Z380,(R Z5399 u84 84),Z380,Z380⟩,⟨Z2044,(R Z7402 u30 30),Z2044,Z2044⟩,Z2978,(R Z4464 u90 90)⟩,⟨⟨Z776,(R Z5741 u93 93),Z776,Z776⟩,⟨(R u43 Z2246 43),(R (R Z7711 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3382,Z4806⟩,⟨⟨Z1146,(R Z6901 u16 16),Z1146,Z1146⟩,(R u113 Z2509 113),Z3708,(R (R Z4987 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5052 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1199 87),(R Z6937 u30 30),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u113 Z2550 113),Z3800⟩,⟨⟨(R u65 Z237 65),Z5220,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u102 Z1770 102),(R Z7294 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,Z2795,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z472,Z5494,Z472,Z472⟩,⟨Z2081,Z7489,Z2081,Z2081⟩,(R u109 Z3134 109),Z4668⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z6248 u16 16),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u109 Z2320 109),Z3488,Z4893⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5083 u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1242 96),Z6978,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2604 113),Z3873⟩,⟨⟨Z309,(R Z5267 u93 93),Z309,Z309⟩,⟨Z1877,(R Z7325 u16 16),Z1877,Z1877⟩,Z2843,(R Z4202 u90 90)⟩,⟨⟨(R Z587 u16 16),(R Z5619 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3205 u128 128),(R Z4744 u76 76)⟩,⟨⟨(R u87 Z1071 87),Z6718,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u109 (R u102 Z2360 102) 109),Z3546,(R (R Z4926 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5121 u78 78) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1489 u30 30),(R Z7037 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u124 Z2671 124),(R Z3980 u78 78)⟩,⟨⟨Z353,(R Z5326 u84 84),Z353,Z353⟩,⟨(R u102 Z1991 102),(R (R Z7363 u16 16) u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R Z2890 u128 128),(R Z4292 u84 84)⟩,⟨⟨(R Z696 u30 30),(R Z5652 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z2223 43),(R Z7656 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3321,Z4775⟩,⟨⟨Z1128,Z6806,Z1128,Z1128⟩,(R (R Z2460 u16 16) u64 64),Z3637,(R Z4957 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z5186 u78 78),Z164,Z164⟩,⟨(R u96 (R u92 Z1656 92) 96),Z7215,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,(R Z2757 u38 38),(R (R Z4072 u76 76) u90 90)⟩,⟨⟨Z391,(R (R Z5432 u90 90) u93 93),Z391,Z391⟩,⟨Z2054,Z7419,Z2054,Z2054⟩,Z2989,(R Z4526 u93 93)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5746 u93 93),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u107 Z2269 107),(R Z7778 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3395,Z4811⟩,⟨⟨(R u87 Z1177 87),Z6913,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u113 Z2513 113),Z3716,(R (R Z5005 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5058 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1217,Z6947,Z1217,Z1217⟩,(R u113 Z2554 113),Z3816⟩,⟨⟨Z268,(R Z5240 u90 90),Z268,Z268⟩,⟨(R u43 Z1789 43),(R Z7299 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2820 87),(R (R Z4146 u78 78) u93 93)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5501,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u102 Z2087 102),(R Z7531 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u109 Z3145 109),Z4692⟩,⟨⟨Z990,(R Z6314 u30 30),Z990,Z990⟩,(R u109 Z2326 109),Z3496,(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5089 u78 78) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z6988,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,(R u113 Z2616 113),Z3877⟩,⟨⟨(R Z323 u23 23),Z5301,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1887,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1887,Z1887⟩,Z2850,Z4228⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5632 u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2202,Z7614,Z2202,Z2202⟩,(R Z3210 u128 128),(R Z4750 u76 76)⟩,⟨⟨Z1098,Z6752,Z1098,Z1098⟩,(R u45 (R u43 Z2393 43) 45),Z3572,(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5126 u78 78) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1572,(R Z7173 u16 16),Z1572,Z1572⟩,(R u49 Z2694 49),(R Z4006 u93 93)⟩,⟨⟨Z363,(R (R Z5348 u84 84) u90 90),Z363,Z363⟩,⟨Z2006,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2006,Z2006⟩,(R u113 Z2924 113),(R Z4444 u90 90)⟩,⟨⟨(R Z747 u16 16),(R Z5723 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z2229 107),Z7669,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3353,Z4783⟩,⟨⟨Z1132,Z6821,Z1132,Z1132⟩,(R Z2484 u128 128),Z3654,(R Z4962 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5193 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u96 Z1665 96),Z7230,(R u96 Z1665 96),(R u96 Z1665 96)⟩,Z2771,(R Z4096 u76 76)⟩,⟨⟨Z400,(R Z5441 u90 90),Z400,Z400⟩,⟨Z2058,Z7430,Z2058,Z2058⟩,(R u124 (R u107 Z3031 107) 124),(R Z4534 u93 93)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7792 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3436,(R Z4833 u90 90)⟩,⟨⟨(R u87 Z1184 87),(R Z6919 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u113 Z2520 113),Z3756,(R (R Z5010 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5068 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1224 u23 23),Z6964,(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R u113 Z2558 113),Z3829⟩,⟨⟨(R Z273 u38 38),(R Z5245 u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1849,(R Z7305 u16 16),Z1849,Z1849⟩,Z2827,(R Z4166 u78 78)⟩,⟨⟨Z512,Z5508,Z512,Z512⟩,⟨Z2092,(R Z7569 u30 30),Z2092,Z2092⟩,(R (R Z3181 u30 30) u64 64),Z4716⟩,⟨⟨Z996,(R Z6458 u30 30),Z996,Z996⟩,(R u45 Z2332 45),Z3505,(R (R Z4915 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5096 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R Z7003 u30 30),Z1315,Z1315⟩,(R Z2649 u60 60),Z3881⟩,⟨⟨(R u87 Z332 87),Z5309,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u102 Z1973 102),(R Z7339 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2859,Z4246⟩,⟨⟨(R u45 Z634 45),(R Z5639 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2206,(R (R Z7629 u64 64) u128 128),Z2206,Z2206⟩,Z3237,(R (R Z4755 u78 78) u90 90)⟩,⟨⟨Z1105,(R Z6773 u16 16),Z1105,Z1105⟩,(R u109 (R u107 Z2419 107) 109),Z3589,(R (R (R Z4939 u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5146 u78 78) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z1591 27),(R Z7177 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2714 113),Z4042⟩,⟨⟨Z372,(R (R Z5369 u84 84) u93 93),Z372,Z372⟩,⟨Z2020,(R Z7392 u16 16),Z2020,Z2020⟩,Z2965,(R Z4450 u90 90)⟩,⟨⟨Z755,(R Z5736 u93 93),Z755,Z755⟩,⟨(R u107 Z2240 107),(R (R Z7687 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3373,(R Z4794 u84 84)⟩,⟨⟨Z1140,(R Z6848 u30 30),Z1140,Z1140⟩,(R u49 Z2495 49),Z3684,(R (R Z4982 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5204 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7240,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2775,(R Z4104 u76 76)⟩,⟨⟨Z405,(R Z5459 u93 93),Z405,Z405⟩,⟨Z2068,(R Z7453 u30 30),Z2068,Z2068⟩,(R u124 (R u92 Z3087 92) 124),Z4600⟩,⟨⟨Z894,Z5865,Z894,Z894⟩,⟨(R u45 Z2301 45),(R (R Z7811 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456,(R Z4850 u93 93)⟩,⟨⟨(R u87 Z1189 87),(R Z6924 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u49 Z2525 49),Z3761,(R Z5024 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5042 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1195 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u65 Z226 65),Z5216,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1756 u38 38),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u102 Z2780 102),(R Z4122 u78 78)⟩,⟨⟨Z460,Z5480,Z460,Z460⟩,⟨(R u102 Z2078 102),(R (R Z7473 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R u45 Z3108 45),Z4652⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z6236 u16 16),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,(R u109 Z2315 109),Z3464,Z4870⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 (R u87 Z1235 87) 96),(R Z6973 u30 30),(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,(R u49 Z2591 49),Z3861⟩,⟨⟨(R u102 Z292 102),(R Z5263 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1866,(R Z7321 u16 16),Z1866,Z1866⟩,Z2834,(R Z4182 u78 78)⟩,⟨⟨(R u107 Z556 107),(R (R Z5604 u90 90) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7577 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3193,(R (R Z4738 u76 76) u90 90)⟩,⟨⟨Z1008,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1008,Z1008⟩,(R u109 Z2356 109),Z3524,(R (R Z4921 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5116 u78 78) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1377 27),Z7032,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u124 Z2665 124),Z3886⟩,⟨⟨(R u87 Z343 87),(R Z5321 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u102 Z1988 102),(R Z7345 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2872,(R (R Z4264 u84 84) u90 90)⟩,⟨⟨(R Z693 u16 16),(R Z5646 u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z2216 43),(R Z7652 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3261 u128 128),(R Z4767 u78 78)⟩,⟨⟨Z1123,Z6794,Z1123,Z1123⟩,(R Z2457 u16 16),Z3632,(R (R Z4950 u76 76) u84 84)⟩⟩,⟨⟨⟨Z160,(R Z5182 u78 78),Z160,Z160⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,(R u113 Z2726 113),(R Z4056 u76 76)⟩,⟨⟨Z384,(R Z5408 u84 84),Z384,Z384⟩,⟨Z2046,Z7406,Z2046,Z2046⟩,(R u124 Z2983 124),(R Z4466 u90 90)⟩,⟨⟨(R u96 Z811 96),(R Z5742 u93 93),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u43 Z2247 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3388,Z4807⟩,⟨⟨Z1147,Z6904,Z1147,Z1147⟩,(R u113 Z2510 113),Z3710,(R (R Z4989 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5053 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,Z6942,Z1201,Z1201⟩,(R u113 Z2551 113),Z3810⟩,⟨⟨(R u65 Z239 65),Z5221,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1771,(R Z7295 u16 16),Z1771,Z1771⟩,Z2815,(R Z4132 u78 78)⟩,⟨⟨Z475,Z5495,Z475,Z475⟩,⟨Z2083,Z7497,Z2083,Z2083⟩,(R u109 Z3137 109),Z4674⟩,⟨⟨(R Z934 u90 90),(R Z6261 u16 16),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u109 Z2323 109),Z3489,Z4897⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5084 u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1247 96),Z6980,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2605 113),Z3874⟩,⟨⟨Z315,Z5284,Z315,Z315⟩,⟨Z1879,(R Z7327 u16 16),Z1879,Z1879⟩,Z2844,(R Z4210 u93 93)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5620 u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2155,(R Z7601 u30 30),Z2155,Z2155⟩,(R Z3206 u128 128),(R Z4745 u76 76)⟩,⟨⟨(R Z1093 u93 93),Z6719,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u109 Z2361 109),Z3547,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5122 u78 78) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1490 u30 30),(R Z7044 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2677 u84 84),Z3984⟩,⟨⟨Z354,(R (R (R Z5341 u84 84) u90 90) u93 93),Z354,Z354⟩,⟨(R u102 Z1993 102),(R (R Z7368 u16 16) u30 30),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R Z2891 u128 128),(R Z4296 u84 84)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5718 u93 93),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z2224 43),(R Z7658 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3322,Z4777⟩,⟨⟨Z1129,(R Z6809 u30 30),Z1129,Z1129⟩,Z2479,Z3639,(R Z4959 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z5188 u78 78),Z166,Z166⟩,⟨(R u96 (R u92 Z1657 92) 96),Z7223,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,Z2762,(R (R Z4078 u76 76) u93 93)⟩,⟨⟨Z392,(R Z5437 u90 90),Z392,Z392⟩,⟨Z2055,(R (R Z7422 u64 64) u128 128),Z2055,Z2055⟩,(R Z2997 u90 90),(R Z4528 u93 93)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5748 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z2270 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432,Z4812⟩,⟨⟨(R u87 Z1178 87),(R (R Z6916 u64 64) u128 128),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u113 Z2515 113),Z3722,(R (R Z5006 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5060 u78 78) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1220,Z6954,Z1220,Z1220⟩,(R u113 Z2555 113),Z3817⟩,⟨⟨(R Z270 u38 38),(R Z5241 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u107 Z1815 107),(R Z7300 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2821,(R (R Z4148 u78 78) u93 93)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z5502,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u102 Z2089 102),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z3153 u93 93),Z4702⟩,⟨⟨Z992,(R (R Z6346 u64 64) u128 128),Z992,Z992⟩,(R u109 Z2327 109),Z3498,(R (R (R Z4908 u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5091 u78 78) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R Z6991 u64 64) u128 128),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,(R u113 Z2617 113),Z3878⟩,⟨⟨Z328,Z5303,Z328,Z328⟩,⟨Z1890,(R Z7332 u16 16),Z1890,Z1890⟩,Z2852,Z4232⟩,⟨⟨Z618,(R Z5634 u90 90),Z618,Z618⟩,⟨Z2203,(R (R Z7617 u64 64) u128 128),Z2203,Z2203⟩,(R Z3232 u64 64),(R Z4751 u78 78)⟩,⟨⟨Z1099,Z6761,Z1099,Z1099⟩,(R u45 (R u43 Z2394 43) 45),Z3574,(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5142 u78 78) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1584 27),(R Z7174 u16 16),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2708 113),(R Z4008 u93 93)⟩,⟨⟨Z365,(R (R Z5351 u84 84) u90 90),Z365,Z365⟩,⟨Z2008,(R Z7388 u16 16),Z2008,Z2008⟩,(R u113 Z2928 113),(R Z4445 u90 90)⟩,⟨⟨(R Z748 u16 16),(R Z5724 u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z2230 107),(R (R Z7672 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357,(R Z4784 u84 84)⟩,⟨⟨Z1133,Z6824,Z1133,Z1133⟩,(R Z2485 u128 128),Z3656,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5195 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 (R u92 Z1668 92) 96),Z7234,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,(R u102 Z2772 102),(R Z4098 u76 76)⟩,⟨⟨Z402,(R Z5442 u90 90),Z402,Z402⟩,⟨Z2059,(R (R Z7433 u64 64) u128 128),Z2059,Z2059⟩,(R u124 (R u107 Z3033 107) 124),(R Z4536 u93 93)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3451,(R Z4834 u90 90)⟩,⟨⟨(R u87 Z1186 87),(R Z6920 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u113 Z2521 113),Z3758,(R (R Z5011 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5069 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1225 u23 23) u32 32),Z6966,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,(R u49 Z2576 49),Z3830⟩,⟨⟨(R u102 Z277 102),(R Z5246 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1850,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1850,Z1850⟩,(R u87 Z2828 87),(R Z4168 u78 78)⟩,⟨⟨(R u43 Z519 43),(R (R Z5599 u90 90) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2094,Z7571,Z2094,Z2094⟩,(R (R Z3182 u30 30) u64 64),Z4720⟩,⟨⟨Z999,(R Z6586 u30 30),Z999,Z999⟩,(R u45 Z2333 45),Z3506,(R (R Z4916 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5097 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R Z7005 u30 30),Z1316,Z1316⟩,(R Z2650 u60 60),Z3882⟩,⟨⟨(R u87 Z334 87),Z5312,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u102 Z1979 102),(R Z7340 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2864 u64 64),Z4248⟩,⟨⟨(R u109 Z657 109),(R Z5641 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z2210 43),(R (R Z7632 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3248,(R (R Z4757 u78 78) u93 93)⟩,⟨⟨Z1107,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1107,Z1107⟩,(R u109 (R u107 Z2420 107) 109),Z3591,(R (R (R Z4941 u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5147 u78 78) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u87 Z1606 87) 96),(R (R Z7179 u16 16) u30 30),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,(R u113 Z2718 113),Z4048⟩,⟨⟨(R Z375 u16 16),(R (R Z5371 u84 84) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z2021,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2021,Z2021⟩,Z2971,(R Z4452 u90 90)⟩,⟨⟨Z773,(R Z5737 u93 93),Z773,Z773⟩,⟨(R u107 Z2241 107),(R Z7697 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3375,(R Z4795 u84 84)⟩,⟨⟨Z1143,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1143,Z1143⟩,(R u113 Z2506 113),Z3688,(R (R Z4984 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5209 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7247 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u102 Z2776 102),(R Z4106 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z5460 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2069,(R Z7457 u30 30),Z2069,Z2069⟩,(R u124 (R u92 Z3093 92) 124),Z4604⟩,⟨⟨Z901,Z5868,Z901,Z901⟩,⟨(R u45 Z2306 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3458,(R Z4853 u93 93)⟩,⟨⟨(R u87 Z1190 87),(R Z6925 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u49 Z2526 49),Z3762,(R Z5025 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18249 ok18249)
