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
private def s29952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 9003083079038570184784) (lf 57349)) (node (lf 100617059377319) (lf 7084333437505344225310) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575931) (lf 1004403882979688484) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 8781442902787499622436) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370119) (lf 13087522846) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167055019) (lf 7822257249148155150376) (lf 129205167055019) (lf 129205167055019)) (node (lf 954873085387358340) (lf 129757338239036) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726091) (lf 1062940778772791334) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 756683907336044560) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 927847081589604404) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 828737102253850632) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147447) (lf 7674674293757002055728) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007061) (lf 7084333434206809341976) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107957911) (lf 927847081589702720) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 6493992585651732906004) (lf 2023641) (lf 2023641)) (node (lf 3522841) (lf 8560145035292481929272) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 7084369466302363254814) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405495) (lf 1004399485335765034) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315693637) (lf 8781478931584518651940) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 13087752250) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 927833890268758056) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 639585917903945736) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143362735) (lf 8781442906086034505770) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 11879456905) (lf 7822239221555506102288) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912512144) (lf 1008922871206674484) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750412361) (lf 9445588724443871952904) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056379) (lf 9002866888664269963312) (lf 2056379) (lf 2056379))) (node (node (lf 12550627475) (lf 7084369463003828371480) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 8265069196502723313736) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 6789203541226405904404) (lf 5973385241) (lf 5973385241)) (node (lf 3260711) (lf 1044939574134423612) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 1098994318964588586) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7674728330355460833316) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 1008922877850550356) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585063) (lf 6863008546213539004462) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906181) (lf 8560027915313891016712) (lf 128107668906181) (lf 128107668906181)) (node (lf 8657936489) (lf 1062942977796046890) (lf 8657936489) (lf 8657936489))) (node (node (lf 10182981059645083369476) (lf 109960827043856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638579221) (lf 8265042165009354391606) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085524113) (lf 738668408241160206) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248821441) (lf 7674674294856513683506) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362330137) (lf 864774699392434200) (lf 4362330137) (lf 4362330137)) (node (lf 94298575369917379513745432) (lf 13825409102) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 680011) (lf 1098959680723976212) (lf 680011) (lf 680011)) (node (lf 3522871) (lf 1062977062656868412) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 8264925063722461151272) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231119024) (lf 122607895019576) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047028777) (lf 765703200144965670) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938927759) (lf 684626316250775568) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904783) (lf 1008901982096457774) (lf 105015105904783) (lf 105015105904783)) (node (lf 1053955576127045770) (lf 7231889363602151653384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 9445669807928862441514) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546515) (lf 6862900447727854010392) (lf 10671546515) (lf 10671546515)) (node (lf 64325524299797) (lf 900822188109135930) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974708232082422267924) (lf 828740400788733966) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260681) (lf 9002947954557074407474) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 34638710399027) (lf 950349690858405902) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 7010528450110397169700) (lf 778319) (lf 778319)) (node (lf 3227973) (lf 9445777905315035807806) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 9445795942803289505896) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 95668115193886) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 950373881590972452) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 801730897652367396) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 1008913530189774888) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344099466) (lf 864783492532666408) (lf 128655344099466) (lf 128655344099466)) (node (lf 1630279) (lf 140752454680636) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 8707718977986822127654) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473615) (lf 7600842263873569800208) (lf 3288473615) (lf 3288473615)) (node (lf 532529) (lf 12885426228) (lf 532529) (lf 532529)) (node (lf 131405532717255) (lf 9445561702846107680776) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926621122617) (lf 9445561724836340236336) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 972878684850667668) (lf 783709906099617816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802505339063) (lf 12885524544) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 7010501419716539875348) (lf 1728663) (lf 1728663)) (node (lf 3244321) (lf 8560226100085774745656) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 8264961087021922041886) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 122606955495466) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 882795691481989156) (lf 6778560549) (lf 6778560549))) (node (node (lf 1269899) (lf 13087801408) (lf 1269899) (lf 1269899)) (node (lf 34637904994343) (lf 1008898683561574440) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259970569) (lf 8781289765007005958152) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 7674647268860702900266) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 936845489248256136) (lf 7822257235954015617040) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 32439284424723) (lf 15033172020) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465169) (lf 9445615746041636225032) (lf 5436465169) (lf 5436465169)) (node (lf 17249034477) (lf 8707800048277673082928) (lf 17249034477) (lf 17249034477))) (node (node (lf 1302559) (lf 819738703118647320) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 1008916275747618888) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 8707664924895688933396) (lf 8120901705) (lf 8120901705)) (node (lf 3162411) (lf 1153025966801928252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 1008893184392658974) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592305) (lf 116010288382000) (lf 4362592305) (lf 4362592305)) (node (lf 6912794663) (lf 8707800041680603316260) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 123158389522528) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 7084387489496965791790) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107132035209) (lf 9445471630853560107016) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657936433) (lf 7674701312056231444522) (lf 8657936433) (lf 8657936433))) (node (node (lf 10268876933) (lf 9664299024) (lf 10268876933) (lf 10268876933)) (node (lf 64325524299827) (lf 12214435894) (lf 64325524299827) (lf 64325524299827)) (node (lf 123159329702032) (lf 9445471634152094990350) (lf 123159329702032) (lf 123159329702032)) (node (lf 3219847) (lf 855781789896507442) (lf 3219847) (lf 3219847))) (node (node (lf 6510092319) (lf 8265042148516679974936) (lf 6510092319) (lf 6510092319)) (node (lf 94300641436780481642561560) (lf 15033368672) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1826971) (lf 6272640672762163413028) (lf 1826971) (lf 1826971)) (node (lf 3359035) (lf 1071986461069115452) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926016521) (lf 107212048007184) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521225897) (lf 864783491727261736) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 1044957721445335096) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 7674638259462424887334) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955787) (lf 711647909451644944) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746023) (lf 864791188308672564) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531386436) (lf 8781415865796572561416) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007157) (lf 9003074050948594499626) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 7822131139562495524888) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 1008908577555447866) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 882783596854083598) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211535) (lf 9445795913116475555890) (lf 3211535) (lf 3211535))) (node (node (lf 11275640964) (lf 756691602306826270) (lf 11275640964) (lf 11275640964)) (node (lf 34638576115755) (lf 116008006680590) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826975) (lf 8707628904894762926116) (lf 1826975) (lf 1826975)) (node (lf 3408201) (lf 8707800059272789360708) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 819750800968704134) (lf 900806791724957726) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35738356211743) (lf 1062965521542905892) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 8781451909986754379812) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 107215269134388) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315267627) (lf 864783495485456424) (lf 7315267627) (lf 7315267627)) (node (lf 13490512007) (lf 1071979320820219984) (lf 13490512007) (lf 13490512007)) (node (lf 893005) (lf 6567833617236861780010) (lf 893005) (lf 893005))) (node (node (lf 5435957257) (lf 819734300642934800) (lf 5435957257) (lf 5435957257)) (node (lf 4362477585) (lf 13422362676) (lf 4362477585) (lf 4362477585)) (node (lf 8191291231262545068174) (lf 1044909887320457224) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950943288) (lf 1044931877553012784) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959676955) (lf 900803493190074392) (lf 3959676955) (lf 3959676955)) (node (lf 135801968418983) (lf 116561118134336) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 9445471637450629873684) (lf 2023623) (lf 2023623)) (node (lf 3195173) (lf 8707908139066776682552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 837756397210255390) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911243935) (lf 950373881993625642) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241445) (lf 1071946878650122276) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 837765192095268910) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877768) (lf 6272631650169745866760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976913) (lf 8560118005998136262698) (lf 7449976913) (lf 7449976913))) (node (node (lf 10134659219) (lf 864770298393133072) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 7822257256844736544822) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 9002947931467330224136) (lf 6510223437) (lf 6510223437)) (node (lf 17181917420) (lf 8707908134668730171440) (lf 17181917420) (lf 17181917420))) (node (node (lf 105014032031887) (lf 7822257240352062128152) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279136281) (lf 13825065036) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 7674674278363839266836) (lf 14564368585) (lf 14564368585)) (node (lf 3309867) (lf 1071964470836232252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 8265096195010743402526) (lf 97318121824393) (lf 97318121824393)) (node (lf 8657575997) (lf 1044951123838697520) (lf 8657575997) (lf 8657575997)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723245044590043142) (lf 6198790635077291409424) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 8265006131814288850990) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 747672308961034248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047094321) (lf 7674728333653995716650) (lf 7047094321) (lf 7047094321))) (node (node (lf 1237015) (lf 954842293893496848) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 1008906380142968886) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 6494019603950962294798) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 1062947375842558002) (lf 3318163) (lf 3318163))) (node (node (lf 6510092305) (lf 954846689524023320) (lf 6510092305) (lf 6510092305)) (node (lf 106115288604825) (lf 1004403881100640264) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 7674593222366639472676) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1153052355081388092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 954855485616848936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1613893) (lf 116011227922492) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 8560090982201348735014) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198697607) (lf 7600770206279531741200) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781505959783715651750) (lf 100063611633716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 7010555456314998652936) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 7231925414389403238448) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3825410069) (lf 756688303771942936) (lf 3825410069) (lf 3825410069)) (node (lf 31339772698647) (lf 954865383637680186) (lf 31339772698647) (lf 31339772698647)) (node (lf 729159) (lf 1071934784022216718) (lf 729159) (lf 729159)) (node (lf 3358995) (lf 882806686598266936) (lf 3358995) (lf 3358995))) (node (node (lf 15302172804) (lf 7600815249972386922526) (lf 15302172804) (lf 15302172804)) (node (lf 138001528610987) (lf 950352989795991572) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709958062288) (lf 6567833613938326896676) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391821) (lf 9003074065242245660740) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1008893184392462366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638576082975) (lf 1004399485067329574) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 7010591500505180471332) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379382255801213173892) (lf 1597492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042149) (lf 8265042157312772997160) (lf 4094042149) (lf 4094042149)) (node (lf 8486430125394151096454) (lf 1153049062921994344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 7231916403891613597738) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 954842291477315600) (lf 14026940559) (lf 14026940559)) (node (lf 106114751733905) (lf 622644) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 1152996279987961864) (lf 1712209) (lf 1712209)) (node (lf 113643749955257345633878072) (lf 1153018270220517424) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1532059) (lf 1008889885857579032) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925158) (lf 927851479636213832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 765693304540315668) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 9445795916415010439224) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 57728185999397) (lf 102265185058846) (lf 57728185999397) (lf 57728185999397)) (node (lf 864796144299327646) (lf 1062965521945559082) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443547845) (lf 8560145024297365651492) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187973) (lf 13087211596) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 927837185984856110) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912455614601) (lf 738665109706276872) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 855777391849996330) (lf 7449944113) (lf 7449944113))) (node (node (lf 46732801155093) (lf 900799095412162576) (lf 46732801155093) (lf 46732801155093)) (node (lf 133053390676114) (lf 7822284278442500816950) (lf 133053390676114) (lf 133053390676114)) (node (lf 6510223377) (lf 666610814203101198) (lf 6510223377) (lf 6510223377)) (node (lf 8658034785) (lf 8781713125362212110384) (lf 8658034785) (lf 8658034785))) (node (node (lf 999903581552459918) (lf 864774696439644184) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524279119897) (lf 15033172044) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564270233) (lf 936830091722719252) (lf 14564270233) (lf 14564270233)) (node (lf 3391797) (lf 1062963868517138492) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744825) (lf 1062972119417978928) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 9003074047650059616292) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 7379382255796850196496) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403519221903) (lf 1008901980485681198) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663051) (lf 8781397851398063046664) (lf 1663051) (lf 1663051)) (node (lf 13577380159482652917808) (lf 8560226092389193351210) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10268893331) (lf 9664659472) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864357) (lf 864793388137316410) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8560081961807954444302) (lf 64327135043605) (lf 64327135043605)) (node (lf 3547567) (lf 8707718984583891894322) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 8265069170114444247064) (lf 303139) (lf 303139)) (node (lf 101717040758936) (lf 950373879711924232) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510321749) (lf 6494019616045590200356) (lf 6510321749) (lf 6510321749)) (node (lf 3522881) (lf 8707800055974254477374) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432583) (lf 900827138461597726) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 7822239234749645635624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115943859833552900) (lf 122609505796156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742763) (lf 855775192826740774) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 86871082516496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1008908577555300404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 801715504489578504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662549) (lf 9445534703238575964208) (lf 16443662549) (lf 16443662549))) (node (node (lf 84122774184073) (lf 8264898033328603856920) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 12483231802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 8707800029585975410702) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3375385) (lf 1071957873766400056) (lf 3375385) (lf 3375385))) (node (node (lf 88859811120685952419553314) (lf 92369580261406) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126004372998078618) (lf 950356289404665892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 7231916400593078714404) (lf 843877) (lf 843877)) (node (lf 3440975) (lf 9445777915210640457808) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 9445804936808404729936) (lf 90117)) (node (lf 96218610196615) (lf 7379481342685233922078) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094124085) (lf 116009483075620) (lf 4094124085) (lf 4094124085)) (node (lf 1925349) (lf 9002803831672416895012) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111943) (lf 107213658423336) (lf 110512261111943) (lf 110512261111943)) (node (lf 102266259726474) (lf 8264979106917989695528) (lf 102266259726474) (lf 102266259726474)) (node (lf 1026930679425286276) (lf 130856044576828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1071947978161750054) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973577) (lf 8264898028930557345808) (lf 1140973577) (lf 1140973577)) (node (lf 4362477615) (lf 954868679756480564) (lf 4362477615) (lf 4362477615)) (node (lf 131405666967751) (lf 7674674271766769500168) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880247) (lf 8560118009296671146032) (lf 16577880247) (lf 16577880247))) (node (node (lf 119309428007049) (lf 7379481339386699038744) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669491) (lf 954868679756578880) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 6567779561946705330196) (lf 1777815) (lf 1777815)) (node (lf 3359007) (lf 8707718987882426777656) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 7379517371482252951582) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405487) (lf 950357389318963242) (lf 106115691405487) (lf 106115691405487)) (node (lf 7315693605) (lf 9002839860469435924516) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 1008913531800387648) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 113260972589096) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 7010402333927667777544) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877774) (lf 9002803834970951778346) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14026940553) (lf 8264961079325340647440) (lf 14026940553) (lf 14026940553)) (node (lf 105564995911824) (lf 116556286296116) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465225) (lf 7674728314962298044424) (lf 5436465225) (lf 5436465225)) (node (lf 16846315707) (lf 7674728336952530599984) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 7379517368183718068248) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558581) (lf 113263120072776) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 801722101559345172) (lf 6510288969) (lf 6510288969)) (node (lf 3309863) (lf 1062953972912341052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 7822320294045380313118) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260921) (lf 1153037514493132842) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449944167) (lf 8560172045895129923620) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 14227767331) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049777679) (lf 7084369475098456277038) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 8707601867903835865096) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726417) (lf 1071950177185005610) (lf 7315726417) (lf 7315726417))) (node (node (lf 10182981059645284720644) (lf 927820693310636048) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64325255864371) (lf 109963377180726) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329751240) (lf 7674584203072756809742) (lf 123159329751240) (lf 123159329751240)) (node (lf 17248813248) (lf 8707691962986127622194) (lf 17248813248) (lf 17248813248))) (node (node (lf 6509813785) (lf 105563317338136) (lf 6509813785) (lf 6509813785)) (node (lf 94300641436780481776877608) (lf 1008922872817385556) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 104576584825608356753915930) (lf 1153002877057728532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178809) (lf 1071984262045827132) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40134925950981) (lf 878285499884830736) (lf 40134925950981) (lf 40134925950981)) (node (lf 128105521160357) (lf 783718702192640040) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441922744) (lf 855785089840693304) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500509225) (lf 8707628905994274553894) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 83572547584016) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746027) (lf 123156980039726) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928820162629) (lf 7674611221371986198536) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 8707908131370195288106) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 7084261376612771282968) (lf 12282159251) (lf 12282159251)) (node (lf 64324987297813) (lf 109963645616186) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 8707691943194918322190) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293449) (lf 9445669812326908952626) (lf 3293449) (lf 3293449))) (node (node (lf 3557105701) (lf 1008889887468552216) (lf 3557105701) (lf 3557105701)) (node (lf 34638710399019) (lf 950352989393338382) (lf 34638710399019) (lf 34638710399019)) (node (lf 778271) (lf 7231889378995314442276) (lf 778271) (lf 778271)) (node (lf 3260741) (lf 9003074061943710777406) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 9445831971600308535400) (lf 1106053)) (node (lf 127004935774343) (lf 819741997224329246) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356244527) (lf 1004417077119418404) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 7010564478907416199204) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 1008913530592428078) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944579064422538) (lf 7600923341861002149928) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5302198343) (lf 1071972722542493758) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 8560226090190170095654) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957263) (lf 8264925050528321617936) (lf 5435957263) (lf 5435957263)) (node (lf 401425) (lf 109956263641140) (lf 401425) (lf 401425)) (node (lf 113813078204559) (lf 855758700152324104) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077753) (lf 855780690384879664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969822186296669536392) (lf 95667712540696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107859607) (lf 8265069192104676802624) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 7674584206371291693076) (lf 1827015) (lf 1827015)) (node (lf 3277089) (lf 8707800052675719594040) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 819742001653530654) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691307167) (lf 950363986388828202) (lf 106115691307167) (lf 106115691307167)) (node (lf 15906709733) (lf 936838887815741476) (lf 15906709733) (lf 15906709733))) (node (node (lf 1400971) (lf 109964249628744) (lf 1400971) (lf 1400971)) (node (lf 26941189316623) (lf 123156577386536) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 666607515668217864) (lf 57729796874249) (lf 57729796874249)) (node (lf 1076488969238724782) (lf 8707664936990316838954) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 8264979093723850162192) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 983092) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395977) (lf 8560226073697495678984) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332141) (lf 8781587024572645507120) (lf 16846332141) (lf 16846332141))) (node (node (lf 2080563215) (lf 100065759117336) (lf 2080563215) (lf 2080563215)) (node (lf 35737953558553) (lf 123158724870216) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 9002812830075578630164) (lf 5973286937) (lf 5973286937)) (node (lf 3195179) (lf 936856480001851452) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 86869472280606) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 122607358148656) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040927463) (lf 8781587017975575740452) (lf 16040927463) (lf 16040927463))) (node (node (lf 81604190059559036492267526) (lf 15033983072) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 8264979110216524578862) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 6494001586253917896712) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315529777) (lf 8560145027595900534826) (lf 7315529777) (lf 7315529777))) (node (node (lf 14295441557) (lf 8265069165716397735952) (lf 14295441557) (lf 14295441557)) (node (lf 29140480991253) (lf 113261912113206) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 747675607495917582) (lf 696403) (lf 696403)) (node (lf 3252619) (lf 882803388063383602) (lf 3252619) (lf 3252619))) (node (node (lf 4362280977) (lf 900803496411463704) (lf 4362280977) (lf 4362280977)) (node (lf 106115288719529) (lf 950349690455752712) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 6494001601647080685604) (lf 1728715) (lf 1728715)) (node (lf 3244351) (lf 1099008059235991612) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926082057) (lf 1008913528579162128) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 900812289283096616) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 1062972119954849848) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 8560081975002093977638) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113811198697611) (lf 6862900443329807499280) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 100060658843700) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285802504266) (lf 9445498652451324379144) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66528306159669) (lf 9445795908718429044778) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6715326495144419672198) (lf 8264852997332330070040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930803) (lf 102262635069498) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098997070630109332) (lf 936826793187835918) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244303) (lf 9003083062545895768114) (lf 3244303) (lf 3244303))) (node (node (lf 15302197413) (lf 7084306415907579953182) (lf 15302197413) (lf 15302197413)) (node (lf 94905178124558541550600218) (lf 950363984509779982) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8781415881189735350308) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 9445669822222513602628) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1035927981531660455) (lf 86866519293982) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 35738356146207) (lf 1062972118612672548) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 9002812838871671652388) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 109964249595956) (lf 110512261177481) (lf 110512261177481)) (node (lf 4093992997) (lf 105564391079976) (lf 4093992997) (lf 4093992997)) (node (lf 15503843527) (lf 1153044114113036368) (lf 15503843527) (lf 15503843527)) (node (lf 15906717924) (lf 6789194546121779052586) (lf 15906717924) (lf 15906717924))) (node (node (lf 5436219409) (lf 837748699420852240) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783081) (lf 113254932774964) (lf 106114751783081) (lf 106114751783081)) (node (lf 8781650092566125297806) (lf 1062924286098374664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445950812216) (lf 1062946276330930224) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302683) (lf 83567984410648) (lf 1302683) (lf 1302683)) (node (lf 105015642742935) (lf 1008911877701107776) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 747678906030800916) (lf 1630359) (lf 1630359)) (node (lf 3227941) (lf 9445777902016500924472) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 7822257243650597011486) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015642808479) (lf 1004417077522071594) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443613413) (lf 1098968476816998436) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 113262784528460) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743847) (lf 864786790262145070) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485861384) (lf 6493992579054663139336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976881) (lf 8707691958588081111082) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013707411) (lf 8265006115321614434320) (lf 12013707411) (lf 12013707411)) (node (lf 102266796662930) (lf 8264979114614571089974) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436448785) (lf 8707908112678497615880) (lf 5436448785) (lf 5436448785)) (node (lf 16779215084) (lf 8781695110963702595632) (lf 16779215084) (lf 16779215084))) (node (node (lf 105014031999119) (lf 8264979098121896673304) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953542169) (lf 1008922871206674508) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 9002839851673342902292) (lf 14564368537) (lf 14564368537)) (node (lf 3195187) (lf 1098986069003108412) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289447) (lf 954849990474891294) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362543153) (lf 1044957720908464176) (lf 4362543153) (lf 4362543153)) (node (lf 16577847527) (lf 8781695104366632828964) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044522893318) (lf 684626311687372816) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221927) (lf 864786794020339758) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262138234951729288) (lf 7674593206973476683784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8657707057) (lf 8560172049193664806954) (lf 8657707057) (lf 8657707057))) (node (node (lf 2080579607) (lf 116557896908816) (lf 2080579607) (lf 2080579607)) (node (lf 33538930286613) (lf 123157516910646) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990867) (lf 765690006005432334) (lf 1990867) (lf 1990867)) (node (lf 3449251) (lf 1071954575231516722) (lf 3449251) (lf 3449251))) (node (node (lf 1297071879068254224) (lf 1008889885857775640) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 864792845495894168) (lf 116007604027400) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 8560036937906308562980) (lf 1663131) (lf 1663131)) (node (lf 3375425) (lf 1153055653616320572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869319544422404) (lf 107212987334686) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 1008898681950601256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734412161093) (lf 116011630624828) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108541313192) (lf 828753594928267302) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113811198828687) (lf 7822131135164449013776) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 12214255668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 7674638242969750470664) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724918087124272316468) (lf 7674647272159237783600) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759285257) (lf 7084306412609045069848) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 116560715481146) (lf 65424767508519) (lf 65424767508519)) (node (lf 974937) (lf 1152999578522845198) (lf 974937) (lf 974937)) (node (lf 3178773) (lf 936849882932019256) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 7822176178857304195102) (lf 1368103) (lf 1368103)) (node (lf 138001260109995) (lf 1004393987374891044) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589668568) (lf 6789194542823244169252) (lf 140752589668568) (lf 140752589668568)) (node (lf 3457357) (lf 8707908152260916215888) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 86869472083998) (lf 1384489) (lf 1384489)) (node (lf 34638307647519) (lf 122606687060006) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 7674674287159932289060) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454313395251101828) (lf 954870335600754742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267621) (lf 109962437656616) (lf 7315267621) (lf 7315267621)) (node (lf 1646665) (lf 1153052361456877678) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 7674638261661448142890) (lf 7449731119) (lf 7449731119))) (node (node (lf 97316511015049) (lf 1008885487811067920) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995961000) (lf 1008919572671742004) (lf 105564995961000) (lf 105564995961000)) (node (lf 44535523156041) (lf 7674701293364533772296) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056315) (lf 7231979457584931782704) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 83570937200664) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 1008916274136842312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 7674611227969055965204) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 9445804923614265196600) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 57727112224777) (lf 864777994974527518) (lf 57727112224777) (lf 57727112224777)) (node (lf 864796144299262110) (lf 1062942977796333610) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16443547813) (lf 8707718976887310499876) (lf 16443547813) (lf 16443547813))) (node (node (lf 9664807044) (lf 1597516) (lf 9664807044) (lf 9664807044)) (node (lf 61027123585067) (lf 954858784151732270) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595147913) (lf 7010501413119470108680) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657952849) (lf 882798990016872490) (lf 8657952849) (lf 8657952849))) (node (node (lf 46732801122309) (lf 7600959357463881646096) (lf 46732801122309) (lf 46732801122309)) (node (lf 1089973376620322962) (lf 864791192066850870) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085573321) (lf 6272631653468280750094) (lf 123709085573321) (lf 123709085573321)) (node (lf 8658034753) (lf 9003074054247129382960) (lf 8658034753) (lf 8658034753))) (node (node (lf 999903581552427150) (lf 7600923333064909127704) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524816023593) (lf 983116) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008925627771322520) (lf 1044916484390223892) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3359031) (lf 1071971067906097212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222821) (lf 10604183582) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 122607492366386) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 9445795905419894161444) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 684626313297985552) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105904807) (lf 11677564974) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302231115) (lf 6494019600652427411464) (lf 5302231115) (lf 5302231115)) (node (lf 13577380158383141290032) (lf 8707800044979138199594) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10671562903) (lf 6198817661073102192664) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864341) (lf 7822284280641524072506) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 8707655914397899292686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 9002866889763781591090) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 864792845495894168) (lf 936823495659749384) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321741) (lf 6567806592340562624548) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 9445669818923978719294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 107212987531294) (lf 92918464454791) (lf 92918464454791)) (node (lf 3959808043) (lf 8264961092519480180776) (lf 3959808043) (lf 3959808043)) (node (lf 125908377215173) (lf 127557509644348) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960491) (lf 882796790993616934) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574581174410) (lf 756683905725431824) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1450033) (lf 12482723892) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 7674647250169005228040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443547861) (lf 828759092486406192) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462613) (lf 756688308335345688) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 7822320312737077985344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 9445669792535699652622) (lf 1777875) (lf 1777875)) (node (lf 3408153) (lf 1098979471933276216) (lf 3408153) (lf 3408153))) (node (node (lf 88859811084653856798556166) (lf 783713200071098398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126004372998013082) (lf 1004399484933111844) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876647) (lf 7674638258362913259556) (lf 876647) (lf 876647)) (node (lf 3457359) (lf 8781713142954398154832) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 9445831958406169002064) (lf 90119)) (node (lf 127005338443943) (lf 8264925058224903012382) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575925) (lf 122606552842276) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 9445525689442251440164) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 878301994170105896) (lf 84122371432581) (lf 84122371432581)) (node (lf 128655344124075) (lf 102265856147496) (lf 128655344124075) (lf 128655344124075)) (node (lf 8412670170696942895236) (lf 134155384815676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 1098969576328626214) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 92368640737296) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 1008911876090232884) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 8560117987306438590472) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577781943) (lf 8707691961886615994416) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 783709903146827800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091751) (lf 1008911876090331200) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 6789140490831622602772) (lf 1728711) (lf 1728711)) (node (lf 3473695) (lf 9002866893062316474424) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 819741998700740638) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405471) (lf 950360687853895722) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564549) (lf 9445561718239270469668) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 12885426211) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 8265096200508301541416) (lf 26941189349391) (lf 26941189349391)) (node (lf 57730333745221) (lf 7231763262812585050120) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407344877742) (lf 9445525692740786323498) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027202705) (lf 819734305072136208) (lf 14027202705) (lf 14027202705)) (node (lf 32439284441139) (lf 14227767348) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223439) (lf 8707745983091911983112) (lf 6510223439) (lf 6510223439)) (node (lf 16846250171) (lf 8707746005082144538672) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269909) (lf 7822239225953552613400) (lf 1269909) (lf 1269909)) (node (lf 31339772813353) (lf 8265096218100487585864) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 7010564470111323176980) (lf 8120967257) (lf 8120967257)) (node (lf 3326247) (lf 1071961172301299772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678582280) (lf 900806794946347038) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4362592317) (lf 801737496265637936) (lf 4362592317) (lf 4362592317)) (node (lf 7047274535) (lf 8707745998485074772004) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789794827) (lf 14227767363) (lf 43432789794827) (lf 43432789794827)) (node (lf 61027123585039) (lf 8264961095818015064110) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668971721) (lf 8781388844198808289288) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726385) (lf 1098971775351881770) (lf 7315726385) (lf 7315726385))) (node (node (lf 10268876947) (lf 1008885487811264528) (lf 10268876947) (lf 10268876947)) (node (lf 33538661834789) (lf 1008906378532192310) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912791167120) (lf 8560027918612425900046) (lf 114912791167120) (lf 114912791167120)) (node (lf 3162371) (lf 8781478939281100046386) (lf 3162371) (lf 3162371))) (node (node (lf 4362330129) (lf 900803493458673688) (lf 4362330129) (lf 4362330129)) (node (lf 94300641405253634983526424) (lf 123159530176596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827019) (lf 9002866873271107174420) (lf 1827019) (lf 1827019)) (node (lf 3211577) (lf 1099005860212703292) (lf 3211577) (lf 3211577)))) (node (node (node (lf 22541666230281) (lf 878288798419763216) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 95668786282536) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441922736) (lf 1004407182856798264) (lf 140750441922736) (lf 140750441922736)) (node (lf 108807751456828358694338600) (lf 6789194543922755797030) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198713999) (lf 6198817656675055681552) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971407) (lf 11677925422) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 8560054936911655288840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 9445777894319919530026) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 7379409281792660979736) (lf 10671546503) (lf 10671546503)) (node (lf 93091568025198314593337380) (lf 927843783054819386) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9002839848374808018958) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217))) (node (node (lf 6778429477) (lf 123155503644696) (lf 6778429477) (lf 6778429477)) (node (lf 33539064487979) (lf 1004396184921784334) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 7674611236765148987428) (lf 1843423) (lf 1843423)) (node (lf 3293509) (lf 9445804926912800079934) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 837756396002246686) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356244511) (lf 1044951123033391140) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 7674647265562168016932) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 13087653934) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288686629) (lf 7822284270745919422504) (lf 3288686629) (lf 3288686629)) (node (lf 13893181639) (lf 1071979319612260414) (lf 13893181639) (lf 13893181639)) (node (lf 15772246187) (lf 8707908129171172032550) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 783705508053106704) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477609) (lf 1008916274136809524) (lf 4362477609) (lf 4362477609)) (node (lf 131405532684431) (lf 882780298319200264) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926621024313) (lf 882802288551755824) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 972878684850667656) (lf 819738698689445912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135802102669479) (lf 113262583201856) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 8781388850795878055956) (lf 2023647) (lf 2023647)) (node (lf 3293473) (lf 9002947957855609290808) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 100066161770526) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911309487) (lf 1004407181917274154) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443580645) (lf 1044925280483246116) (lf 16443580645) (lf 16443580645))) (node (node (lf 1663115) (lf 927851487487967304) (lf 1663115) (lf 1663115)) (node (lf 61026184060967) (lf 11275272232) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485877828) (lf 7674512142180183867400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976937) (lf 828755793951522858) (lf 7449976937) (lf 7449976937))) (node (node (lf 3422724115) (lf 837748703581650960) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 7084387493895012302902) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436448841) (lf 8707800026287440527368) (lf 5436448841) (lf 5436448841)) (node (lf 17248985325) (lf 9002947953457562779696) (lf 17248985325) (lf 17248985325))) (node (node (lf 4228112399) (lf 7379535382582227583000) (lf 4228112399) (lf 4228112399)) (node (lf 66524816023607) (lf 13422755912) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 9445534687845413175316) (lf 8120901657) (lf 8120901657)) (node (lf 3244331) (lf 1044942872669356092) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 10603823134) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575929) (lf 950373882396278832) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 9002947946860493013028) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723237347941498886) (lf 1597560) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221931) (lf 837765196256067630) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769540) (lf 6567788562548890320904) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8657903697) (lf 8707718980185845383210) (lf 8657903697) (lf 8657903697))) (node (node (lf 14295408773) (lf 113259361976336) (lf 14295408773) (lf 14295408773)) (node (lf 64324987412517) (lf 8265096208204882935862) (lf 64324987412517) (lf 64324987412517)) (node (lf 679955) (lf 7674593210272011567118) (lf 679955) (lf 679955)) (node (lf 3285391) (lf 936846584397135922) (lf 3285391) (lf 3285391))) (node (node (lf 6509764625) (lf 109961363914776) (lf 6509764625) (lf 6509764625)) (node (lf 106115288719513) (lf 1004392885984198664) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403)) (node (lf 3277119) (lf 1153051255569743932) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79790579942186610048679940) (lf 13087408144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 92364077432872) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630403) (lf 1071979319209607224) (lf 1630403) (lf 1630403)) (node (lf 128108541542568) (lf 8707655927592038826022) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96217938911367) (lf 7084261372214724771856) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 954863182198259764) (lf 131404458745999) (lf 131404458745999)) (node (lf 12249124504285802504260) (lf 6789194527430081380360) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 64329148440629) (lf 6789203556619568693296) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1253401) (lf 711652312061558808) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 12482871354) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 1044913185855340558) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260687) (lf 9445831941913494585394) (lf 3260687) (lf 3260687))) (node (node (lf 125355601207428) (lf 7379454321087469649950) (lf 125355601207428) (lf 125355601207428)) (node (lf 105015911276715) (lf 1004407180038225934) (lf 105015911276715) (lf 105015911276715)) (node (lf 106390194929471084095537232) (lf 9002776810074652622884) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3457353) (lf 8707908145663846449220) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 927828389891833886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638576148527) (lf 1099000915631702052) (lf 34638576148527) (lf 34638576148527)) (node (lf 1089999768121016514) (lf 9445534696641506197540) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 110512261243017) (lf 123158389325876) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315218469) (lf 900812289551695912) (lf 7315218469) (lf 7315218469)) (node (lf 13893165191) (lf 1153049056546455635) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 792726996932493354) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 864770297587728400) (lf 9731956873) (lf 9731956873)) (node (lf 97318524493969) (lf 123151745384500) (lf 97318524493969) (lf 97318524493969)) (node (lf 8781650092566125265038) (lf 1071931485487333384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643491687329514818043960) (lf 1071953475719888944) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269907) (lf 927825091356950552) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 123158187999296) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 6494019607249497178132) (lf 2023575) (lf 2023575)) (node (lf 3260709) (lf 8781713129760258621496) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 8264979101420431556638) (lf 57727649128485) (lf 57727649128485)) (node (lf 7084410014100092207262) (lf 1044951123436044330) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906676933) (lf 1153011673150750756) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 116561319460940) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 900815587817979950) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 6567779555349635563528) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657952873) (lf 9002839863767970807850) (lf 8657952873) (lf 8657952873))) (node (node (lf 12013756563) (lf 864770301345923088) (lf 12013756563) (lf 12013756563)) (node (lf 133053390700723) (lf 102266795671606) (lf 133053390700723) (lf 133053390700723)) (node (lf 6510223433) (lf 8781695088973470040072) (lf 6510223433) (lf 6510223433)) (node (lf 17181868268) (lf 9003056039848619868208) (lf 17181868268) (lf 17181868268))) (node (node (lf 999886538786652302) (lf 837753101628162072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 66524816023605) (lf 14227767372) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272265) (lf 855765297222090772) (lf 15101272265) (lf 15101272265)) (node (lf 3227955) (lf 1153029265336860732) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 116558836432926) (lf 101716168335497) (lf 101716168335497)) (node (lf 96718788228421268288241712) (lf 1062946276331118640) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 9445777891021384646692) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 6862873421732043227152) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155279) (lf 105564793733166) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262142083443769480) (lf 8560036922513145774088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380159482921549904) (lf 8707746001783609655338) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 3691192343) (lf 1008885489422041104) (lf 3691192343) (lf 3691192343)) (node (lf 64325524332597) (lf 12214796342) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728659) (lf 8707628892800135020558) (lf 1728659) (lf 1728659)) (node (lf 3482023) (lf 1098976173398392882) (lf 3482023) (lf 3482023))) (node (node (lf 1297089473536049168) (lf 83570937397272) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 105565532897448) (lf 122604673794056) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056347) (lf 8707610890496253411364) (lf 2056347) (lf 2056347)) (node (lf 3440961) (lf 7674728344649111994430) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014209030) (lf 878301993499017246) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118005452542083208) (lf 92367030222888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681079912863791333380) (lf 122608700391484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108407095464) (lf 8560118003799113007142) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 6420178585566483398790) (lf 8264852992934283558928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 900822184887795764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 8560081958509419560968) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724904574675183108148) (lf 8707664940288851722288) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3825410057) (lf 7379454317788934766616) (lf 3825410057) (lf 3825410057)) (node (lf 34638307680295) (lf 1008908579166224442) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 7674728318260832927758) (lf 974919) (lf 974919)) (node (lf 3277077) (lf 1044936275599523896) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 8264898036627138740254) (lf 30239724216359) (lf 30239724216359)) (node (lf 855786745484361882) (lf 950352990869733412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589668560) (lf 792723698397610020) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490125) (lf 8781695128555888640080) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 10603626526) (lf 26940786663461) (lf 26940786663461)) (node (lf 96111964126363120197550110) (lf 1044957720237375526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047258181) (lf 8560118002699601379364) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793297612932) (lf 1008913531397734458) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315365937) (lf 1008898681950797864) (lf 7315365937) (lf 7315365937)) (node (lf 57729259987013) (lf 6051171642093026263048) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503516619794991923246) (lf 8560081977201117233194) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114908697059465) (lf 79172890689552) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318457376912) (lf 113257751363636) (lf 97318457376912) (lf 97318457376912)) (node (lf 53331750412365) (lf 8560145008904202862600) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056435) (lf 8560145030894435418160) (lf 2056435) (lf 2056435))) (node (node (lf 10671579275) (lf 10200973336) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 109959216463944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8781415872393642328084) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 882809985133166652) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 8265006123018195828766) (lf 31339370061833) (lf 31339370061833)) (node (lf 864796144030826654) (lf 1071972721200316458) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369543845) (lf 9002866882067200196644) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 1008919579315667022) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 1008901980485484590) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035269) (lf 7231862342004387381256) (lf 128107132035269) (lf 128107132035269)) (node (lf 8657952817) (lf 936842186350624810) (lf 8657952817) (lf 8657952817))) (node (node (lf 10182836929063844724740) (lf 8265042144118633463824) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286643) (lf 105565330604086) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858284177) (lf 6493992582353198022670) (lf 114912858284177) (lf 114912858284177)) (node (lf 70926620958785) (lf 9445795912016963928112) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524816023577) (lf 116562057658446) (lf 66524816023577) (lf 66524816023577)) (node (lf 778333) (lf 1062930883168141332) (lf 778333) (lf 778333)) (node (lf 3408183) (lf 1098992666072973372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 783718697629237288) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197695665) (lf 1099000916571226162) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032777) (lf 9445831934216913190948) (lf 8121032777) (lf 8121032777))) (node (node (lf 96216999387271) (lf 7822104113566684741648) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 113261375242286) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772278987) (lf 765686707470549000) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 8781587021274110623786) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 6420178589958019465240) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 105565599039546) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 7674647253467540111374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3211529) (lf 9445588747533616136242) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 8265096191712208519192) (lf 352291) (lf 352291)) (node (lf 105565532782744) (lf 1004417075240370184) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820749) (lf 6789167521225479897124) (lf 6241820749) (lf 6241820749)) (node (lf 3178821) (lf 8707908142365311565886) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110510650499207) (lf 1008913529518686238) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884532267569981440010) (lf 100066832859176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117111478853765) (lf 127558314950716) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 936839987327369254) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574581174406) (lf 7084306408210998558736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4362477615) (lf 900825483422728244) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300615) (lf 8560090965708674318344) (lf 114912858300615) (lf 114912858300615)) (node (lf 134706416615636) (lf 7010591507102250238000) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094462601) (lf 92369177608216) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091763) (lf 900825486644019264) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 9003056021156922195982) (lf 1827033) (lf 1827033)) (node (lf 3473689) (lf 1153022668267028536) (lf 3473689) (lf 3473689))) (node (node (lf 88859811120682653817520134) (lf 6715398556030482104350) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1126002723126591642) (lf 950357388916310052) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 8560081973902582349860) (lf 942187) (lf 942187)) (node (lf 3490127) (lf 9003074071839315427408) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 548883) (lf 3539285) (lf 8781713156148537688168) (lf 548883)) (node (lf 100616656707719) (lf 783713204634501150) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 950363985986175012) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 6789203550022498926628) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 878304193193394216) (lf 92918464454789) (lf 92918464454789)) (node (lf 128654538793098) (lf 7379562412976084877352) (lf 128654538793098) (lf 128654538793098)) (node (lf 1026937276495052932) (lf 140751649374268) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 1153012772662378534) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 783705503489703952) (lf 44531361898505) (lf 44531361898505)) (node (lf 401449) (lf 105561169854516) (lf 401449) (lf 401449)) (node (lf 131405666967695) (lf 8707691939896383438856) (lf 131405666967695) (lf 131405666967695)) (node (lf 135805928259766) (lf 9002839867066505691184) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 972861642219094152) (lf 8264925054926368129048) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015777091735) (lf 105561169952832) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 738671706776043540) (lf 2023635) (lf 2023635)) (node (lf 3490079) (lf 9445615772429915291704) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 7822239229252087496734) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372719) (lf 116009885728810) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852564517) (lf 855774093315112996) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171595) (lf 12885450816) (lf 1171595) (lf 1171595)) (node (lf 61026184060971) (lf 116559507521576) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933166948361) (lf 7674485120582419595272) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407344681134) (lf 801734196187250730) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 114910844559497) (lf 100065222246416) (lf 114910844559497) (lf 114910844559497)) (node (lf 32439150206995) (lf 123153356161076) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750412305) (lf 8781532959386884407304) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249034485) (lf 8560226095687728234544) (lf 17249034485) (lf 17249034485))) (node (node (lf 1261716) (lf 8264961083723387158552) (lf 1261716) (lf 1261716)) (node (lf 31339772813337) (lf 116561655005256) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 7674647256766074994708) (lf 6510288921) (lf 6510288921)) (node (lf 3457321) (lf 1098982770468175932) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 109961766567966) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592313) (lf 1004403883784994864) (lf 4362592313) (lf 4362592313)) (node (lf 7449927719) (lf 8560226089090658467876) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794823) (lf 14228676692) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318524510375) (lf 100067235512366) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013001) (lf 9002749773083725561864) (lf 119311039013001) (lf 119311039013001)) (node (lf 8657936465) (lf 1153014971685634090) (lf 8657936465) (lf 8657936465))) (node (node (lf 14295408787) (lf 79172890886160) (lf 14295408787) (lf 14295408787)) (node (lf 33538661834773) (lf 100063611813942) (lf 33538661834773) (lf 33538661834773)) (node (lf 123159329751184) (lf 8707601871202370748430) (lf 123159329751184) (lf 123159329751184)) (node (lf 3187075) (lf 9002839868166017318962) (lf 3187075) (lf 3187075))) (node (node (lf 6509813777) (lf 7822320290746845429784) (lf 6509813777) (lf 6509813777)) (node (lf 94300641436780481776779288) (lf 14228062292) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056415) (lf 9445777882225291624468) (lf 2056415) (lf 2056415)) (node (lf 3277113) (lf 1153049056546455612) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133852274697) (lf 878307490117713936) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716705222793) (lf 819747494782468136) (lf 101716705222793) (lf 101716705222793)) (node (lf 140750441873584) (lf 950373882933149752) (lf 140750441873584) (lf 140750441873584)) (node (lf 128108608430249) (lf 792724797909237798) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911371) (lf 6420178585559972954128) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 837769590141796404) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249052440094493458500) (lf 8707628889501600137224) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846315699) (lf 8781713122063677227050) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 711652309108768792) (lf 12282224791) (lf 12282224791)) (node (lf 93091568025198314593337364) (lf 954865381221695546) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109380) (lf 855761998687207438) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162383) (lf 9445777898717966041138) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 10201530392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 67624059232299) (lf 1004403881503293454) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 8560054952304818077732) (lf 1827023) (lf 1827023)) (node (lf 3342661) (lf 9445831948510564352062) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 864777994169122846) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211759) (lf 1044957720103157796) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 8707664933691781955620) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 107214597963828) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094042155) (lf 8265006128515753967656) (lf 4094042155) (lf 4094042155)) (node (lf 15503794375) (lf 1044957723055947856) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 8781695105466144456742) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 95667175669776) (lf 3288473609) (lf 3288473609)) (node (lf 3288670225) (lf 109959216431156) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 936823494652952584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955258445950943320) (lf 936845484885508144) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972878684850651272) (lf 864774695634239512) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642841255) (lf 954868682172563520) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 9002749779680795328532) (lf 1826967) (lf 1826967)) (node (lf 3178789) (lf 9445669815625443835960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 57727112241161) (lf 7084387480700872769566) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 950367284923760682) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 1062939679261163556) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 1008916280780783688) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 819750793317351470) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135164195684672269221896) (lf 6125057697579801018376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8657952877) (lf 7010591503803715354666) (lf 8657952877) (lf 8657952877))) (node (node (lf 82814444134824463330082835) (lf 102264245534736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031319406406267060242) (lf 837769591349788726) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535388905489) (lf 8781587002582412951560) (lf 44535388905489) (lf 44535388905489)) (node (lf 17181917428) (lf 9445669811227397324848) (lf 17181917428) (lf 17181917428))) (node (node (lf 86441664369572064459407374) (lf 837753098675372056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136297) (lf 1008919572671742028) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 828743699323617300) (lf 15101272277) (lf 15101272277)) (node (lf 3260715) (lf 1062957271447273532) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222823) (lf 113260301500446) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362575921) (lf 1004417077924724784) (lf 4362575921) (lf 4362575921)) (node (lf 15638257863) (lf 9445669804630327558180) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044590043146) (lf 5829855753602429288464) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015240155303) (lf 102266258800686) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 6789149491433807593480) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657903665) (lf 9445588743135569625130) (lf 8657903665) (lf 8657903665))) (node (node (lf 954846693886673028) (lf 8265096187314162008080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412501) (lf 116560447045686) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 8707610878401625505806) (lf 1745107) (lf 1745107)) (node (lf 3293443) (lf 1044932977064640562) (lf 3293443) (lf 3293443))) (node (node (lf 6510092313) (lf 927825091357147160) (lf 6510092313) (lf 6510092313)) (node (lf 101717107875993) (lf 950352988990685192) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728667) (lf 747687702123823140) (lf 1728667) (lf 1728667)) (node (lf 3309887) (lf 1099009158747635772) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760533807327459983364) (lf 1008913529116033048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 927833887449972776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663171) (lf 1153044112502423608) (lf 1663171) (lf 1663171)) (node (lf 1049465172316979368) (lf 801731997163995174) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124955783) (lf 711647911062257680) (lf 113810124955783) (lf 113810124955783)) (node (lf 7010555477762724118670) (lf 1008906378532012084) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695823) (lf 792708305234821128) (lf 1695823) (lf 1695823)) (node (lf 66528306044981) (lf 801737494722134064) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1677893641) (lf 86871619387416) (lf 1677893641) (lf 1677893641)) (node (lf 34638441930791) (lf 8265096210403906191418) (lf 34638441930791) (lf 34638441930791)) (node (lf 778329) (lf 1062927584633257998) (lf 778329) (lf 778329)) (node (lf 3293455) (lf 855785088431390776) (lf 3293455) (lf 3293455))) (node (node (lf 125355601207428) (lf 756691603917439006) (lf 125355601207428) (lf 125355601207428)) (node (lf 105015911211163) (lf 1071979316391034894) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345441489) (lf 9445498667844487168036) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375437) (lf 9445777908613570691140) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 954849988058710046) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 34638576148511) (lf 950352991003951142) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 828752495416639524) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 13087211572) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315365931) (lf 7822320299542938452008) (lf 7315365931) (lf 7315365931)) (node (lf 15503777927) (lf 1153049062116687976) (lf 15503777927) (lf 15503777927)) (node (lf 7449960527) (lf 7010555475006696325162) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456911) (lf 79169937899536) (lf 11879456911) (lf 11879456911)) (node (lf 106114751783057) (lf 8053686324) (lf 106114751783057) (lf 106114751783057)) (node (lf 8781650092016033906830) (lf 1098953083654209544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445145505848) (lf 1098975073886765104) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269899) (lf 954846689523826712) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 12885884992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002143725928598) (lf 6789167512429386874900) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3309861) (lf 9003074058645175894072) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 31338833158153) (lf 837756400163045406) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327662) (lf 1062942977796235306) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15906676901) (lf 7674701308757696561188) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187979) (lf 123158389325900) (lf 1187979) (lf 1187979)) (node (lf 61026049810471) (lf 95662612316206) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035271) (lf 6789140484234552836104) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 9445561721537805353002) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 133053122240658) (lf 864791189114060854) (lf 133053122240658) (lf 133053122240658)) (node (lf 5436416017) (lf 9445777875628221857800) (lf 5436416017) (lf 5436416017)) (node (lf 2105473) (lf 9445777897618454413360) (lf 2105473) (lf 2105473))) (node (node (lf 999903581552459926) (lf 102264782405656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524279119913) (lf 123153356161100) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272217) (lf 882786895388966932) (lf 15101272217) (lf 15101272217)) (node (lf 3277107) (lf 1044949469739221052) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 1008893186003435550) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691389105) (lf 1062965522348212272) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 8781713118765142343716) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 7084234350616960499728) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458762415) (lf 109962840309806) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443753096) (lf 8707610875103090622472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577380159482921353264) (lf 9445615764733333897258) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 3691241495) (lf 123154966773776) (lf 3691241495) (lf 3691241495)) (node (lf 31339638464533) (lf 7379562422871689527354) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 792711603769704462) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 1153019369732145202) (lf 3514795) (lf 3514795))) (node (node (lf 1297089473536000016) (lf 10201169944) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 105565532897432) (lf 936823494854443016) (lf 105565532897432) (lf 105565532897432)) (node (lf 1126021966727823514) (lf 8781397866791225835556) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3473729) (lf 8560226103384309628990) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869320014209028) (lf 878304192522305566) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034123400) (lf 11274715176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681115941660810297348) (lf 116012436029500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 8707691956389057855526) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 711647914015047696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 927843783054671924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 8707655911099364409352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724918087123332661300) (lf 9002812845468741419056) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 84628054252196339615170568) (lf 756688305382555672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 123157785346106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 581655) (lf 8560226076996030562318) (lf 581655) (lf 581655)) (node (lf 3293461) (lf 1062950674377441336) (lf 3293461) (lf 3293461))) (node (node (lf 88858040197222780681601030) (lf 756691606870229022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004372998078634) (lf 1004396186398179364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564909264) (lf 7010555471708161441828) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359055) (lf 9003056057440805912656) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 873778601320824964) (lf 3490145) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31338833174565) (lf 6863008537417445982238) (lf 31338833174565) (lf 31338833174565)) (node (lf 11732417495893667069982) (lf 950356289807319082) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7047258149) (lf 8707691955289546227748) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399558) (lf 107214866939962) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315365925) (lf 11274911784) (lf 7315365925) (lf 7315365925)) (node (lf 40136939708425) (lf 6272532570977943535624) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411798191) (lf 8707655929791062081578) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 114910844559503) (lf 9664102416) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995960976) (lf 13825065012) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465229) (lf 8781505937789120135176) (lf 5436465229) (lf 5436465229)) (node (lf 2056427) (lf 8707718983484380266544) (lf 2056427) (lf 2056427))) (node (node (lf 12550660251) (lf 6863008534118911098904) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651826838) (lf 13422395464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 792714902304587796) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 936853181466918972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 864777997927317534) (lf 57728186064937) (lf 57728186064937)) (node (lf 860289795624386718) (lf 1071979318270083114) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9003074085041038983332) (lf 9445588739837034741796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 13826023502) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 11677368366) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912455598217) (lf 7674584199774221926408) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449747505) (lf 1044928579018129450) (lf 7449747505) (lf 7449747505))) (node (node (lf 10182981044251920580612) (lf 900799098364952592) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339638579237) (lf 900819986133090358) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 6789140487533087719438) (lf 123709085573265) (lf 123709085573265)) (node (lf 8657838145) (lf 828760191998033970) (lf 8657838145) (lf 8657838145))) (node (node (lf 2080579601) (lf 8265006119719660945432) (lf 2080579601) (lf 2080579601)) (node (lf 66524279021593) (lf 123159127523406) (lf 66524279021593) (lf 66524279021593)) (node (lf 761931) (lf 1071938082557100052) (lf 761931) (lf 761931)) (node (lf 3506487) (lf 1153035862406725692) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 7084333443002902364200) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115624272048) (lf 1153019369732333618) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032745) (lf 6494019617145101828134) (lf 8121032745) (lf 8121032745))) (node (node (lf 113809185431687) (lf 8264825971336519286800) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384971431) (lf 116559910174766) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893197963) (lf 7010528434717234380808) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 9002947950159027896362) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282175639) (lf 711652307498156056) (lf 12282175639) (lf 12282175639)) (node (lf 64325524299813) (lf 7822320309438543102010) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 9002812826777043746830) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 8781532982476628590642) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 954846691940007960) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 1044957718224109576) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 765702100633337892) (lf 794719) (lf 794719)) (node (lf 3195205) (lf 9003056047545201262654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325703) (lf 107212987891742) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816082649227) (lf 7379535391378320605224) (lf 102816082649227) (lf 102816082649227)) (node (lf 1026937276696404162) (lf 129756532932668) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16846266603) (lf 1044926379994873894) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 7379454313390888255504) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 401455) (lf 105558217064500) (lf 401455) (lf 401455)) (node (lf 131405666967755) (lf 9002812823478508863496) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147507) (lf 7231952435987167510576) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094446217) (lf 783709901536215064) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 109964048269376) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 6272631656766815633428) (lf 1777863) (lf 1777863)) (node (lf 3490073) (lf 7674701319752812838968) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952352403462) (lf 6862972508620426952734) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222026805) (lf 1004400584444756004) (lf 35738222026805) (lf 35738222026805)) (node (lf 106994141370981130044981282) (lf 8707655926492527198244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539279) (lf 9445795929609149972560) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p29952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c841fd50d386e20a7c65f50cf806e434405d80a7219d434608b90cf994e1114866c1ad0839130631684c0a16f0dc465f90b71a5a0a7c68750bd822e0c7a85bd0b1216e066485e50cb8dc60cda85bd0b721931b9c19b47e5902a1f92863c2cb050d4316839878ea187115c12782cf0635430630290bf8c1e1a4a85ecbd917ba175c0d38681201a42ee3028692898309a437e83dd0b6613042b450b981620a2a85bc1350266069a858c371197e42c485acce321670a4c68750b19a1e0dc465f829f1a5a42be05583c4a15b191c02481fea157124400f50a988d2156423b4565802a0cea243c63306e232fc010802d0052348c656846b0aca121a853c371197e33ce67982991a1d130626085970c9e19c2852c5b10b2d428e10d866ca143017410b5037807e40da0d1c6e3201906860d181a1003d427e4248276a13b2184426509b8e420ff284cc67b1a5d425e30786a48e8b1d1400448498c620f0a3c0c64b0d4906ce0d980f486e30dc467983c30c6e34b414e8d0e8eb30a840ed836f03f207dc32380491a5e0b9465347518d16175a23cc4690c4a156423c46f58eb21e020a0c6f502821d4442450958c6207ba849c63703dd4246328866ca11f11ac243508d80ba165a845c64b0cdd422602b82148d4f02c435350878c7607aa840c0ab051141fe0999076a0e7216c3cd474b8e961e7a3c5c8350f15419601e8bdb8c7607c25ebc2ed0d4927de33f86810bad211e33e86a490871b9c399483388de175a416c03921091bde31d86e303e2003c19b4371a0e6340c8408cad06e20d6c37b47ab90ba1eaa1b8c3711017091c3a647e3848e0b1c3f181ed0c02180c83f47e38016003410a87538c120a1a3a6c03903d11d1e159874719c51d260cc83f88e8f0a8416082bf20c90dc61b886f79a6219de31d83c3807207c21b8ccd307860dc469584a584be40521b8d0731a0608b4322870b0c36420465687490cca126c41686f710861d1c3cd90731a061c2c30d9081195a08b432287490cca126c41686f7108e1d343f1837306e22f6c5eb869d1a4611a401584a5093a11e42bc880b0ea61fe433b86911a591a7623580410c7a120a33bc8330c8a2f6c31b86930cee19f43418d2f19c627dc82e869d09b613da416c5570ab2348c3bbc46b008218f42424749a0e6340c385861b210232b44158749108a1bdc2ac9086878b1a0c14443c399a6420465690731a060f0c10d825f1a56186c38586450eee155c2ac8d2308d6010431e848509361994416874d0f8e0f123bbc77719a5421e69187c5808240d23bbd0810786097c69590731a061c2c30d821b078a1f143a488450ded0f161e28d028787420465690731a0641c469186250ab24054695870b07861bda3a8c7510eed0f0e116864503b6210c42287470e921e6c3e281f907860a84220831aa02b18c40f547a990b61ea21e2d0150789420601e90811a5a421631b81f0a1071e7442e87b2a103420467182971a1d420601e81f10c6234ac80880ab050e0b343568d2ea0ff08540098286a0fb160c1cf507b8b72135283cc5b10ad51f8642587e0a0ef1b8c19c5073807241ca83ac2c9050541ce12d81e8a0e3010431e81eca0df0fbc2eb479390961e4a836c68d016a0a22835c63b0dc60ce400781f0a0d304cc19c50678e9620942ff5065994e34bc05890638d120a1a830c333066a003c30281f0a0bf16bc2f8505d83ba012415a81fa8f0721843c1505b8c96408207ec64b0cd503ee07d801301f9416637186fca0af0df41eb4cdf997e343c1ae8cac927724ec29b852d19bd24ee82b8cdf0a3e24ea82bc5330a522e6282ac19503320ce268fc52d0cba3fca674c91d1336019c5874cdf9286148c49c4ca9808e19140fd4ca384ee09bc318866a93db15f42bd81970fdb02d42eb47578eae1fb465482b919d11fb616282bb193d1d5e66f8ca3057a347a3aac85110a61f5233ac67513da197c522457790aa215c3aa87570fda1dfc258857702ed414e42a9051907e1fb2827c5e50b6a15042f8504d92ca19744b6504b9422412632e8a1a9a4f036c82249f793ee0adc69784a11a4d27de67184a119c119d6330865d13ed19ce33a86010ce5411e114821d198141160c981b4a04f179c813504383b607640ee8dc88983130425a8596a0830fb419d860f051540fe3458286a07b40f436886cb1f2140f678186c31e0940ee81986a2a0730ff4391c7250e46185226bc19d003d134626b857f09a140de23585650c72121a81ac63d03e140ce34386850bad40c60ca8197003d40be2dc818ca05b2064815c85f1005139e26d84e6a053137c28b47fd8eae1ff2813c48d0a29409624685e50a761442811c7210e651aa66658ced045a33d2353c68905150fde35486090d4d063e141828703321a2c34685d6830b063c2c1818487eb0fdc2ea83f4a04318b4335501f8c121804349501d833e06da80dc32506f1406604a84d2a02f11a429a853108e92e4e44b8614967716b41d8871295e31adc3588fc08b7b16f45788a57038a2552578c1c903a223da2deca3f1726071c49a456f8ade28fc5c981c3138115be80b8a570382278a1d9c54b0ade16f42af43ab832606da1d1c3a307562cec1d38b06874727044d483a313350eae1d983ab15e1405e0e781c912d9405665681711a05404e05480ad0bad4046301900f807a07c2806c133066d) (ReplayFast.packedGroup 6 0x2e405b913b803e34ac0ac81868be717942da85f2a273064c0b38433037b17a40de43ab8bd20eaa89bc5e91a4e02dc08a801f02c2411289ac48d0a7a1352899c031013a00540a7443181c2067c21881b98bd206e2898c02f012d44062a786fb220144be2f481931a4e44b60d3912b829a051c894c0b7003d449e2ca8188a24b179c2468596a1070d6c1b18e16900717a484147f590421fd206dc8030959035606a80db003d448e26884cf0c5a193c33651218b2613523aac75508a9447e38f871d0c2944762ea87328fd7214c3f547b590961ed288dc3af220b1c0438b455d8a9615722b3c5e9220911ee2b3847b0d2544662f285f2a22f11cc7f75115891612c2889c6db10a2214c41d474f88e612b2004c009102a1d3a888c2431991443e0c2910d830e057c1ea510b8b26061a884d0510ef9440e8818854a20f1794882c5b70be5336669a8cc5044633623fbc8610fed440e36c883d907e20f2880c47b0acd40762f4901c8d5339ac12186a8873343ec3894397872e16541cc50ff8296057c2d98188885f17a421750fd812240ba87dd02b109d43e60428079003d43de3788712a1eb17a40c981b51a4e035408e8d2b030d41e62a79078a1e716e40c450f1805e02ea3ddc8610f7543be2398f4aa1db029c00f50eb8cfa1a4a874c713213b42743dd480990c220242bc47db8c661a4a3ecc7db0fb11fee41f87faa1cf029c05d501b8e020ea480d50e58e8217ca871c5a90cba1c5a697c7231a5d4386210845ea1bf064c84c50db8b4614d42f64d2f885a0fe41fd83311a5d435e809801ea1a701e4868c0b71a55433e073801ea19b175439750b586be3852859c7210e5d42c615e8f148ad7153c2b550a38a9e159a40fc821103d428633e832a814312442cb409f813e002c050466f8c5619ba84cc5e90852059c0db4d2782ca349a841c19d01aa06d23e0c7db0f81418e3418286a0bf035405c801e9a63052c0d34d2f85021852695c149028a007a681c48d09a90d9e192836699f712cc401c80310be1fa2217c42f02ce4072679c15b03111e1e410878699a7207c4108856995b179482f48258b6215a23e5c0ab0f6f0b7c83147b380e21e6e3cd885b0eb51ebe32c86570b2d1e7e34486a48eff196485045fd87aa0e342cb8659195904d63078135067117ee028821480430dc465f802119e5121e410877e86eb1944196c62b0cd90cae3158692804342d468d802119f61f2c0108cfb090e34c436f8371197e189c1a682a103b217ec671832b19a60b4c168879f1a5e329c052827d0f5a212c3da8825065a001c2ff82950c8634b43e18d2a865717ec671802119f6121c69886df06e232fc1a690b51a360a840ec837506561edc41a87a10f5e17f465382d91a5e19ec32390ce8bfb029402490d704f917ee0108cfb090e34c436f8371197e0d3485a8d1b0542076416582c7059a329c6698d2f06ea0124323832b210607fa243c371197e17ec24386170c4634b486c85fc8bf717ec69782cd0bfb42cc67145fb804233ec85a8d1b0f960a841b88cbf03b21e7c66985fb004233ec85a8d1b06ea19ec67182cb194e01240ff879d10ba1ecc2fe90b106551e7e16382d32132338a243d0b51a36008467d84870c821e7c1ba836b19a6340c169824f1a5e190c8668d2a8f3f190485a8d1b0542008467d8371197e07648688d2f059a0b4c16c8ce319a6329c1f4864500920294695827d0c5a1eb4425879f214607da868c6410c8e190c6698d2b04a64336316866c890f121c86947cb87c2343a243c487216a346c150802119f60dc465f81d91a1e0f841a2829319c60b2c1638ca719a601241ba81ff0f361e7c42d884b0f1e1f2c0f390d1219a086c19150cf83fe001413e50b59a1e42d48678ce2a16b0dc465f82c919e542c61a28d0e908f1954423402186e232fc0108cf2a0eb194486d40b38166175a691c2c917b31a0c1424021804242c21f6c0ab20e900860108371197e0fb485a402186e232fc01082a11a1e0a7c1498d2d19c61d6634184c181560a1a010d0b107be346c2608d0306e232fc687829f052634b4671868301560a1c16387590042334c3cf836f10961f2c86840218982340c1b88cbf03b202ac68780bb06a20a7c010803b1a5a348c3418629050e0b1c3ac8cd30f36087c5ec50cd8882433286ec6050cd91596344828487231b941c88565042d436e02b82188f8718ac32882530cd907e60ec87c30f8e216c41a879b0f2a07e40fb85f90002079a863c013042942de0558282a15b0b4432882532111429e07a80550b2d337e0998332995b017410a475986e232fc16382c919a6346c10f875897bb02c486344c1a14e130422e8d0f21620dc465f829f052634b4671868307e61a4c3a3c6330e5d130668790b706fe334c1be8d1b21620cc41c1838106d2429c1b88cbf03b242b46568cdf005242cc67184c1053e1d1c69680ab0d060a1c16682cb1a5e329c3238693009218ac0ff8d2b0f36088c5ecc85b0f1e079a260c371197e2f645ee86270c3e1302859c371216632fa260cd2b098234c286cc6830d2542b66878371197e42b41498ce2a19f0dc41498cbea15b42dc1bf8cd306fa346c3a390d31a1e42c41b483df214e0dc465f81d90d0600dc05590cf01760a1c3e58117059a212c6538d2f0f3e42b2869d0d31a59435e2fd81fea1a7434c68750d58332)) (q (ReplayFast.packedGroup 6 0x266c8f5c1c3143547a68ef8b2aa36718b48d951e7838e070c47151e5838e070c4694b6b806e2daa85ac28d1c693db614982991d49397672e8f6d216a3d5a7b6c349069a38d272ece5d1eda3f4a8f1c6bd1ea547865a7832516e53bce48f81cd13392dae1e583d108ae053c00a8019003a2dac38e871f182a10fc22c91e1210a407c30a86010c563bca8f0c7350dfa180431d862d1de70864139913701752dae1e8814f032a11641e58c150aaa2dac8ab4923934e28a40df8922925728d44d981bf125535761928d5d11ea237c4a781530bba157c80d87c1100d35762998d5d02123bca8efc7391651477648d8a19037e26628ebcc5b0e02295c8eac9970386285a62dc98d0386282a5b5c5e9087d2d7e3808926966332144f08a578bb20e62519cc5d0e2621343dd8a33073217745dc4a3393ba2d340aa901a925306fc52848f3839a071c4b4853910a5237649488f30386237451988da91e723cc4778a338a62214a494c923128a253c38091d689b3295c62d44878e621a3c0ca85550032121c5b889b50b4224a45ba85e5208a17d42eb85b50a3213645b58b610bba1392494c1c3039a28dc8ef892c890f1cbc37481950aaa00648ee91d5166226c42d68b3b10ae121c8b18b5f16de070c0e68a331252477e2f481b50bae038c2704b5f832a155400c85e5208a17d42eb85b509c22d7c29f8067125147763808b34a3ab167c1cc85dd16d930561e88199006e053c00c813323aa11642118c14a3b7167c8ecc6f123af17741cc51d587a200dc0a781330332474e39083f8a3a3197406d51cf88e615724d2c701190a06fc4934921934a06fc4904a5393be2f0c0e18a52a39b26940e18a26a3971c045a751c9838628b28e3c71319a7334c2ef4c858e0226aa62ec70116a5295e52b896d038e278a52bc1cd037e295a62dc8e111ee070c4aa46e58dca403260ac72107fa418c3984bff97fe3214602834d18b52ffe60a8c5d06be2ffa60ac349068a30527b6c3451ed947160df8a52a38706dc0b091c1806e053a8dfc5d5034d46f604a83cf02be40ba23ec47d029a20928ddc00d013146e62138460a36f167427251b58162007a8d9c62b0e691e163c284faa363014489851af866e46b600c800f0175127624e8714a35715fc28751a988e63eaa8d3c6670cd218528d2c20304dd468e31986fca3430c4c230519f877e197c38c519d85020fea3f0c7e108e9466e328800b042d1e663f38798a33318d424151978e020ea438a5195833a03a40da44998932165a8c9c55b0fe613b2387c55b21f61c3a8c8c77110ad463e1d48712a31b164426a518b891a143a8c4c15f0319461e03f815d030d461632f83b70e31460e0488184a30300ec240517f891620d28bec5d90b3614ac2399146a2f7037c00f517981ce03b400f511b8cc6446a8bbd031034d45d604781849007056c4018d271a5545ce047818ca2e318f4847516f82b640a28b6c595031945ae0ae913aa2d312342a350f582b643d28b3c4710dd2428a8b2c60b0df933ee23985dd19f615721ccc3990abd458e0aa83a702ed458601d8482a2bf1b9c806515d81de40a28adc5b50be145660b390288ff7066439091568f0b1fec3c240a180aa02828abc7310e5e175c31986810d2545562d3813910a5454e13f83faa2a3404c05d44b18af24144258514f806202628a6c02f0176004c04c5105876244128a5c48d0a2145262c9851082c705a40b1502da05a156a272c4730aba13943f9c7f31009214e2ec86f110a5411e05b80b9208d451e2ae902b228b20642ef50839a4e420a06dc5dd08e6036c2ae51438ffa21028a0c0b90905420e05c8119016e411e8148ca982c2007a430c5832051217e31c848290bb43ec2ad485b8332069a429c5df205a157a2ffd02b0ab9002600485fe90a318bc241483f907e1c3a425c65d09651dce3a28772908b1a24144483f8aea12b241ac4db09e920c61008396904f12342664823806200d42b4405380a6165a0b1c163003d208627284f50fee1fba23dc54f08f515de2d58576902b0d8484145ed844e411a197c22f195107de0ed81f683bf077c19741fb83b607ea0ffc1db03fd09f60ee827c88eb11a423a447788d211da2b0c54b0ac113de2f084f68abf152c2af455b8a96156a2efc5df0bd906be2f181ae89f7178427d44f58bc213d227cc5e109f1079e0ec81e68ee320843b8475f90961d7a406c85d1019204e42e88448fbf21743ef479190ba1e423f9c83f0fe51e9e41f87a69023214c42847f190be1fc23dcc85f0f71170e43085c2825f218409747c990c21f223e8c7d110611f9e3e887e68f1b20543c6476f902a1dba3b1c8150ec51f3641a87cc8f8f20d43e34775906a1dd23a2c85b0e891d9e42d87668bff209c2ff480d904617fa2e1c8130b8515e64068578901f20442bc4771901e15e2097c771025d07f60ed81fca1b7177c86d513f832643960ad81b696771c0459d48258a9e2092822c5e521c90e4632b839088f300ac23c4d278bd2349a814c5e9208932fe2f3902888ff11ac23f448588d612122fac5e50be917c62f285f08adb153c2b645698a9e15a2270c46f09c112062358480890711ac24145118bce14422fbc5e50bed126623684988a27179c289450f8bce143a28ac5e70a29145e2f3851686e30dc465f41bb8bd206ea0dac5e9036906de2f481b6a27b) (ReplayFast.packedGroup 6 0x101c1e883cb182a337c09b83a106ee081482285f50b3216d41d983790aea14645aa8b2b16f22f1c5e08bad064a2eec2ee84db01b6139424e86c51df112762ee84db01b61b04272437996aa249452d8b2b16f22f1c5e08bad0bc60c942a5848b093a0de21d9c5f5026e1dec1d989e11356152c4ce89cd12de276c378865d0bc6055c2458928893b1f0440743b3826e17d43bd851919be0ecc5a78155164a2dcc5d391e114aa2ef480d85e309161efc3fe87710b82317c62286bd09e90ece09b85f50ef614644a881550f7a0ecc3788b1f0cba122c06d8b18876705541d9902b109e197438a43b38a960ecc2b089a502ee1de437a880910b212724d2c49f095224a23decb1116c61bc480d87bd205623745cf49518a962bcc5a18b4b145a1bc4245865d0bc2054c494c809109a1c523bdc5190aea1c048e58b430cba036c5a4420586ee2dac215845708b2101c1e88c15026e0f2c1d0877b040a473439c89290e02472c6428b4b0a4a4552494c929128f27840e18a54925316943788946924b055c0aa896c840b2f2409b82050dd22d4c491c92114b22f145bb815720361ef481588dd177124862cf85ad13b923762ee855e8b77131425b8596840b317466f81370e6a1cbc01b8487029e006400e813116a616ec80f911f0c6a02ec8778093040a09ca2ddc71f0e3a171c2e691b3234e447c2dd83678c9e19342cb42058e6a1a3c1d081f304ae081488f863521de134428c836713b227744e986f10b3e23721b3c15506f61ef43dc8bc516ee1bc41b348dd89b624823bdcb2907a22dac21585a1933a14260e18a1c89131a8c179437796d611641e88037029e005424383770b42142439785d107420f2c1e88137182a10ac66f845904da115c46e877b1652316c779812301261204285848923aa14d4588477b9cba47c449180930ef5248e26c86f1125123768f68e5d23e223740498923124a0c9449549259eca1b3c77b450b8a16144246ece5d23e21dee5a9848121dd14261e88459006e053c00a83770b422dac215813707960e84374850923d9168682285f50b6a048c04c45098dd20ddc136806107a200dc0a781950aaa179c5b5842b08b20f2c60a8cdf026e0e842848123012640dc8ab85f50e56168446e892523ea26943bd8950934b1ee4815836716e217642af436788060d9a4a8d16313cd24965db8b5291bb168446e8925190a251c4e48bb90cba24b24a3c73914ad24962d089250cba24b45dc87390a6a4552496c52d19f524962d08bab0e72295c8aa87010a622cfa46ed1cb11ba24945d281c31485249632e87150aee14b429a8bb291bb27444e386e18d22347a2d0c5a10dc216942d685a9139116862cd85a10b3a2722370c9df0b4e2f0a285c2ed0a1d14261e884fd806e12160a7801901750dde1e88459006e053c0ca8487026215542f38b6b0856115c1e5813706ee039417382730cb646cc242872f0bae1bf4280850b0dc217d45138596890b0f4422c8037029e121c22b8b6b06ee0b9c13991b30cb6039417681310aaa00742f3842b0796305466f81370ba21c7438f911f0dfa469c249864d090a143c2cb85190b3213f450e899d037e247a27ece5d09fa254446e89b50a1224b246ec8dd0a1226a44ea89cb064a11cc67d810f1de123764a38925127e11cc1928f5f0d7a3bc2284c1bf1496142452244fd91ba13f4378895314aa06fc4f048dd96da2dcc5b1892f136e14260338cfa89fb13f41928a2d124e06fc4d544fd9dee1af47b54487a10a1cc439a871d0c761bf21bbc3d1006e053c0988b6b0856115c22c83cb182a337c09b83a106ee17d4094850904e60ba428985d109ba1cbc3749197134a13f424388dd0b4a167c49448dd88b21cbc37484070742237451944fd8742101c8cb845723e22d4c494892b0b3e357427e49a588ae04a426c450988ae0ddc09483d108b217d401b814f032a155400e85e716d610ac1e58c15026e196c12b91b3134a1cbc39885d70dfa42bc847860b05e619ac28484cf144f166426c83a108b21cbc3749197144e13f28cbd1d723b9289e22c872f0dd223745a98929232e23ce2ee90fb0abd237622c872f0dd20e8439c88f311b913f61d08bb90e7213f43808a57176926962e8911f0d42144a1bbc3d1006e053c0ca8555003a179c5b5845708b20ddc35084ff05d2175c13991b3223d0dde1e88037029e0ddc28b85d1032a179c2aa845922ad25464ef91c512a124a64ee8929129d24862ee84eb0fe6157a27ec3a1124213f451589a9037e249227ec9a509f924864908a26934b269451644fd873217745a443778a320f4401b814f032a155400e85e716d610ac22b84590796305466f81370afe1224249848d09fa44642eb911f236609cc0f983770e5618d48ea91d11cba47c45a951d198b647428ead0ef23a247a48ea8b1122fa2c628e8cb0d16422c9c4cc8b150b564742877ce5d23e247bc5dbcb7517862ea45db8325080643ba8f8c739239b296c0e189e686ef115c22c840707421cd437491ed23e247cc2d291cd06ee1ce442943778b4a1ce43808713109a1eec8f08376a39b169439c8853239947ce8f991f59456070c4d451f396f20c942018f571dde1b3c7a751f1a3e62dd48f88b50a3e747bc5a951f188060c947048eef05363d428f7cb7717560c9432e84031e9d47b659491d7a3d247b42d291d6a3db))) (q (q (ReplayFast.packedGroup 6 0x88473a5197907a20728c9c6350c721cd285fc65d14d5332e6658235045209046574ccba17e08ec1118ccaa17f42fc6594e719ce23afc716828d1e2139c6738828f0532379a738cdfd05263a7267ec6890981333667e823b0446333267ece71044233f28c8c0310139376e70583e31bb5459608b81250a21433e2d290cea2c73b941498e54a2bf088c1148df49bef3a5c6fb82931e153b2e765915f1c760a74713515f85320a6c7d14ecb9bee3c7c14f8f0a917b22f429a8531115522f64578523117924ae49583e907c23afa495cfa107ca3b2a46ac92b11aa07340e188eaa2ab46cc3365137840a0f6289ac3b307b144b620b841513f544a66f68e590522380a2b2c2cd0ac9334e6698716a20b022403f801ea17f08bc6e5505f84ba07a242cca1b10b228aa824cb2716ea0c945a84ef99df2385414d8f6896772cec8248ef5051a383a824c291052a37c259dceab1d220a6c6ed49518c6e07aa48ec5af2231224e3268706911f14e429888da87670f444ce83b320be47a2273c58321450ece82f8b29217e08141e5888f08d60ecc505912f12a10ece85f891d1436417c59485a7111e08140e688e91676206c40891050cb620643f884711426176c8248a111126024c89a8a150766139a824d05f1652247485f8a1b0b4e2cec40d88112092441259dd0bf20be44a4594491d840a223c235905f16520734897891e911f417c59481cd111e247a488c5db0bbd225e3808af2911f0f2c10290bf111e247485186e90ad2053482f8b290b4e225c59d8857103e2444894ca1321df176c29885de912f225c50d8d2716dd247685f820521de225c50d912f123943be1e58205217e223c48f82050b62417c59485a7217e224c48890ef103620448259104a1df284c2ed852b0bbd244669380b911322dba447c88f141644bc48848938b622844449912e81df03bc074801ea1db00f40208568a19f1ce429891c6a17f417c59483d10386267282fc2051ed716bc8224f65936a0eac0c9814d02ca43b40dc4f5f9022438a779c9b514a60eac0c981b9029a05948674ef189be007a6cac68109c135762d884d4995318243354c85806e00ec2b44c5f806e272206ac9b501a9316e66d816f1b2931161fd915f07e92f0e416862b04e52dbe818912c81ab035426bc9b5037606e40b284d681af035c06e801e94a70eac4da81930b0605940dc8569014e00ec00f4a51832e0654043c08700f6007a51bc0a701f1289e0c98d27136a417c0dc4951839a24421bbc129017244da102c3d106ee26741bb8951040a2ca24e8c1bf1235251e8df872e8ac310940cf83f88a13160c2c984d2840b0ddc10289c90a110ece509851d14290dde5138561128e0ddc0e683cb040a0f444a884e50766274439b81c31392305447c49d18de2176409c855f2056213c59d81c313a1289e2b089470bb20ddc37883d112a2139410283cb0742311451b8737190a1c4c42b881f0bbe289c29889ae935726dc20b89aa946f31141d98561128e0ddc1e8895109ca08141e583a11392305439c88d5144f289c4d548d592c2071c46a43b3988a15844a3837707a22544272820507960e841d989ab0e7226dc513cc850de21c4c42687bb124227244b749dd8c1e1bf21d9c40703861bc409c85d90abe20043dd89d102aa406c4e483b293a3272451649478ac208141e889c9128d121e01c848686ef0ddc1e8820512a2272452949b5833605840db4377840a216c1bb47bf817244a21bbc56112a208141e883cb06ee0f4410289c912a213641e58205034e065419985d507a226a44da89c912da105c19283190172100c7778f4908b21cc424390af1c120a3475343778f7e27241bb47bf9392069c51381390f7e368c0e18859864a28da3dfc1c3080628da2b0c951040a0f441e5856116a2278c5e1813910b62dd419281a7032a0ccc4e84561840a27244a883cb0ac223041e889dd040a29440df894f10b62dbc42c81a7032e065405c8333003e01ec2018da302de33e22b0c20510b61bc43df813918b60f2c4a883d10ac1316e10289c88f7f0f444a889e48f0f105c0ab892103221efc3c381ae988b081442d4c15863211925dbc763105d2e96283854696e3136c27c4b6b82ca32a25aac0e103712d3629f85f496972ef434d8ade967f10ac07081ba9663464438b4acd8b6a15042fb44b18bc2122c2584a458cba2c42521c0f3037124860ab89209467065427085d6944f06541994a078e8217d23c2c785035d27660ca81a693a3100c6d149c98326069a4a8c2050e8225424d2c5dd08e6464a4a8c1a70baa24a639787310c66249685f86fc9247197438c4921882e406a42ccb6f064a2d32407c7310e6a1c7437e47fd851a0a6c14c8ec08b430a4c14a8f1282d704c40b54485a3664594335420587a208142d084850e82119418c84fc8f832d543e08acd082e281a3e0c41b082a28e22d0c1932385121601b83d10b420c6424247bd93ca29640df89568ef7003400c814e8b430f442d08779a39a2f2238ac9b5038628da2d0c3d1040a119439b8c15026e0f2c2d087148ee31bc45e245a1879604dc1e883a10b4a16843b8877923922cc23bcc5a50e02295c4a347718de2251a38ac5610b832f143788b288ac32ddc5a98b291246105c52c44e58b4a24821d9cb77038628e21bcc0e502510dde8fa8b50840b2dac215845708b2) (ReplayFast.packedGroup 6 0x11b4303924910fe07c474786e1248e119c0a7916519b222f443b8fbf1ffe0a7c72748778c22184c30686071ea51b867478613117e007443f83390c0e00440f8924910ea2f5c43d8cd9117a21dc40786e1032606946d8887299b311ac236860d0c0e16c466c487788be181c00881f1117e492443a860d002e19ac407888121be2724215821904e2464443b4e8f8c0e004443f81f1117e1844924887508de11b43068123024a0464233845f17ae3a3c29e85170cd61a9413c842710ed3a3e235846f0aa2150c2d88825214606943938c130bad2f5e0088613003a181c0a786fd118f46fc399487f8e8217d4092846690f711bc308846d0c1a4594287851117ae117a43ccedb1e520a3c7dc46e188d61834303831908b6048408b81250cda06e4268887b10fe1b8443c48bf83321c849248731117e184400d831708b60a1c1fd48bf83321844309801d0036117c8708423066e0a1c1fe487588d6184c30391c510ea1c8492488c690eb11ac8e286130c0e1bf4308860710ea46fc445c6930e652216442888b06aa0d7c70f488b9eee3f2c1ac8e2e910f16041ce48859f2e39641a88fca91071834303866c90ef005c30682170c0e00440f88613003a0ce4308801b051217b444188851d1e221a43ac8990c0e00440f88613003a0ce44078bff0c22006c144860d111622fc18b8e1b084e10ac924887710ea3a3e1928b3a917f11bc308846d0c1a1a947088e8f117e220407185169ed316bc8514d3588d611b430686070b6a150466cc4cd099e024c336489f9a6a3364117823b1bad203e4078741113e21c40e188ca913f203c3a087372492227a5c9c5e71165227e44f88ca918f1bf439948b99fe63c9c3598ff4913f11ac8e286130c1a181c37e87330b8e1c848df888b026e227c44c88bb0b4a14c442988c6913f181c00881f10c26007419c86110c1a2e4c44f88b90d22100c7a88e2f067e3dda44ec6a50a2d203e407889c919309740f6480f88d647143039249101d222e0c0888a913b184c303924724961c84924873520fe227448e86fc913b005c00e801b0022487c43881c31192227445b92390d223f347b483e51dd5492e39892498c22181c34952478c22181c8df86930e6148f62ea8730a19f158c2cb4e8f8d36223269acd351d1e08847294ccb8bb6433a2f6cccb247a17b46e9823319a94916235846d0b72134a297c52f1349222e2a8846d079a05ec383859691132274464889511120edc008801d0036005c90f840303c6377c70b8e0907d209ec1ec888b1c4d490e3908730916711bc2a888ad83321c842eb48ab9156147429588ac915722cc29088aa89f316fc27c51c58b664712920c46f0aa2064c2eb523f88d611b404885b9099d46a628d91a8a47b332c67a8dfd044239aa7a9c6152472233430a4f45834a175a433c1c710cd222e213888a9c2338447a28e21068a3de27a2c33f067a38c2708ce111e8a0d447a9523b85fe3a7a91cc739119548de45d88b108e6231a90ec4df0a2147c62cd85dea323464409082709853192c34286149843247c58481c514392fee058868923e12fde5fd8c2118520a645fb4c21851e48725fdcc4b17f60a4c610521b8156418c21190ae8ce318b43384c598016004c05d4c13a436304c14c829f18b1304e5fd829d182548d601d92338c6a423a46bc1c711ad313e6278c0aa46310ec100839ca45f302c916cc33052631e2915d22711f148a64978417124d489e0e6896e991b179c2f28546865f0af464641db83b60cba912d0c503cd46c609091b0a447014404b4c4f989e0a6463c5221839e256a90fc2890c22007a90ec28d1809486e6408c4b05363012908c5e50e8531a63188265180300cc0f64bd184b248425e6cbcd18022f4411d8c68a4331824349521784d60c8a90ac2ef0caa1a8a901c4c901353186630844f24053186625845318c1484e028804d05e5482e9058a40a423194461fc051042d307632a821298372b9460cc73915c5303e02b821097bf3014625821d18352f365e68243046e303a5e6cbdf04722f325f9c03101352fbe5f78c1917e608d460e4c19845208746074bef97f6314c1118c1897cb29942f3869b15450aee15d8be5058a30fa15dc2bb05722fba5bdd0c52409168e2d18b7aa41f189c36f86f2a41b011c8ff520b882e2d72904c6550429481e2f385e9014e04548fc520580920b0c8ff5203889a311a900c17500d947fe32381faa3fb029c07b51fb809219140fd51f9809a03da468c8d113ea256c0e688e491a347e40e181c711a147e64bc81bf120547de32a90889a3b0d4c1ab8e32997732ec11c82371a3932ee71c8243197505ae0bc816aa3eb02c416e8286a3e71a0c5ee51f185ca0a1a8f7c07123db1f9c3b24f419e8236841ae8e069e830d1c1a28d8496ab10ac5aa4e1b862e117a6d8d1ed1b62386c1a58f40a3db47b46d383571c1947b619f83411b1547868f083570682383a8f0ce1f06963d0a5ccc5311731475e28f852317352e662928535173147562c984bb030d26962ce89a4a3a3059c21481baa39b052c2d985690ad618e405c80b7090602448b58186a39302ac1454f8b806a18bc261848296a33e2c78086c51f112a6632f865d1531269e4d389e3074e2d424d3c3a90772269a8e3c2cd050d47160a58568a387470c70e8dd3045633028e1d1c3043e08dc66a51c39a0a)) (q (ReplayFast.packedGroup 6 0x115c18b812525a63f6c7f086b71fc902862328389070a028454c8fc71e6e0a3c77240a18a9e16c403e80a124d530561e58319182a10fc06e820305e54bf61a383e515f127464e889e4896b12d4966c1a90f7936a613c826f0ca2408225ac0b9034e175425a8da912f207a4966811725d2116c39852e98d224ba2966c9791f371a448f04da981724864970909d0d26119c33e812512f23e6c7c786b71f2512d60d381950baa172405b80b90632119c22f86e1213a1ccc37d907703e212d46d451e19e0a3ddc14c8e1e9b532ca45bb8b530d2247841928da8896b0e742b48483012609e413784b5072a0e4c43d509d8e5a4b849664a978cbe2a5a1bdd09d06f542fe32f90be90a312f4428463d8c7a403a97dc3fb07fa108480652f982660fe297bc31308bd4bd648281bf12f93e362a492e31f194b1e2c0858307350e762c18581258e0e72937c9e112fa49bc4e652f38bca069480985d701764bc629f84e0a5df013404b52ed93c211cc4e64a7d8e0229f2975cf911c3e08ec68352e99f0606b46b152e784ee081c101843ea5b3246c1878a7292f34b444cc83b712f1269e4d392d913313e567828f910d723e52971c52d25c5423e31c803b211d4b962be85d6a5c714cc49e52e18c6618d42b652df9e86235296ec30b123527461dc89d0a5b70c1c78952d987622bba96bc49109a94b567cc8bd91d6d45ee05580ba81b303648bd41ef8c7607ba95fc14d03d2222459492bf00262dba95fcae305064afa969cb7708322b8a968c3b9077e29ca95ad07925694b3e7638ea5053237ba966d079090615b2965c5e7091a21ea964c68f13494b1e103801ea58b02c417b52c381e2007a960c5a50bb61bc481652bf880609ec76352bd839a23a283ec58120f94a269448ee28263064c09883aaa577038c81441318372029c098510da37a44328b4c4d322d213428c7c701231d4ae6028809aa05b14ac239902d0bbd4ade2898517091a152295ac69d0ad94ace04885b924b644f2874c3a921d14ac605b92afa1fa02448b552ad8752476a955c3cd21fe0664390885b084205241fd83f901560cc405d8e1b0eb20a1c39986030df9494e2d99252a5531bc42af52a7884e386a952c49124d10fae201827b07d511ee2d8847aa5474034865888b8c0a183c445527780f649da950c14b24f2208c0c3529f8606102c34d84550db220f43eb529da2d6063257dcb7316c62bec42ec6f110b923fe32e865f11fd2cd6208840d166946c68d88a38a5371a6c5b891430dad2dc634d8b70a533002c00680f4a52f051c0a6801e8feb14cc34884ed0db61fd4420470f8cba16a42ee84730de21c3a94ac5f10afe1452949d1c1034d4a466ff854d1d3d3d0e7bb8eb307ca3d0a947cee91f960a4c72c528d8e022cf2945cd6f1a8e0a4c6aa4f59a5163b347ac83e51f454a2e9458ec107c23aaa945c3e907c63d42944ceb30e163ba2943c2890c0607c2942c46d0aa2165a519c0190aaa28ca941c6910dad4a064e181bf126d49fe2ed90daa4330cb43159218a4fb0c243488f30a4f72f140e48a54a4f347142d9885f24a545ae2c1916aa4ef037418a82030252017c24a8542a4eb0374106926aa25344a493a829b051a3ba293acf3b052a3a8a939cf0d1bf20a7c79252718af616240c451278b02449a8c1c15d00bd44362dc8091221a460a937c4730cc63fba690cd211fc208ec71f526d8b0e154c19c839c910f057c443818ca2173c3478b85591b3d3c262bf910a9e033c0422684531e313c06784844f1ef93bfe7828eff09c63c0277ecefd089a111c2298f0a9dfb49b477e844f1edd49b622484451df549ae248805e910702444419244a36310348d8526989aa133c317908ea4cf16cc92b5265809a498e017809a9183052c4608d2a912b225469552618b72061c0c4809507a943de2cf90f69297252c0e281d11431252e48d81c911d11c462dc91c5029612fc0c340778a6614c428f894a80eb2dc48a186d8800301d400080768ae71c442b98718a3b314b432e8cfa90bb17742cf885ca2071bc42cf830d0cbe440c8c2485d8cba11cc42e8718a1d31c04874892092471bc42ee859f0abe47648158701109e248c5a1525f82be023c1e7818ca4bb03ac65f525b82ba02040c35259838a254a92bd1c524a61bec8b05141a38a494c31c9140a4ab16dc09185f0a4a7052c2b552518a5a49424eec60313b949462ee84730b5a438c32e884f10aa40ac828855d02de12ca927c40106121152926c85b006e491a925c5b50a7617c2923c72107f609fe13f80baa0a715ac6d886e908e21c6482984aca38f471c49751f182ce10cc1d551d78a7e17c42bf85830a22174c0da51d58bba473a098c1650262007a8e3c409124d25d632f865d12e946c62048a2ca33f467c0e281c911bd467e4b581d1119d40f62d488110fd61c5c38c85750dd21bc425689e108e23da25a8d03d16a124b62ce892ca32316b48cf48538b4a214a67dc59d19f5036e2ce80daa203049c90b50a58a4a475a68ec16103690d6e1ad8d1c8b4315fc8ea454d851a1682097c54d025d417e2ec91f09fff09448d84ff58c960cb20b5c04f02d53bc634491c69d1f00cc82f4db18b5e15a266cc5b720892f5e2d89100917f145428984951de121fe86d8535103a20f436d487b8a9e4292410c4db104121de0c98b548dc321d4008846f003a) (ReplayFast.packedGroup 6 0x2842728205178a2aac59487c98de204e4479918487d7180c304866c86f71a4436d41f593ca4b341f5831902a64b441f583170632028427287c910b62aac571865f100e31745a98717083607d41bd48078e42066421092f925251f261f5831715c62ddc969869104f61f2422d92d48f9342dc75743eb87d627923dec957060a2b8a3bec4c90ce50fae0d483eb0f791dee57182ff1d263bec1498df28deb14f41bc45bf97ce2b8a1f5c0a10b7e17041f545bf88be0664390885b21c2108c949877b134e155409983fd243633f40c78c4718d61acc63643eb8142117c20384e5100e16fc399871b237e04dc1f592a7134e1df21f5cbc511ba20043e48b7716522b8c0c883ea8b7f02842728bc50b7e04dc46e902b109e464437a89d1807a42122dfc1a7215e16fc4e88b28900f028423384e50e5a201c95389a70d223c147bb8299051e387c75980b9016e4a1a403cbc517de04dc83288dd2056213c8c886f596522374815884f100e1bd41dc8f210e32018432d827915552fbe0d380b7032a0a0c83b89d115f32af457c8be784f61a4491d49d182720ee46d78d971b420f945bb4979814e03d23bec6911f2d02867b580a10dd21df44bc819910b61c84859814d08ba116c5f38c6492f31df405086e903522fbc39a873308ba116c38e871f237e42040a3833912f2274434892de92f30c6408b897925d12fbe3be80a1259a1ba4444814d062e4214969880f16de004c1418bef08ba115c71f8ecf05263ea25f7c31912f2348c22d88c79d5e3dbc1498e188efb1df496648898ada41e497091608efb231c1d080a10dd202e4444819910b61c848598137028e1ccc22c8d7d203e492425a868f07f60e041bf8b6f07961d643418d2f01ba0bdc5eb86950d462a6424a805f00c21df479089e48efb1df441e86d50a5a2eaa444c8c701421ba44448fe517de1cd439984590e3e02dc14486911d9a3c7c1478fa297df231c44480a10dd220b405c880f16de004c7ed8cdf226a0f645ff8e5d08b21ca45f780dd040642bc1774bef8a9e0a0c0d285d70d021a4c5eb862b1ce219745d548898172231c05086e907962fbc7ed8147079602e484990c1067222245b780131d6a109c10680dd05ee0bbc33e82889d6b3f6c0a390c106720f2c05c90931d6a116472e92bf15f13ad67cd8464918f4b3423380a10dd202e44638fdf01721b8422f81a91d6a07a40f88b6f00f618c49734eb581421ba423380b9118e1b8422f81a91d6a269c66f843f16de004c7cc86911f361ccc9808f431fc31c7c1444eb581421ba423380b9118e051c37092a71d6a25e47cd873326021c7438f8339050a1a447a14f9b8e5248647cd4eb581723ad2463d09d118d02867b580a09f0f0844109805b0f5d31be7e58f3b0532396242fc5af0ad6217c6d84823897e208c2414c65a2f60fea25ac72103324a8c6be40a1a59a02843908c65033212d40a38d7d25460cc463792fb08ba0c5c3ac87309afb1c841fe83f9243611643984c6f81421c846328199096a0f2c21083f907060e04390819908420fec232814d03d202dc2a7880f16de31bc39985630df635f469784971826165a6bec54f1826063a637c72d0d061d6490c869301ba3e1c5eb81ad153235f2632c4b501424b345f3c7210332153c05b8fdf06320c5c08b897917ce116c637915697cf06642a783fb031e31940d68be69fbf066405b8721028e153c870845f2546108c1fe8287031e1d648088c129e4316b40a981769df345ec5fb9150993702d41454c15892221ea050c0a1259913b683685d6814312d40a684ed0142117422b8319062e07a49698e3f1f523f9c83f8f5d068a2ca2050c4ed096a05340508cdf07b244d460a8c9b08b21cd483286911df23f341a28e5a99373f9497f906504c63f8c79086c51fbd305689a83d91fca06a48428c9b1cba1bec34986110cfa1a0c60a8b6e993711643968f5b1f4e0d1471e40a189da12d40a683cb01422fbe0f492da870f0a6472d40a18796053484992191fc211941be888901421a4c5eb86fb1532402a050c465070e0e1421383cb0cfa1a0c5b780a117de2f9464d4fe18e521cb47cdc14d2126153c0d290af17ee39c42eb8a990d0211ea7c3ce3d1e420a647d344ed896a13b47c38fe1134e3f9485d84b5035213b47c38fe1134e053422f843f1f361b844d390351ef63c1c14e8f96a06b41948958f9980f646927c3c73508ce40dc18c8979024a3e647c384e31f1d3f8625a92a725a613b40a68fe112f240d485dc45b0d223e0a81ac9791f3707a47cd4fe1896a13b43708319028e05347f087330e3a0ce405b839d214640d475aceb516dd3f86832912b1d6b01ec103826e89db051c0a68d230e5a13b44d38f7b215e20b475a82931c4513b695392d309d9348e23384630632254469189791c4a3adc1498f7c89db1cb4276897921263dec7c28e2308b60a6478344ed8dc20c64276845e8b7f04d485d905489db02dc41684ed073a428c31a8483012609bc1038b6e89db0e3c5b7807b04dd12d642d84b489d313a42df84ec896b4b3425a8fe1017246fc398873308b2117437d81f125fe0f2c96dd2db26032be4541869103c60c1c6ff52db96522aac348840325b54bfe7658fe596ee105c5a94fe1896a4b347edd2e1035202e40d38693213a02dc85792490b92065433e801f182a48641ec81630142)))) (q (q (q (ReplayFast.packedGroup 6 0x13b609b8cad0a7e2e342458519123a153c2f288550aee414403584ad152611c40d282011ed20bcc39384ec934f20443f5871922ce12b24a7c53311831a4427547ed8fda063a457c701075a1c4a44ec62b0cd519a6334801e912b02dc05c8162910f080c13947a781ba080c18a90af05e51dee38181c113c91dc628f80c916e11c0e0508b948cd3058c103807b01be125402f45c196ee10345ca45bf9ef60d7471140f19e82385c79f834b1b5d02860508cd901e1137e3d78216898739447c8821f1d1912f630686130e0e4a1225ac6070c1a19aa1c7c46f09be34aa122c26f20ea09e2104d17b21ce0be20f9c60d08da1844237889c81e30284078814b03e604dc25840f183e603c4050885b034e175439890af032a0ccc12283d11556197c90c8dc71f8e3d9c97e8ee483e703c405083cd21fe118c2338427048a07cc1c7820906390e3e23f8a990ce63e4c1c78b2118d62c321c7c3b7155507ce1e6824508ce4aac87f8319237a152423f92e31fd63efc7c781f306aa0cf4802907f1ec509162338185034e49c401781210b9217548a840f1814203c41e6824510b6051425a4245814203c41e68669014203c41e883cd1556197c7f2845908ba069c12286730b72496c4079031007248647654245860e3c72078c0a111e61c0c09b80f1096108260a48875256107ce5908473161903c6078845b05f60284381814511e6057c95581f503e608241c7902f00c22ca4555865f076e09143d388550ee215ca1c7d2ab028a057c0fa838f0736160432b818d00a22fcc70d8214871f4aac0a2907f06721c744d3873284130c641898251237a091c12992d3230215249718fd51fae3dfc68d8e371f3e12a41a88b0c81e302841c788f30e0604dc0a480f100c2082462e84bd0b7e02044078d2b03d202ac5558b290cbe0edc73891db0992130c90c894f061e3bfa2dfca990ce616fc2e044bd90ea434a104c38f01e2028422f8703029223cc8708427097a0204048888703d22ca40558209112a0edc3bd4895954a240c5418a610de20c1413d8ea284131cb41044887826e2be446088950b3e17742af8667a056213c8c28aaa897b028422f842721c20e3c03080f10e06052409b88f3153219cc2e084bd0b7f152497185bf1f6e3e240f78666871f0e3c05087030cd304dc47984b189622ca2333c3511c8d0e3e07880a102be40bc3398a9908be109c870870302920e3c2df84bd816e12f22dfc54925c63c9c7db8ff71f120d5496c44bd83d20a0c738438f8e0602840af818d0afa15ec078845f084e43840a481ef0e5a1c9c8098283041316fc98040f1841202843818145034a03c4030809500fe0e3c39084bd25460ff225ec149028a04dc055801f11824764457438f814223cc381813701e2018404a85c1011e152403f820908be05240a281a919be10fc40787711a56029c055838f0979170659091d9161912f69718f8d1ec23cb47de833d25b90e3e2a4872d20ca0e3c5e882e916a222fc03b88b90cba2d041d48b0c871f09c482d82f281e30824050845f0e060e3c078872108461ccc416827904de194431582190cd6057481740f181421c0c0a488f301e216e481785890b1e164c0ae88cb24d24ac425e91690cd2199c695911f202503c6050845f041206a421f870311e60e3c0a48145110e203c2e085490292051407880a701562f9c4e881f10c6209dc17488bf1a452f9e13c826f0ca219ac315912881e3152400f916b040606341378ca304ee15fc416864b230603c4691488790ea02dc00f916b24ed0e3e3938149028a2f9c81785890b1e057446590d684130284381845f084e46f4870814911e608241c7808f0a92221c394882d01763be405380ad0b0a144403b8c4d18ce31dc1aa92dc934f05148608338871f117c21391bd21c2057c0a48145031a0e3c4d38c95110d2be646086f11129221e8bd8bc50de22be2104c0a10e062ffc47991bd0292051409b8c6d08be109c8de90e102be06342bf838f134e221c2a48209192a1ccc2e8871f0d4a143c691c07720023ff43598f2c992b15f42bd8729101e404c1ce438f86720e3c3058ca297ff23cc8de813717fe31b60308bc523b22eaa5ffd1bd17cf41946d449a790ea02dc1ce925e8e0702848df81a7032a17240c2802f24e24544381818491e747142d9814b1a62495c235847d24b640c23fac59f07311f2600580ba8603029c180470390ea02dc87c44b198ba2f149568b528603013407a41f5873e0e5c3818338814302840fa83010e8241142da847f0f9212c482285b5040a237417d89cd0cba238c4f085dd08e61fd23e4c741208a16d423f83ed096319cc93743ed840a0c6446e4301860241143a085b507da081404f81bf0ce6269c479894087db41142da87410af6179446e83ed013e19cc25881bf11fd0fb6231847f06261fec1f681bf1282243c4a98be7125d12f625f84bd04f20106020917086032ffc18044b19f2605d469b4301a09e16b43a088dd230217d42328b4d040a1464339830118d62a6c3e48b10860319cc5d381530cba3cdc64a865d0b5a2a9c5de806b060212c456f8427239531ae32e911698cb05c40ba91d8988f0ee442e4bff8e822fbe09285f497cf11cc13d8ed6936311cc4d849a7837e2412479c66300d634da23fd19308fd23763a0846683eb07d44f244e590b6201c89b41f583ea) (ReplayFast.packedGroup 6 0x1bc44614a95839227160318b14933b018c5b4466787420eb41da8666931b07244a7c0631735248e1cc904f0bd6070403189c49233018c4e948c5844e48321ccc1c900c60e62461c30d0cbe0c9a42ec20724d5208e03e816924e920261d08716900b14fc2f847d78c5e19b2257c48b0a3612ba3eac6350c66428a388cafd14d21c4457447878a46122c06480c78d36031a0bbc177221244523bdc523091603243bd478588322b523c1c1c3137112c61db84b08ef7106434d87848b5b14b42d64755809a007a388c5a922351bbe15e827c8db300940f34699a4620e6a34bc413158100260048b2e8ad7404c27044f580ae03d2279c51b22fd12c63318572873307044e943278eaa15ca140c65f0cba2a520d7c5b70be106ae2a5870102ae20120a8c6f10ae5031e36c914309f5031629684f281430eb41da83bd1319018e3bd84b10b6e17c403191c5029615ac23586391046061c0d39257032e11f48b54063814200240a88b90801305443bd84b10b6e17c405081a90012018c06292572396031c0978b4f16e62c9449087bb09ea2e9a097c5b70be217940cc885b0e4222cc0a481452546434c05b8119227a0ff41fc916b031a10f41ea82030502017c2c292f2818f05443bd84b10b6e031492b9258818b1dec25885b7018a47140a5847d08d61e0a062c1510962413c92c406387420eb41da8aed238a052c03191c524f2052c01a818480c712fc0c2400982a21dec25885b702be0e6495081af0ef612c42db815f07324a840a8800924be4962004c77b096216dc0af8399254205442f885190ce61c3c92c853f0e222c945d38aa7061a16a45538bbd118623145b984db0916064420683ff08aa1f4c3ea87f710221fac27b88350ae6445406381ab018a1a5c34c86ef0dd601840318009030e0c9c09b812e8e2316dc2f885e50332216c39088b302920c240928f031e22314422285d725e63c7430186090d1a0df481c41af876a06bc92f81c512311c3e32e8a9687331dec0af84b10b6e17c4827871102a249620d7c3bb076a29c20a8c151014206bc1cc928d16121c3c5bf4399814205440d7871307311c660cc924c8e272c241d48b3c873312c4925904f014205440d7928d16122cf449b8b8d23b6030409b878710b62d720d7c1510ef612c42db85f10142057c1cc83a10312063409b8061035e150492f91d90e2506be0a880a1161206bc49b471395fa0edc543439982a21dec25885b70be2028458481af126e150442e8b7e835f1bc405081510bba167c3bd84b10b6e17c428c84f316fe492c8de8b8d1526136c8c2884f0fe2253a0a8c77b096205441dd83ad076a06bc1d085b715e62c440af8189031a04dc03091d8835f1dec53b91bd15e505463bd84b10b6e17c41cc853f0a821c642cf854b0bc606bc42e865d0fae2bcc58f81510e0220120d7c59f0aae152c5d18b111686248c380841102ae04dc42d81af15f50e661cc86f1014206a461043998e3217742cf81c5124e2d7c48f83990e2604dc426885b0f76248449747198ef612c40af88090e321bc43ebc5b70be215042cf85190fae2c4238cc77b096216dc2f888090a82497c28c84f30b3e1c6454d4809838a2024378891e901307143bd84b10b6e17c428c84f3128207143bd84b10b6e17c428c91bd0b3e241438cc6910e3120162458b308faf16b409b9255030d1c66186865f0e3113ce2ee847309e51c0e32f8a7e896312c40e287028e33444c38c4783a4b645da279c65d0b5220120d7c1910a3e178c92783090fa61f5c3c18809107a06bc2799282914f1eec4ce4667a1fa057c57744b189622ca22afc48d0a7a49a2258c70312ae229c050877b107e2f142cf85dd0de21d0c55281370962157c8de8666954b02442dc81a910b644340c385c116ee2d4c21c8159064a0ccc7ae49b7892244f2453c77b107e229a4d3c3cf22e9229e1da8bc510ba2eaa41fd1c508d647323bdc0a10ef620fc453499d909a43da41fc1c5107d229e050877b114e0534471814d209e27340a689b7133a269a4dbc14d0cba413c2f2854f195a26dc0cc872110b602e42eb812525e6180c30486810cd649f24dbc9b7133b0ed44ce49b78a5a19744db899d081a40f43ea924e95070804139474f8a5a1d3a4d3c9e110ba2672453c0a10ef620fe0a689c2900b156c402902b20a2213c41f48a587f6217e34684e090ab16d4246853b099d20ee23690aa829b07040a643b187720ec457447718a660c1494d414d829a413c94045ad8bba19748e780db205615d442790e289db04dc42d414d89da06fc0a689370e4206642f2885b016e02e434885ad2526155409985d707f20ff434687ed25e6138417182e1252916b605c885b03321c842f2854f195a175c09292f30c061824340868d0d0e19ac1fe83fb20ae3e522bbc5af190a217a0a6c1c1029913d642690e2829b0534276c3b91611120e32e8afc829b053494041ff84d20f720a6d04f029a2dfc5848c47172105368278b7f195a14fc28c85af0b5a19745848b8d09b6122c4d387f910761dc427a84f7017a06b406381ff06f632b429f8b8d0d321a5c34a82fb0d6605320ffc1530b5a178c0d483d7251a10e46318b30829b2b542d785ad195a146432e853f171a122c829814d114e2294827836909da438c38c86ff0dd21bbc40690a30f3a120c42881ff0c6a3f747c883851d19)) (q (ReplayFast.packedGroup 6 0x1ff42a68e949c4737d471782911bbd385609b89c8961b06740da4815846e08ac6e745bf961a20542df4e0786be381a709c34916cd371e6e3834306b238226e3ce17069a3cfa6d9c133201a108419c44b18046186c254855908ee12c43324daf834e04c601b8130900f201c42d4dad879a43826d5c42508c536a60ae8081205d36867e68e351b2f0a547634d91850e108c1444d8585b2348e28383f69a3b138c25184749a3716dc2fb438b8b060e2c5bd4bb397661cec39c8b9496f71dfc10b805b0b2d24265bd81e6821b0434278890899a7115c1904ca399a6326c651835f068a36aa669ccd31a3638cc1a78e089a370d1c1b08e1299a7360c6c383491b1d328e64d8da3069a370264dc36306ba0d2c7aa4c998026003404b464d8c9a43744494c9782fe069a262c4c50ce5325631383630052079a3d8c0cd0ede1ec2636c61f03cd31ae10f81e6948710ac5214c678b6a4112632cd2b1391157e04885b90abd318e0268a3698c303cc89c4c5d825a04f24a5c94b141e24540e38b04989b266446981d1131d235e8cf896311ae26fa623cc47189a36441a38e14989b0d741a28dac988f38d46e1834b1ead308668c84a91f692ffe00d8011017518e631c916097cf00b45e8c7df0d2211d226ec4dd0a2d2ece5cb873f17912e0e2d28cd296e302c41414b31a27e064c4e489b516612dbe30e81db08ea1f7c3ce4285850a4b141444b6796ce384c7aa83511e8d2d9e5b38e33067e3dea5b3c33d068a388a404c185031a05242c4858f02ba20225b2c5e924812d7e51c81c7125d2d4640189c8969f064c87381b4968b143c289849501e92d0e02482ab03f50276028824b01392d066f98e1d0452373259cc193037112663d78498966f108c21683d68143110405083a28ee71a2c142413f8ee604fa59ad2ed13ad2cc67b29292965f038c8eb4b2d879a43f2590c38505ce09241084b0d9b5e36cc1af8d8495f71a3414349a78e42269a57cc18d08be0144128821495df44dc1eb4aed8a3e2dc2575cb3523612ba62ce91d495830454932419b83363472552c68d19351276291849c952b02e45b74a578b3e295a545c01d0022053a534c631201d26c683289d10e65269e3f683fa934315542a983368193297c0648a8a931b16e48b444ed8b4a13b242bc09510ad0ec61d8898f07522682453c6530e0d212e239884a90ff00e48bd48578b7214240c5483388322cb240ec5511065202681885d68fd731dc1498c308e273f2c76282911e2d1c460af83cf0d31199e378918e8a5716e480c44ed8bb24aa2259c203230503ae07592c289631f7c41544ad884e0f2c8d043ad841a460a0a6c65d10fd0026004814d1711031637880c486f716240ae90d6829b053403141ab8926165a0a6c0090b4a0dec1d6814d03562cdc5c18701075213b20d5c14d075a0dec2f581ab0b4a002429585db2582177c59c881b0e020ea47af414d875a0dec2f581ab093616940a6800915fe2c0c574852b0bb645f438085df026e206c408871122ea0e8487143ad86f617ac0d5814d00120eb42568b830de212cc2588a89134e04dc29a88528967176442b881f21b512b62f581ab001205341bd83ad25822e421d6c5a515fe2c0c29585db22fa11cc2ef81371036269c40887eb14d2198c25683ad09650dee2f581ab029a126c93341ab801206ac00488091712176c333837b0012169429885df10362044584928d17221c4c87b437b80122e240a691bd0cce02441bd480980122dfa276c6f1114e295c2768b588ccf20fc0a645e3829606121bdc5a50bb614c42ef881d107a05342dc910f026e00242f1885306f629a22f1c009151a0dee32f837a8b5316048b643ad80c215d44048184834306848a9801e864f3194928414d8012270c0048327029a2e22193c009064d0e660318b8886f70c1c1bd4327838606ae0318b84825f009431181e680130e644c681c900c600241d683b5136100260e48063073226340478667093606a4004885b025e052c0a48145016e22dc5d9801f22d62c5420283090de249dc32e832708262b62004c1c9131a0e643338a950cba018c24d8bb90b6e497c2f891410a7e00245a488a7176900262d485e300122d9c0d58b64952b07240318b1893632c5457589af8b6e497a097c5b724be04ba4c6c1c90382253a490c20700bd1a5e09992a28823104434b48c38fda0ff22fec40d15090e661cc81c900c62a7a2e0c6f1064d0eee0318a9c87330eec333849b0ce6198c1cc81a91242216c0a4830d03d217043a185e50b6e04bc45985f102be44f4092818d18a217b410685fc8b83325c64c87fa8777199c24d86730776198c1cc81a90b8210e459a83d51f0117060e4806302be0eec333849b0b8216dc4c68b6d16324a841ff88c3176917060e48063077606a42e08b6911962ca48e683ff118649ea4c6c40d00c62db21eec03d03d10e661cc85eb03820f74031897687bb0704333849b073219cc2f586630776018c05c83dd03d2264c0f18e1c929f018c4eb4923936226ba333c667209e17ac0318b9e8ccf199c491885b029605240a280b712420724031894f162a16e441d840524d204943a183091e31248642d817f21a6048463088b2914f1c0445389208ccf248c4c681c900c620fc4ce840d152a0ffc3338bb3168a2a5e2cf86f121d1199e333910d237a052c54e8bb31187) (ReplayFast.packedGroup 6 0x471445484b5119622f60e78870916322a4466873b096a22f42a1846b0e8648dc7f5455d838a157443544b591523f7446684b511623d0443681cb10e122c630886070d260c2427c88b10d22197468f81251e613d062db8f409fbb233444088a90aba07144364f4182b63d02432c1c903a221927edcec71e320a447e644bd82b612f27eacdb120ca3da23bdc1910ef53e6e17580f89f33166c8164f6587563d948144add82b62b72703cb671f2e381c6e34f9796ce0d546e34add8036005c56e4e1582ce006c00b91f101f240a240ec7211039319e0cc8438971b16cc2b4481d8bd2067c40e48b38bca22ca59fc3ab205210ac08c8a3695bb44fc814842b01f122ae28c923f11552b6e2e685c70b2d2b5618f820106452b1e0608adc957f2e3434d8ad493171ce455546d986b21b62446c61b095222ba2f0d02f0b7244822e1c5e10b8622342158d31167e2b8a2f0c5c3111a10a42158ac7121e2b8c56f85390b362b9439c905f103620443338abe8b87319c4c5842b15ad13ae2f084db0b8613aa4c5c42b15ca10ac446890f1f2e2b6c66c898b00ce38548ec4f979ed610ac56f4f9599de3e460848ca08f93029c3e48a36967f243c0e6898a911b223459f4f8d952a081259fcf8d0856262a446c42b157e10ac2128f9108520e9c4468acf064a272459f8d2719be2a5420182051e7d3e46214842b158d3e36214842b158e3e341e88b3e9f1b21d44019175167d2d5665c82271b9d2cfe212842b06d2299456789c9157e337c201832503c600dc0f48e08833b17a4070843116aa2cfc18b8f8d0b9e06742c1859516f6182432a828905e93e36070843116aa0c5c17782f7033a21127c4c46f0f7d3e0610f8f0294af1bc438083a914ad3dfe1e691889ecf0b6418f44eb8fde13aa7b2c0e1086d3d8616c82d716713d7e86281da9ebb43b45ed4499a11a12625b8c2cb16e13d5626485489e8f05740c64f438c161c1419c839a9e6f10842314f2d9cea08d47324ee5902a33425dbce671aae0ad474a4b838aaa153c2e79292806300c40a7403f807e12025b6c17f206e134a545ca8b13912d3e42d89c9087d2d260c98b4f168b00dc0d343fd9dca0ff2592c91d04091ed615a804920ba1eb606581df8ede1e8a003c1dd04fa1eb43da9067000e077a07dcb4501f518be31791608f63029415e84f10f6209f258fc2d324112c462cb838d09bd2c260928322959301140138621094634740838ac88e8b077405280450e892bce09080511ffe085c04d815f21e52916017812121cd23263e88664917712a4013869116dd22be01590a88ff3013c0be8096897f12fc3fc80989133049418f489780662322426c665176e01ca40bc6930e3e404a0a0c6e7067104b62ac802b025a1b7c1a7814089f313e45dd45678882157227cc4f9149a11040e2855d129113e627c89d7102e22ec693856701c2411a2b3cb19080a13e44eb83bd08822b6c2b38bb9165e413c5d88b9f07ee1cec291865d0d364a7c5b6842f07ae3de22b3c4f9039e275a27cc8bb09f22ee40e88b51129113e62db85f10a32159c39b815b088222ec8148d311e6e2c647a180bd176a14ec1da8adb0b3e1bc45d8869b22062a7c76b83cf1692272438088af026e21343fa87f709f1224669387be902f072c4a447f9a4f2120227ac2d109e9157639d80088a4f00bc04c44f389e62ba227dc1cb00ea2662238c0e12271039e39d8062818f2dac2cb4075818e01d459440c7818e2c240e88816818f13ec3fc80e71392052c0a28149026e031c0ad9029227e437c2158899164a2c4440b88030b3617642dc85270bbe2064815855d08e22cac44b80a7146e20ec0268da909a60e8432d8b82902f272444c8803123d1fe60638b1e81cf031c58f80e709f701d48f440e78a4227240a580e720be2c92073c9c9028a05240ad9029227e13ec44c880301cd13ee05e88170fee122c29084fb0d362afc215889122f11dc632e8b8281cf074448f40c79132056c796902880eb06bc44c8075163e14ec79b407599b22c242db81af113243d448f83111a622c94595859f0a32441c39b815b205202f489f80c71e862c6455f869b0ee22bb403a868f0ff2197c4088a77237a2bcc21b88af0dd2408a063ccd9161216dc0d7889921ea247c1888b2b0a32441c39b815b2052064c5888a450916031c55f80e701da34ac0d34d31832634c27a1c15b205247c407380ed1a5649827a0d0290bd2005c00d84bd23e203e279bc1af0b6e43d40ad90290a8a3cb676780e918c9200603e87be89e720043fb84f29e431a1c2704a538262294a6d7c193084a36ba6bbc737220d2a16542841913f135d675f8e7f056a35b2653cd77194e12a46ba4ce39da212a46714eff8952390277ccfd11d8e0adc7434ee59342403437385d69daf02548174ecf82ba457275ac6f107721fd2508ca1108e6285a679c15b19e6099c0c34e8d8aa60ce25f9c05117e52e760ad81b4818f030c06349fd86120c1c18588fc88230714506440f8172487a204c4110812287c20589fc8813102420789fe95931f9c3b2806e9587198449f4a0182ba014a140c281155a19845ce4411881a10422b5c56b0bad02be057819301ed1b6631386d886f72b245008417158505660ac837a9c7f06641f887ec9c6f38dc578caf11f6e1ab47dc4e379f763f0c3618fc89c47045c0da454d9c46))) (q (q (ReplayFast.packedGroup 6 0x5c660f8299184d032661380c90532307a064c8df02e2305c2a98551019230f432a8811179e009411b820f08822a2c33e86150c2e18ac31981e7186a31043ca870b0f8e05d41e4420f984e11340b88c17019230f44088bcf0caa154c2a885850af62a2c33e86150c5618cc31a8c35188230bc269870b09522df2064c20f02e2305c22184f5019242b461a85fb0d6e30c22fdc11f0641032627a8443117a1a541078c2702e2305c2e5858517c6145c52e8c350ca217ec5e78237019129762c285cb0d2a145c5f184f5088622f41078c270472032622680c889eb110c10788df02e2305c10d825104a62f3c61a802518da1e5c35b8763186213d45f1804502ea2b7227ac11f063d110e27a88bd0352083c46f8171182e173c2e6845b18560fec0d68be3215a30d411c8a5d0632110a52ec1a9150a297227ac4f50d2a05c460b85cb0b0a094c856851716c913d627a8c42917b1a540b88c170b96161445e8517215a30d455f8695117a05c460b820f0b0a172c28b850f215a30d411c8b3f04a2047c18f8bcf0742173c2e685cb0b1215ec22d818d036e05d44b74b3f823e173c6078321213227e245ec20f117a2d0445e820f02e2305c2fd8651186a08e459f4b65841e05c460b8c4316ca17ec3288c3504721c345564b65841e2d065e78237167f2a8c34d8a64917b05c460b8253186a22f455fc6b5188522f60b88c1704a22f3c1078c270742173c2e685cb0b1215ec0c6844d02ea2afc22d81b712dd13d635a8c348887029c27a420f82e2305c2e785cd0b120b441678be3185606f41fd820f035a28e2107c171182e0b3c1688c2b17c606b40b88c170aa6173c2e682cf07f615546138c2b07c2308c19d820f041a110c189858905a206f42c285cb05a6145c59f89f1047222f41968c34967f110c18b83130b1205c460b82d10b9e0b3c0de8be305a630f42788c3113f208e411b8c35179e13249314443984e05c460b82cf1856110c2e7858905a206f45f181ad14812cee2c4857b0242063258fc045020a01c256ec10300d905c60b888df86a2309a0b8c17106da308c2a9836911bd05c66138add0f2a1f1c10f854f0aaa11340b883c117e205b48e04171889a05c257dc17500e52b762a78add0a9e18a43118c2f246a30e256ecc6b005a30bc91a8a8b917a309a485c049057e07da46fc555066d1d5601785510aaa029c3aa48cd917a304414b8bf4917b0a7c1498c38916b15ec97248b38f3601b2457c4f1115748143d1876f019922a627c8b889147180430186a4911f153c2eb45bf8b7e14cc298893c8b7f24e429c8b9a86b716fc447835b1b0e0d646e0489b9136371c5b348a1802a006407a489b9c26381a447c5bf06b60d441aa8d8e910701cc29b806c87e30fc4837481184a22042440c3110606242a43ec4a91a5921d625484768b2b029c08c850700ae3e6a1c5c59507150dee204837a821b0ac40864873804e2dba438c62917cd167e296859e893b122c24e462585da348a096c625025912ce03f84b290df188468e486d869a483a434c5db1f3121962aa88648db308dc36c486788b22c92180c1150601217e31288ae813b00cc04e408382d2020a0f9c1f301f102d605a885e909702d457d45ab85ba422430491f482ef16ac0bb4209862e08222cfc59f109516b62cf85ac893b167424e414d8e720532432c58924d921762ee91b68ccf167c333408381062172431c06314392076107839e903705cc039481180a22c7a407c03b246a35748cc46a985d647da11fc23f0d5237ec1148e468d53088c10e8f26847f3a2c73482351ba10896112880f0d5208fc11e8cd4901f08946678e65048239d2112c225101e089c1148d04901f0894676822f1e050896112822d045633d2118c231101e2d04112822d1bf908c64088f2d046208e473548119b9a372c11f8dd2901f08741118f80836f17a42eb8589036d1cf644788df0a66274a353c00d003602c426b455d8b72022c0c342e585ca1a9a0fcc1f9078105c60b883c081f303e439e88cd101e11040e4855c901f03e439e88cd2472203c451800910cd03e645980f911411cf607c8881103a228238bc3d122e515ce2118e1a897b08fc11c8cb2896b426425e40f9896a203c07c440f9d7a3a6c14c8de481f312d400b80f911021d0482285f50b062cfa07cc8810ae612d486f80f907b21cf425a40f9896a2a2c07c8b6508d6428c395871707be004400e801b0c0e005c18c86e1081e0ecc0f884030a991cf63708717919621b40e6887081f312d41ef801b002e160c81483ab085603e438b873d040a1b8239ec3190b06184400d83ab08560a2c00e861321be0cec008860716ca46fc370856307661a4c0f88b3b22520d242a64717a1be0f643704573896a21d456e44b5915212d446685730e2e1cf408081cb102221f44378e150b72347a408c8a9096a23342b98717110212d42da88a90e7a072c0808e151a3e21c239ec4b50ae6232c69a886c8e2f071407388b71a6a21a22b9c4b51152220c2b987170b72347c4324717839e218a2b9c883119a22a439e84b5001222f42d2873d08d6471404888ab248a196c43983b5116a206c40885730e2e1bc4380889a916b244482f88b490e701d44394883915212d40e78f41110621c27a0ce1510c9218e0e888629a3f17a425e48838b72497c44148b182b643f225ac8b108d6) (ReplayFast.packedGroup 6 0x3f5452c8bc900c600247cd4fd59fbe3f527f1cfe317913f7e66c8fdf1fc7018c5dc4fdf99b22f227eaccd914b13e6e4a281c517093e664a28547175e14a47df4b9b928a15245cd85371f7d25964b3896908e625925c7cacd123a46047da89cb13aa11cc4ef4b7d959a24748c08fb516fa2e1c2398b8e9f2f19d47e34aa59ed6081456691190bea13147e386750502018c5568241046a08a468c8e35013a3a1a3a8caa50ea13e1e6b98ba51fa13e0681187331fc21ff27b7c279113a1ff27b6cb4103d200f40c24f5f860e37f240ec70510393d46717833f1ea12b1e3938f68817f02fc56342e58bd2170c21584591f0e3c6474382ab05460ab46b98ec705ca3f427aec45908b63bea7abc0f901c607ca7a0c70b1e2116ee2dd866a9e5b1ba49644eb58cba291a746c06700d225f225ac5e9096922fe61288be90eb187443a419d88560672219c3a11f2d0e2e2c4838a87db3dac1f641bd886606f2437c02710dd2c8602b8b2090a300ec4284af3805e2bca4d3c199134d2db60c08b6c82b3163c0ac419d88e206723dac0a50f693a2e09c8eb489ab20ec26a4e758f8a3f52734c201062a09ca0d5c5e70e0a06aa676c46d08de33b2181c3110606243a732d1c90a9938562928b129c27144407c40d781f2035a703c2db04dd05760ae8079031928465088a1281b7122c28d80da921b0c0c188890c9ba718d42684dd19aae42c474a4a6786da299a6e5c2371be9371e83981da9b1f08747154d5da56e151a69ac5d10ba60fe2696c5d10e5d348e7bb829b1c2d347e35b8f109a3b09ec5f88ec69a0b1d646134ced8a2e03e266ac20525ed12660e58952872b02d41f8439387260e5424c4ccf866e328a112c231044a00cc8494c2f844639ca615cd191c6a08ec7e343619b020d84701440f881e30bc1498c2a985f30bc7154c8b87a245d2635c0b9012216e489e883f2549310e01c8c41a10a2f6c39a4c3d85263a6261cccef0526336a61acd9f051a3662618cec30562354a617c40f051e37ea615cebd051a3c3a613d2cf184e42d478c4c279eda0a3c7024c2588da11bc28780f88ffb15343fe8c25051e0a746f44c259bfe0a5c6ec47fd8a9a1ff414f92909847098c80a4c1f8156305e8578fe10e61303e130846697eb2f9c30a49ad81563642491c92313592fc65ec87730e612fae5f58e171d5a0a3477d4beb97d63a4c14c8ddc97d70a4c1478df297cf1c7437c872e97c737246e5828f1b9d2f3e5e78e61051a399a5e7c2990526397a3d8c67b0f612e4e9698a5897130aac7304b6f92e229cc0e189e8873f00a464582bd17d507d60fa839f0266449a274c52d08e613a25b3c8b520892d963e28f5d21451e0633e8780968708f470f45878b12161c1cd4b41806607a22c6c58d0735217626d885c967f27741444b2d876609e20fcc36f03f12b862f98544955727e40e38aaa95bb2474883814e8c17182c84b4a8587ea43241fd49018a7214c44804a6589a61512510cf6f1c4e28841ac83571f4e41fc6da4a219ede389c19f8f4893172a1453248eda5ea27e246bc98b155920ce1e891050309102646b88ed081207340df8a3c8813235c0e588ec86f710241bd8833082a106c517483390662882476c8d711da073c0e088f491db24cc0e188ec957f141c2a24aaf80da1e6c9064a058bce0fda39fc73f14092a2e0df897e836701540d94a5d8c62097c336473f8e721cfc5694a0595a21cec57049c7a35617c24d4cd0b19ba0fa467c48dfa25a213450548c5882a281245ec35b20d2226a426c41708322aba417cf5723c63bba37bc6f719a120a60af8b2c90370c944d446f78dee39fa3ebc2b5057a3a0a37bc23b1b9d06f60b380e1037918f62aa8e8c8c4f2e4c07c45fb811e0c5413c43798a7e0de2258cc03046a31ea107c229041d110e3e387a0870b0e141738c0e879316242bd818c8317098c84a4029984e062c60f802917ea20b414e8c38831700a45fa818b210e0f245e7802917ea062c8328bf10046086c123825b04be305c6128c35008e19142218c2f0952206c3ad907303fa0da41b686f71845110e01487c517e9062e1e4802917ea31040c584430436091c12d825f182e309461a861b0e1618f461a8645179e011c2c2857b185e134c01384a90cca20a441790730ec607f403983a7161d110e01483dd17e9062e0148bf50316309412d8443202a30d2221cbf100522fd40c58c2504b641c46178559079216242bd81870b0a15ec1e4865b09a62f3c61784a90a9e05bc4e3418b87922f3c5f8802300522fd42a785890af60e840b9818b0886086c123825f182e30d402386450c361c2c2588c2f0eee126c426444387922f3c0b9802917ea153c8388c2f0ab227821e4c0291d1e2fd2107c645168505c62e781a681930ab446240298b0a15ec0b883c9088600a410d88bd179e08ec1108c35182e19cc32883230a821f5c267402981923094107802500522f3c2fd8bf0841f110c1e4817101923094313832304ce2f3c134820f1869189e2bd81250be1083e1e4820f0c4e05c40648c2506460c7c12788df0542305c7af81e691bf0d7c61348bd879205c40648c2504ce21ce09083228887110c1e487428bf7153c2aa803182fe00c22a8c221121113d625488728887083c37485cd0e5d0f2610786e902e2032461285cd08ba1cba107cc41151618cc2a9854f0df9)) (q (ReplayFast.packedGroup 6 0x2ea037c20f1a3238d401280f51f7e01bc7e38c2b0956187c2478101022e35cc02280710eba1f7c80b8fb50c6a43ac25bc6b71fa1123e03780f51f7e321c6448bff0f7a134401d8635101e4544247911e80df03d47df8d191c6a00941078c87191218ac875832b21b2205c7e88c250d0227dc7638195034a370c088816f096e045c3df8d730a26010c27882bd014a2e64066849b0ed61d7c03744b78bd61ef405d873d007616e42d084ce81eb346471a8025041e0bec34785eb190e322428c81250c9a15242a3901f093612342b284b71f8e03d434a867d21d6464c7da84d30b321a9415082d31d0e13d436b919721dd03d668c8025093612346448c870aca12dc7e380f50c66464c7e9872f1f6a174495b80a7017600dc6e18409992a1e6444640f5891a321c64488170d2602ec4fb84dd001600dc01d819301ea14242ae88d10626102225bcc87191218ac875832b1fa227dc26e81a5215a370c7438ef902de011c906879b00e5083e41684b71f8e12e41078fbf0da23c6225bc4b9041e3c643158fbf21d61a6a107cf19023235cc25b8fc7041e18d487588b6841f38d468c8f19046600946108b1f0eb6309c839820f0d723a1c3e58fd08973321c64484b9096e202c268846b007648d431a880f091e124481889f717e91a6e35f8fd08973346478c8e35046617ac25b8fc70a92126c25c8c2722f61a0c01b8dc3192a1f6c7e944b9846600943cb8763163e1ae47c344b78c561a6a1c6c4b712163a3c4c28e348137086c090802f190e322449c8fc70472088c7be8e870ff23ffc02881830136137c25c838d0b2d26167e6802f024245ec6cb49398992049a263c7f9013612e42638b10916300bc091920290173efc3dec539116112de07484b70072242c3de821b03d11ef62528d191f9a17ac3de880b024a134423580410b624b5c54a480b9f9a12947e3803922f602ec76380a71ae6202c74382b511761f147da47bd9272040409281171f7e35cc02287bc927300e405d80a71ae601142a48fbf020e1ef2485cfdb10e3490c60f47bd8d3a1ef47da802723de21ba25bc0e9096e38d478c829b1f9912de71a8d191f9a321c64482951d8e02ac25b8221130912de7e68e35052a3b1c0558ef11fa234642f5890b12723efc25b86ad1f8d12de092917b00763ed424d80ab1de23f4425b854710e2212c85b831d063e145c1348dab253121c616582c71ae63a1c90288710f3924e624d82951d8e02ac7788fd1004a321c6448519127235cc022810700e21d6c8399205130b3a1c163818e927302ac778811717ba0b2c346918b0f91242e2f5890b1f7e04942a4490b81563bc47e886b11f99193671a8d19190e322410d8c2b044208dc7438f7d0a8e152432884c5071612342cb838d0c99232e3568fd0912f18dc44b45658ff615945ec925d078922de35c8fd0823b047404d48b18a6222c2093c1270a9122c629a8938910318d48b047bd8956128c7e3862f1f691a6e3498683184d19261b7890a896b02ac0c7447f814e0e9e01b80ba8097192402581fa85cb02e40f440e981d2321c64487fa831300bc97740e988fe064c07491190bea160c0d381b5006e047e0538119017503a623f8193023e03a407c84b51a4e06247b281610f7d06ae8528ba10a5a2eba0c4c1bd0d3503a623f80e91a4e4aec071859302c23e24288847f01d2349c29e88cb074d03a60c48c6101d23efc1728189023e1ef44408f19064246f40d5873c85cb2e6c29685be8313047c0748fbf0f7a0b940c4486b8a5a25123decb850e2f14cc49940e9823e03a45ca82e581e645bc17243899ec2145a074c11f01d22e54172c9e50357072c4ab40e9823e06240b38549190e44fc8b78ecf0b7203a45d291bd224a06ac190908907120b947808ad0831310dc0c48fa885cb3a1c7e8916f1df20ab485c8f190c220c846958cf2823f047c43b82e50d370fdc7e88bbf0d362b8a172c2e5023d0e9e5dc8a95230226147da42e590ee038c0f992bb02c2224208fc4b50326290c08f90df0f7a062478c8fa908ae0e9c7be418996ee2d4c20a8ae2823f437c643913f02b645bc0c492bb023e3efc5dc851f177d047e0ad8543023e16e4458871705c906260c484b58a8e3efc03b8f98831344fc215815b1d9e465425a88b715b234ac5cd8f190b72115c0c444b582b6465476784b51f7e14cc4358c64896b056c8ca8ecf227e10ac0c985490b7212d43de8d2b1e3206246798cd2930b2f142398baa92930eec556492380c625122d7c1df01a511fe5e485af124611fc4c281c1129126164b281bf130a2df449a498580c60024498447f923a17cc23f8aa51f6925964dc8063138125260e2894900122e3a4a4c8e100c6236a491c40914b200242b745af9f362f242f991190b5e46047da8965129217cc88c85af23023ed44918b4d07da0fdc3398fd11f8e2d2c140806308e62eb2491c923037e17cc88c85af230226145928f7d02ea453468c49858ce6027c7e38c210502018c49f49238be644642d791811f6a248c68e898500c626224b2c5f3223216bc8c08fb5140e2ca47be88dd12ca05d468c812722992a965268a5508e6291a4a4caa5166a06fc4a44aa5862e23745528f18929325640318948965344642f98b25098a3e5a1d3c9e516a60e9c5944ad995b20c144a24f9b9fc629625e4d107179104d609a85d69793) (ReplayFast.packedGroup 6 0x1d1a074c09701d21a0c85787478d2618cc859464f802646ea25dc5010169108e05590f0860b0c1478a86b51e210c1635e86cf1f850436416809681d3025c41680e917660434182842308ce0f2c08a8273040a2f9c44980970232309480f8a9517ee227402a8c1488470a8c1798c1a860b108c0868c1b15a20c14256c4bb12ad108e5d9810d05e210ac21180e9095a193c10283d107662f9c19a84d911aa20bc39c832516a5193e5d98467021b03a43278319062a043439f464f8c9e2e8432787d718351aee36686bb1f8516866ae85a10ba21d1a327c0e906262eca2d0c6930d023572086c1170fad03de530873914c503a646b80e9030603dc09185a10d761b4c78a40f781d2060c017846b1766025c3fc80f708d6060c5ef832d0efa2c7c32785a10eaa2fa46248c830a2a043207bd213116203da58fc32d0ce6132c1b3450b8e72279a25dc73912b103a604b92190dee03a43a940f7805e0bcc178842b2426029c56092ef01ee12ec28585d3192e119a568ce671d2a0adc78a45a19e1e363c73e446b95a2399c8af8f10830711ac2d08e6682fb01440be83cd0306137a485c631212120963289154854f0a9c6e8464d8c9a37d4677823b1e211ede12b84668f37195486387b68d8f009c3108b1f17a21d72136c26d08cd1a1e7ca879b0206355a342c1111f71014e3b3875a809f013c02942a385462eda235c5a1104a37d2230c6e320aa069a0f7cb7d1f821abc7e1409783de01bc235809706322eca04bc09700722ffc62c903108c21cd2235c74d012f025c36386850d8e07bc34381250a8e1524610809700de11ac129890b17122df635a86c11f9111ae36381ef08d61a1a363c1ef0d0e04942a38549091a025c16982d11aba49745be4687812e07bc0378bdd18521b1c85682530d0d1a1632a868497bb0b4c6144b55824200bc95c46858e621a1435246878c960fdc35288a30d0e452c8454b4b9d5a3ddc14a8e1692171234260917b216e137423e9299040a36aa04bcc2100de07bc92187350e6248f438f871d2102242c09280970a92126c5aa821b17fe2e842a691a716962e245ee86c10c8a3b0415a905d0f4a1f4460c866496ab07bc0378c210e621c7c4858735247a025c235490b98521b1c325915506261a92235c1250639025e09285470a921234037831318b211ac46b86f70ea600bc04b8b6d034d11ae0928bff0a8e1524246846b24ba2d52063c0c7214d16fe29b85be902b20547728e72902b242c11088151c2d242e65c821f1a011b1e48586c70d9a3f02614cc291f761abc7dc4c298d761b1c7e44c21976601ba485cfb90d823eda3a9c90b0ea63dd410f8e2c97eb38c414a8ec2974b2fd47d684ab1a190ace1598ba497eb12842518d1097bb186430f8e2e97132e247e04bc99f6e38ac11d8d0e85672f246a582b31aa52f2615f82b91cc12f1665c8d13052a33725dfcbb91c120d046c34bb9867e0d5c6d14ba59ace39e415a8eb88ea71d4c4854ba198b2029c4bc8c5f01751b263648fb897372e6c7168cb90486385a5cdcb9b046e08e46884b9b9eea08ec6804b959f863afc15e8d6c971f040c085802096533ae471382951f451d4e11682231c2d1bde59486f68423084410980130ea515362a68e80971338b414a8ebe96532ca4111822f19712df62e98b55968a02ea5a5cd6f166b350414a8d52965338b468882211cfd242e73f8dcf047239ca3ebc7d71d06398415e8d4a8faf242c3eb82b71ae1242e76182c31aa5202e71482951d751b2675e82951c5515366e782951cc111ae38e91b31851118683281a683df1b2403784610a9a07bc2a687310e3a1cd4789846b0d823c422a6cbb30a9a242c4054825844233ba2b6c825204215b2588c11119dd202e921854d0d123992364c46100de202c0f787350e621c74405846b0d912b8e1488eac88d718ec342864b04c6099461486a3204211ac42a8ad988ce2eca405c80b23661b22405d2430a9a1cc43428e6505c61c7439a846510152b46568821d045238b2568cdcf046a39fa552cf4d1c560d2c6dc46c98d921b3c7e040c78bd2031a49ccb6b20510a8e49c8d530546352a4c2c2ed08c924e61528b8892170b8c23248b789522c7a446c03324451fe63fc8466907315fc28b4817a20e17cc04f480b8dfa24745d9479b821e3e420f7c03903de1cd2153cc31054e0a946b8469b85363f02263c051005e048c263464d8c9a32e41208e2c8c9b08d41198d108b432d54119821d19a116660898fb88acb095423344b9855a47fa25bc6430c8e39fa247c49b094618bc7d744778e463f82230c06f08c211da0b9c17318b911de78986af1e29118636486bd1f910e362148460841f04449004127859a33f208ec17f22ed03a6090831d0646291422b82f88137013408e406f81d20e34037820f0136225c71a409b9912321c107806f005e048405d80f51f8e02b4053819701363efc09387bd203e452c81d4127896e3efa07ac62b102d026e107806f005e048405d80a71ae602b48bd8ec705f61a3c2f58c871912146449c809b01ea049c2a38fc70c2e18cc8c9849b256e3f4c7da8695102200b4743864520ba1b5c3ce87a510721e443ef87d1205631b464a847709da1992107c82d00de083c7df8f190972428424744b99f7e1a6c78c448f8da23f1a107c02f024645ec613406f905a01ba07ac125102e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3baa485c90b1e4e3cc43588f329217242c36186b71e71242e4858f28917322e435f86cb200d25ce35c86d11ff525b614b8d3a927b0b2c18e48e7a16e1ff2435c0b1109640fc2eb46319a463bea07ec63101f903de07b89048f7b239c4148a0283eb057c0fa83968f372c9c4e28a1881af039406b45bf8b7e1ef4435893c86a703c43cd8353067a360a4b5cae1140d245e48b8a5892cb0d2477643b18c4e36ba0d4c1a9037e0ec24b1c5b700fe34aa431c19907f51d4646d81c712cd195e4318b18875f2eec5e38bad0cae2ab21d2c3af076e0e9451543af94160ebc50d428b8ea20a2a4b0c6c31e21256e44d8cdf06b501fe03f8f4692ab249c47c841b121d105e20b8a35082e2b2c20d8b32929f39547c982371a6d164e2bf8593031925262ed85d9176912b625688f9244e2962256c4ad038e3f8c0df850a895b479c2568954918b2314491ca19164e2c548ef8062918b28740e3891e895b12b449188f488332dd44ce8a348667337c4ec8332882f105c51484191589105e20b88c48e07086c381479f838e286a249c5110a26124c3cf450b8a16279249fc3b113cd24664f1891912d524c64a489f4924342fc53a8661161d1c0e3318702922f1ce452d49138b7219ca04bc539012d23fe47f8ac292171ab479548f78e722de23dbc5eb23d11dc660f8c268eab14c429289ce8a6b14d43b8474f8afa1eda263c24d121512fe12a84c6806b00d425f46d38b3a1d3a1bbc75506ed0e8e28d86d281d3041c07440a181420e8a2dfc1010b7d02662aa80988f370d445dc416982d2248216fc2df0f3522361288b548497092c4464189822a06221c5c58f0715209609181150eaa2092474d23f18d523861288af291a72f3c5f142258436089243ac0f301f245e2392c725233901ee03d8f1890c31cdc03d482581722092423c1c114911fe60e487f8904b02dc49c482192ce07244dc47f9839e25823e1c2ff060e297a2d1c59b0b45120e2418b068f6f15ec0c7877313d91b4e23985dd0da505ce01181728cb319644e046d389162082257c16f095d1aee1c982f28cb31cec4f3450d95d6143232bc66119f5195605d9151014e16248144527a42a0bd2005c00b002e149a005c5270c9e002c02689388763253c4b743a387620e8a329ca91001227aa2d0c5b723110eae5b583aa860b0c145cb45658c0632a22b1cb87001228ea287c9eb037e25ca286d20b1679137e0e58940870b07041c244b19326072c48b4411882223a40e5895e882307040e288d287331044489438d85ae0e5a1c2c1cb11f10c161cc8a4085cf25944b142a78382296a136c8610be107ce0e581c512b506ce0d981cb038a25b20d9c8e1038223da034c1b300ca01a44e541b3927e01ac470410d9fda390c14a8ed281ef3a3454d40e9808a1ec204bc531126101be037807b80f603dc04b80e905a242f204bc0e901ee01ec1688097022e0c7204bc0e901ee01ec1688057049e0c6404b89790852118a04bc0f700f603a404b82d100ae407c10c40f780f603dc0748bb308ce0e1423240f780f603dc12a8ad8801f003c01b8cce81ef2ecc03d80f701d2015c08681f312f209b41e582190cae196430682050a9e17a451b80a7012e211c15385490a1e34b423281b30f5e158c4e442a7a59616c46428b6a84db0e3412241f3976603a408c807b08ce095c369417d974a298a07bcbb300f603a4173846481d301ec0f9817d04a203dc074831c83e703dc07481f3063a0c120f9c0f701d201ec04b817d04a6211c2d08759140a306a0bec17d01ee194c04b417d90ea03de5d9807b02fa0b3c074831301ee01ec7ff809703e60f3423140f782fa03dc04b831312a203a446b807b05a6168415341f3a03e316410b417d9766143407b80e900f6025c46b81f300a22544017913104da4ae43fc85b9096205f48dc84de896312c4624450d976601ec2b2830581d21a1c256426d98fa312c11a8c0483e7254432640f781ee025c1ba807a81ef2ecc03d82530f6d03a604b807b04da03a40f98655024a04843e1875912a20a9c50280f6854f1aec5e441f381d20c5c5d940e9812e03a43ac807b03e6143415340e984da01ec41280e90609195632a867d05a61a9239fc65505d21a92136c07b012e09b41298319062a04943ac89850e7e28165ca86bb0d6a3eea4c2c26d062a21d603d8847012d1e0666e828d19711d4e013887484db025c03d826d03e61434329c759054f0a9c60d450d8cfa1954451860b0c2909b65d9807b01d233b41018f8d08cd03a603d82e908ca2eca063c11518c502660ca85d680f71d4c04b80e90cfa2ecc568807b04da28143c083f70d4a14343068653013204545a94099814e119c1e88205105a153c139804d005e02642d880c684db01ec5688bb3130a03a203dcad117661d4c58f8c0f17661d4c568826d04e22c7c0748097040a0f44875860717ae453403d8a9484db2c7c5688bb304da1d4a58fcad10ea603a404b8b1f16a720b41394b1f8cfa1e0432586a3113a1a1c37a84ac95a303a43a98bb30626025c530c67d14c1298e7db8d0f09523eaa369ca630da61b347884a639e1e1b3c7db41ab973206aa3a9c09701d23fd446b875312a211aa3a9cbb30cfa1d4c18b8a61a03e1a923a9c8d71fea25443a986f7105f00bc05d8bff18b240c464b8c988faf064c633475588da11bc70947478d06) (ReplayFast.packedGroup 6 0x1cdc0158cd900de100c1c583cd1e6e0d821c5c73700de100c18b80b720c60d840cc885b13b2426a172c11d0e6e0b94037810d08061cdc921836191ee2dda172cd7702390ae614983aa84273dd41098e2c846308c472882931dc508c614f82971bcd084e11b8d10823b004415c823100560c5c10d8117024a1d34172845d08b616a40c28037016e23a40a2916b1a564a74339857f023a017c109839b20d241dc373888a8427084c60e901f1c6d0b9668d806e8573086c3a6802b024a23a4008802b022e0b9415c8231043624840f18403017202dc49c83610cea047422b845d1a4206b46a4411d805608c418b811d16762f3422d89a686c31c0c3308b6085cb086c339802b024a23a215cc02b062e086c15c82e50e9a3952172c1e1053e458c3ac9008857308c40158317043611747b682b905260a7c172823725d61d6475842e59a661d6467242b9802200ac22d823108ba061401b80d504363db45e681250bc22cec08b83170202330470e8e391a8a391c0d683a5231216cc05b9181031e390c6f384a305721ef2118c121005508461088239185d08466e7822d1c2d04fe330865f175104764a7811d047208ec684411da2223892015c21b046204741f5802b079a02ac1058288823b086c1728011046204fc03c8085023906761088e2d0d363c4209fc13f0c9a0674108c21105320a7c79842119ca20a746fe419d827e00ac2f68231079a086c10882db1d9606742d58361124219d40f181ad1a7a090464e4361802208c401585ed079a086c3bf813f01564acc5b68f80827f00ac11883cd041642ba015c231079a086c3a68bf70ffa4864015877f06c2193409f90c1203e04341c5821703c600545fc8707066e165c6f88181068e36021b0c3cd0436407c61f413f9ce2090411a864d01230a3c658402b84361d343fe92191ce2234c114821b04621d3446990430ffa0f340b68e710bda088c8af809102fe11bc5608dd9110236041b08d3d1bf20d1c0158633009202942348df121961b8c09586fd0aae04fa118c21b1eda08c2491cf0512463cc24a1c2971d31248e1168e6c8463117c10d89230ffa02ac6c886030c1219b411882db042610844734923821a119c396845f11360d6c8608db290ef38cc72c829d1c050d861b08df4909b2a1c54680c515111e163c28a408c7b28844e7835506a238f21d5c23719c90cbe00883aa85770aec616832f17d904d631e813485bf0ae46ee82bf058a373416f8e2090870cfc533483991aa100c3dbd1dd23ca4af44af4787846e339a3b8ca130386264a370c41d0f9a1db20a0c63d0176454400c81408caf302460585d68a5309ec60d407780ee195c29285291289195e03b89430a722eba313d119107225aa136c117024a09b2309c8b50be10d4e1a98bbe8c0f3924726872d1c9d015e00882190026015c49c44e180222cc2243c011236911be048808f168224843398e7088db1c843b9410d84ee02e405b810d07a20f340f4820b08da0c5c3db877108de42bc144883f13ba3e02236c075021a0f3405c83d103d2082c13b80b7050611b423784870bd604944748606890f10fc232446f802209dc08680b907a207a4236845d0e5a494c91a92191ce224842dc8091136e134a236c7b708d9082e42d81990e421a5c6be410d802202dc05c807504ee20fc237860d090e138408683191916023c22f8d2b253a005c1e4857d040e082c0c7843f1ede17ee33b9022821b09dc05c883f08de02dc306848709c2043485b828713ba408a086c0111eda09dc05c883f08de02dc306848709c219cc49091810e6e01d43fe810d05f6116c59d8121024a045c50881850b5245ac94e81451a5615f42bf89a7230618441cd8c1d117e2e642fd884d1fad184683f884320d1121e05b85eb08ce0c64308924317e21edc2434611a0c6181a306c011255d181e8428673124247a42b9d1631f8d13862b980b708de02e439484e08bf72bd45068ab10f0e2bda270c011167604840928117203e061494e81a50afa15fc45a89f709c21a9428a4573802202dc2379063017242142338729203e056487e889d1ce224840478f6e88df02dc18b857308de119a2b9c573062e20fc2fd8f6d0ffa2cfc7c045fb80220c5c645808f1a56080c00b446f8022386c18b80b90e52421490d901f02b243f444e8e710bf6248213bc27700ea248a13bd1070e6e01d407cc657165500765898b1d01ce285200dc0110b6e17c48df80b9024605640c3401784ee29a413740118c0e004407c81f1002e0074313801b243e18343088bff0dc21a4c236c7fd08ba261207cc0f91fb90e263858f3a81f3183407c801108de0074236801b0c0e005c3138bff165e038c7ab851710ee0e2490f90eb0e8626721c4c0f908de11b40798388890f121c4c2460d8e6e03e400886110c26006c30686071ea62d3405d44539456113c2298f7694573c4c2268f0494530a7c702499d933a3f6c75282971e79286e228886094170d24502c44f1e0d280e5018eed089e3cfa501c453089a3bba4f6cb5b16ae11cc5ac4413959e28e42098b5c881b10342058a0893cb19dc95a49e3885a2074697437781c60dda13fc27f0eb126d64da8875167127663908696939f38641af8f8492e70bec4b988b8938b0a741488ebf1d8a1c2c756499d9fb60a3c14e8eea930b36844c28e5b052e37ba4c2c293053e)) (q (ReplayFast.packedGroup 6 0x3c823d7c17515911c5e0bd81810f5d0d3e1a7871691ef05241938a010b550d3e47b8e3d069e382a47bc36306963d6a38bcda51b120d346e24097812e14c438b4097812e2e123c1c78317091fe63fc8a3491af080418a82f291a7073c4694161a576058433348d3839a24522d3c59b0b4e265a3dec8d30f7a3c7c1478ecc8f7b0a743de48d39f463ae41488f0a91870aa423348b9921625cc36288b88863218464343cd886210bc0c985e90e42216c1fd8b830d2e38fc84d415f82be0f340a28f4303ea2be4963889d8c224304834415d82ba031244ac40306c103b60c990e522de272407684369123464c37d8f6881b3036445f488b916a134a42cd01f1139213e1d485f4906748f479690cc905321847be4747805e00dc689816f1b790bc660f874724850a1614282f090370a441468fa3105a389a404d0b71d29200e7f281c72451165e8b7913f002e10ac5d040ed81da0c9a1fdc19910b61c841fd91d30eb2068c81144bba2de34c40ad81930bd206bc2db8803115a165c25d86e52135200e4d0909b0eb2408c4ee84c08fbb2c3400f471580521c54147828d18051c56624829317f11a6e7c080ab0ff9155e396869a803716dc2f281a71392216c8df85cf0aae057c0c3801b005e454234dc7fd13ba42022abc43910060f464e4850c864b39e46858f9d1f4222ec7d142a984b6098c130824907a208141d983cb0f8a41842ab8e7518861cdc22c880905521a6c4f28b6513a200f480881470afe160c2d89081064a412442c87150386206a192c7dd064a235421f805f01be046406b83f71c6d1f7641487dd03863e6a3eec99f0fba268a414ca1f14461f7632e892a85533bbc7a48f4b19f239bc7a787530552371c3ee480984b6098413183d1040a0ecc1e58c4308b20924830869b13ca100c404828f053a41944e8901121023aac1a48ee890132d942c1857f1cea27944e8803d201e051c46a843f00be035c08c88a312151c565ba84e10e29200e76590af1bed1fd68f5879a8f831fd40e188031d6a1f02401cdf705fe1ae44ff84031f491fd682689ab1bee0bfc4c4865d13051fa6394872d0e82117439b901f0b9e17240c981a50fd22224102923512a20cb46518e710f3624843fa8017143a070c400c9710cbe266a3fad151005e26343db47e9a1824152015c74d13920d6c53989e916de00ac0e388fa8fc31ad470047bf806e4542385cf770e163f023dec2971d2d1dc63de87711e611ef6147829d1dc50e261c487bd052e1c4c7a08efa8f7b3a8c749870b1d391ee614b8cda8f130c7422f477b93de070c4bb4771852e3a7239cc123193202ea31dc1a712a207ac31d911c8a5314a41b047238456483238dc60313591c0e4308fcc8e033ee4715829b1e1d1b9e29887708da71a240a940118022278a34dc01114a519a600889628ccf00444484615802244ba075c01101d503be00880ee88ef004423b460d802224e22d9c0111065021e00880868b57004494e40d9802203622cfc011100116760088b6a82b300440ac41a1802206822bac0111011156e00887be8a9700445284535802219a226bc01111290e76008839c8263004409844af802245aa245c011252d058e008816288df0044513443f80222a5206ac01101a90fb600884d68777004477943ab8022469a1d4c01121050e8e00891768737004489d43658022447a193c0111a55082e008903082ef004439141538022185200fc011003d04ee1b2813b177619741058a4d002e275c0a98f6b176a281c1f685190a7e2a7c5d8806b077e05dc09c8b1882770d94348839b074a1fa41d1865d0da6122c00b83270276276a193c3650d220e6c1d287e907461974369848b0b3e01ac1938737169a0fb455143278d220e943f4865d0da615d419343a386ca1a441cd83a50fd211cc00b89e707460ea4239859d0a5a1a44257885c87471cdc5a68bc10746122c35a86d287533dac8279181140e1d041f6853f0ce62a843308fee874b1fc4274439b9ed62f1c1b2820b209e3dac2f285eb002e19744f08a5502a6018c39b91190bea2d341f6857b177a19cc55387fb00d60c1c5b9877b15be0c5c0918cf486cb413c7b58ba7209e2e7c503853f209e2e8c34885e50e8241142bd87fb209e281c28c820b1ed62d8c523819106ca1c6c49443658bba152c275420ba08a281c2c18119205104ee29f8a06821b346435a8d10811f25d44e5866112f5005e01583d1011e0c646458017021a04ec10180c48277004401583d10632117c04783c91916052440180b7087e4a7439081990afa1a5c461410d80560f4418c808f1916005c10380c580224342015c0c500562ab2062c10d002204ec41f802b19b202dc05c80c510524acc3068a7914f604dc1d086f10e72176453e87f4818b20fc0158aa700562a6c66c802b11ae031454f413b99b20044105802b02762d444fa420b805604ec66c88d7077507960088b50827716941d4870102da11040808739073617643338a570de214d4427813b19961ee4815855b0416100c1928a9706ca074c0f287e10f11082e39c839b14ae04dc38083a90bb214d4015885b041629fa1cdc83f00562a9a105c011107e0da401580b701724acc30681370416295c540438b851e4a221c4cf3107123c12172ccb11b9208ac6ee411d853e0474683821f19ad047611b82211ced00ae08682e5023a) (ReplayFast.packedGroup 6 0xb967f085d6842316242c28555130505e62bf858300bd028e051816506260c5c22d845d02f2108c10883eb0e324202116c8d322f505e63a080a308b611741658313062e45ec4698178842f08b411c8dd50d5a375a051c74101461b220fcc22d047237520c6c8df165104769458b35053e085a069c0d312e5028e22e897302ca0c4c18b854709de028c8738a4501e6234c46880d3902a047426e82e504560a5c6ea40a3862e316422e897302ca0c4c22d8b3901462344898818d102a0a5c14f82e481470c5c22e897302ca0c4c150845b11a602ec05180d303f20d4475c82951c4d0d4659c83511b9e35041b781ad0d221c640fa8a2486a30a546a98e61035a087c34889ee83f30fbc9458e2f1d0206b410f836f009216bc0fb40d382da11744b981650542116c22088df01a60d44149829f1cc6087c0fc40d388b6237c18b845d11a602ec0518b3912e605941508441042e06b434f8dd51bd20dbc02483e30dc2034a34fc6910e3228c42018a1282cb0c5c22e82c705a60b440b287410d3e1d4446980bb015a4adc6ae878780ee1b263648787052e0a7c6f247879db60a4c72447518d3e0c4c22e8f6c8d3f16343a0816505a20b1c189831708b6117439b89731ffe2ce4468818d0d2213641df8751123106361f7869f031a0a4c3c3469f978a08dc717458d80720c4c0f4418d842e06b426e81750319137665882971985085e4b6928a831b040c4674179967223420b2c4dd05a20c4c18b845b08ba254480f8c590e821ca41ba8165042e05e45cd88d111a606341e4857d22a105e680f8fff111a022c0bc45878e521efa26ec4dd0b0e11746d485b906260c5c22d88d3203e063410b817982f223822c3c88d0b0d07b631b803d03d9161e26e845d030a0f241898317006e407c05d8729031a15f48094179a1821c6405d8729028a05e419c858682f305e40a29013067216320c6c3c9031a16a47bf858f16f513763a084dc82cb47440dd8165042d137618b84dd058e116c86a883889bb0b4423fc45b16710e867588f750526254470e40c38e821314061847f08c604ec88c85f30bea241c2bf8545074225ca23fc91d040a131422b813b063a17cc88385f508fe19cc2a2892b059a1a7c26e86930c66433427e492b827617d42f98545123a081433991190afe131418e845708fe441c92e80bb006e069c2e98517127a137486091a3219923b64958ccd1bb5137609d84dd046113163a084670e8244642fa8b25098a04ec3a091190b0615fc23285f5220e17cc2a28b49074239c426ec65f11d90e864b589ad05c60b8426e40c38742030c46e447f967211fc4e440c38e82030a4aecee71f920a4c72b43b9807e0ee44ae496b91fe42da1f7c8df1f45030e09d83ee817f02fc52780c31411246e340891a87df0e8448383ee92371f6c6964907a232118c4b5857b0afe1c343b9851711b30b545d04773a1d60b5c451474f85aa25e2386c5e50ba21c262e984858f7e069a1f7c3a107de0c4c2f984630ce60b24118870d13090fbe1d083ef090902ce42583f101650fbe88c83ef08c512164c28c590e1a1c2488c85f3220e24742c18b4912f208c43a78485251e0a5c14f8dec8e9f45348c08bc502ea1d3c9458faf020623623a7c69113ad08c61188b8887df21741f7874e89fb13f40d340b390961dcc05982828f3f1e7c59348e787f20a646f048df91be0a5c1498e3a91bf378414f8ecc883700fc46f8a0d08362b9a469c02f006e061240dd00f0c0a4032404cbd911cd1fce4f481c312e1169623687308a37169459144fb80c62c1a0e3c5eb038e252a227c91b088213ec4a542fd816a36543fe426d85fa100413d8808839b26640e08a18838f01d42f588d3189900fe0e68907007e25fc00b8ab300ea27ec0e381c91579071e01f897f0bd609da01fc1c7157a0734483803f02762aca01fc1c7157a0734483904f156a2adc3f98615139209b459783a9157600fc55c84732352146c2278f228fe707044fd44e995d21fcc27441cd839a27ec03a89c912fe04c42e1881a839b07340e28ab30e8226ac0e647258e2a20b44c641cd957a073439249aba20e2a2a47fc19910bb069c421c03722f5206e0e58ab2838f071c0e78ab28e4b071c4bf8075156607244fd41c7838e27ec2e184e0838f071c0e18907002e25fa372cc5922610fe6147881a8707087c4214341843623fa007c039001d0cc628d885c82e70d040b9411f8072047a0bbc3830dc90216216817707f21c94198815280f3021403c820b018a069a4d3c6e302a5236e10585d68d8f089c36348d992a6236c23988d8934733ac2f2829322a200e466449a1940a3dea4cfc43d1889266e61c8cb2931b00a44c6828f052e315a4c6cc49052231fa4c4cca1052e327a4c1c05f003d25ee28687bc92eb12842558ce1052632f24b9cb4b12e6377414f8eb292e70a4c14b8e1e919b23345fc8c11053a300a466c8cd05320a7c62b48cd98fe0a6c624485f919a00a463f8295180513e65728a0900c613e23ccc79910bd258e4b18f288423470c1088973023a08bc1218dcc92e704748e18cb7045a32ba4a7c97312ea253c659497585360a7465c497399ee330c14c8d1292c70a7c6fd494f853e33ba08dc26b02360c82377c67b014a1bba064c0470f6603224a2cc5118a6175a369c64b0da524e609c8072925309845a0490b89fe))) (q (q (ReplayFast.packedGroup 6 0x1cb439586330b92069c4d890370d26179c2c585e50bd215f4231921b0c1202a418c8121024a005c267866f0356323c64981b9122d02a62f385c90b8a179403b8c8d18f2195c1498c328117090c25e404380861cb400ac03d0152022c4698043002a1c545fb82078e524542054c741007a022c02180150e2a2fdc2c38216811700f40218bf70e2a00542c3808a8057136432f88d0802b00f405b813b002e1c545fb80430e6e00ac0d289f701521164349872921aa18ac2eb8e7105fa005408c890b0a7a0bd410483b307961f047cd40158e6e005c09d803d005602a402180b717ee1c540d287290bae0bf44fb86930c5639c422c90d5218202e42078015087e41a410280df0da2197c4f387f503c6380c6fa83491be1057e0af865f1495057e0e1865f13a9037e49885310ef5005600a80df025222fc02882ef14c102a601e80b717ee00ac38a81a500861ca42eb82fd13ee1a4c3158e712182117c5f5813b002e1cdc6d984330f361b9c20781230a7a2cb40dc904a805700f405c813b002e010c39b80a908be0d6c80f885b034e1e6c10586e7081e04640158859065a020c5a790a10f4d00ae01e80a906b6005c09d87370f361b9c207812317d639c4596880100560efc3fa40a98086022e3f481a680871ff401ec0a902760c6400b803d0116116c22e8121024a045c021884b08da049c85b84c10eb2124c1f5902307f6216c0d28807206e22d44479123179a06ac5f28c908087116c86a80a908ba116c045803d063204ec0908125022e084c10a815f002e010c463863d243232ec5b7404388ba116c045803d01520c6409d8121024a045c109821502be04044c5901f2182298490c88bd040e010c1d04207840e00fa0afc01712e60634364811d035a408c0af4215842602a408b812508ba116c09d8319002e00f4045872d0e4e25cc0c686c9023a06b4431815f82be14c45c942138152045c23f4209837219d2103c7570476090c70c82df1a7d06e604781c3153204fc55440439976084c8e182b9042a379c7298e471a8a010c1f187b082bf27bc4b383bf149502a60af8207015200f4045845b041206e42f382b314c21ca4162851285670634364811d035a042c47c420988b62ce40dcc08b1741057e054845b02be08240c981b9036d08260af808b0412081c05485e70e8200f422d845d18b225e417d885f05660aea17dca611aba0b162e58708857731644bc818d023a2e4c0d6922a8567234c8a8415f88b617540d381310baa069c0458209040e1d0401e845b08ba1ca4393871d031a22f43db815f0835087e05392b68413081c22d90d4840f022c85b83b10156022c81f80a90bce212c85b8199111e049c3a0845d256e22841809299096a0f240a7885a817f151c3c340a98e8200f4045845b08ba1f2459c896b0152234c01b854700ee087c36440a98412116c22e808b12d643543e48b390f121d0401e80a9034a065410585b3043e25cc0c6811d017e136441c81ad040e0acc1dc421f8e5a085e1ad87b68413116c22e808b12d643543e48b3907ee00f40d3820919be02fc396821f12b600fc20d839e817f063408e80bf12a908260d3845b08ba022c4b590d50f922ce41fb87890e8200f40af8b83042e0e5c129821f046208243db86ad1c21087e394872d0f7e226c15d803e842f22740d34209831a04744ae81ad058a28220dcc5d30a0206e20fccda9064d07b66998d11052e33920b2c04702ea0dbc1e0844303ed00f6416874d063200f401c8c59074500f63a6824704ba116c22e9065007a05941cb907d02663dfc3e290a3029d05960b2845b03da206c1fa41ed88b61d3401e831903da439c1f641ed811607b40fc8741082d07e63a6803d0632439c05d80ad0e821d3418c816508b6022c0fc41ed8e9a091c18c81650116116c22e85eb007243542708c5921ce02ec10580ad034e4194399871d20d20e5c0f681f983f2228c1e141f9814635747648fd9052e3e7a0f6c5eb10062d7c516841514110596045816483774074353859c82cb1304069c6030785028e28c8077204e16fa045c741062e116c0518519011601dc0798a430376174c8a4408b8e82028c18983170116240454e85331205022e2c680a302ca0c4c18b845b08ba022c06981ed03f2130c339821f05f6082408581ad042e14c447a40d3927a034a104c519204e0bec08581ad0411087e7448e3b043e3e0a17dcd631a8e087c6a7420991e2149447a41f98d621a440fc8209042e375c718822b052e33142118dea842f0b3416c818d023a042c0d688ee84130a5414f821f1d060b3473041f992e607e4166829f1ef107e64b982cd1c41034e52280d283db1b0c10b82cd03f225ca045c1ed0146146418b845d0e5a082492982fb0b72178404580772466209a17dc3170b7d0826189921883db0c4c90c831701460594189845b08ba136432f91c319321cf438c83bf078a0e82051c313062e116c22e80a303da254417d86050c661d0438c820885f7028c86c8313014625440f6831708b6117486087410e5a4354104c8bd09c21eda060c239070629bc4f488fb018235320f6c0a302ca116c22e87370e821cb4929831303da0c5c10490c10e3222f2104d13f11a61a3c17d879b0412252434a86d71082207c82f851b0bbd07b644b81ed0309028e2c680a2842f085c70f82231ced0d46723829f1fe5) (ReplayFast.packedGroup 6 0xdf622589a0847f1c5c11f4377914a175a1b2c43903190d8621e8899133e25ea182d1070e6e17ac18242f190b61c8438c842d05e10d6e50784fb15fd0d4e57f8afd134a2c0a19ac9bb0a3e26e218ec70112c60a7414c8e4886331d0c39742f18bce051401b8199003e0e3c05583fc81db029c07640f781ee0bc44a08065139903ae07588be862f00e48734313885a435217cc37d06fe0be2180c7211fc10bee5e284dd053e0a4c67342f181ee3a3403588e285bf27340e08a46858b00942a842bb9ada352c4c488bb1ad10ae681187330a1a10e438f908103190ace0c690d50a1908fe24b9182843f474c164909a842f3adc1498e24842b2fd44ae4213a486305a0ddc29f052e386443f8eae8373073c47141b7a27e0b548b74181807a0c7a0bfc61d0c3618647f8417184b609a431f415f9f8213d47d740f186a603c20adcf0d19de3c4427a8e66827f1a2433e87fc821b013400f404f809e082a07ac15b1d9e465419389c881533a3c05483c90072153c2aa814f02e1030e1f289ec8153096c2e783dd034d028e18783111519010e4308fd2807f2c6c015c51f16290056021802b024a045c00a845d12360c5c22b8a610a26028c09d806f05e2435405c83ed002e0c6490c803f00d3134491a880f092210fa01fc1ab041200fc44a8ff88057028c00a804308ae11744168069005615ec2a985cb0b9a173c88c81b710ba069c0378863005200dc834829321ce2ff46038bcb17c20fa40d6810311d501a641685c70b922174054402b808601a401b8015235a117456e80690f7e1c8438e872b006e02ec07a81a513ee0054021845d00de20b434980c30c6a0054021845d00de030400a804308ba00dc8bd882d0ae6005402184570262028c09f802b030245a2061c3b320d2100c1b08e5c80d346b400a804308ba20b442d894700d22c941d9806f20ee100c1b08c4680d3010c00a845d128e18cc87581a70ba61cac42d90af014620b480f831d065a057c06185f30c4e441c1688aad00d2227c08689a30d6a05be660829319c9057e00a804308ba251c80f832d034e430482a8c59041600ec2e9885b1392005402180a308ba01bc18e863321d642bc22b882d027e45a426885b91aba2354468802b05a223b209fc0150086117403790af105a16fc2a4813f1dc20a4c727413f88ba01bc060c361080647a2051c01500860484133882e8087005441680a3034a03040bf804308ca486c5fb8715184e27dc349862b0c6604fc62c914f0dca11ec102413f9ce2048c366840e8087028c00a80c1034a00dc416845900861d6434190af015621740dd81230e82116439b817f21821a4c8e9872909ca18ac099833703422f5c043820d02de06e40f1823f02be04fc7af415f83c60c1c298815f1bf906e6498897d038627e20b7c79b0fe61b9c11f40c18146069401b80150182116402187590d0642bc42e801721821a4c8e9872909ca04cc19b81a10faa035c10681788087005422c80a3105a04c402140c182de005406083b301460694416846500de486c0488bf70e2a309c4fb86930c5639c453b85ed048208ec39f87e082df05bc05140c1814603040b7c741006e2b7409d91ac818320b40608017170605bc232806f2436100c613836117ee1fea0b7c0c1002e02dc05181a5006e005441684590262010c3ac8683215e474c39084e502661a5c1bf869309161f5406b81788183028c01b8015105a45ec060804308b204c2060c82d014600dc8bd871501762fdc0568c2700de100c45683608123266c14c80908147028c42d90ae814706e431980a3005e20b45fb87150e5a1cac8a881150246069c503840f123643ac0ca85130b3e06aa051c1b9105a2724021871517ee05bc051872b22a200ec42d8213220e247406042138c66010c0378839171a24920dcc82d1392010c4a3416f802a20b4051801702de309c09d850a82df010c22c846e818313142f985f50e1a2d9c4e589d513be146441940a3905a006606080a3003205bc048c0911965030606081b902de30d20dccc39051a3372060cd8702de32e2051c2990526316a00ccd81051e35fa00ac82d0032084c90d81b917ee1c542338729002a404c4e481930f7e175c1d483771b290066109921b0372407c22d891b21661cbc8668365034e18dc3158635006e006418b83190242049408b80b7002e04ec53084d10a2618340d582090ae614a476c4019842606e422d90cd034e00dc80f872f06ca18d405d80190146165c5a484e7029d028e10981b908b643340d3803721ce42cc860901f0e5e0d9431b88bd0c56246c90d80c114c2189c0518d5d007f47a401f90031af60af477040c188b643340d3803721ce02ec85988bd06260b3c16b84270c4e0cd410f80a31aba47a47b18e4f1ff203047c7421388be00f423141b98e5a119c31986930426069c2e985cf10b627240dc872d08c618cc875872b042a31648a8874f11a6189c41c806e842b182410981a7032a065c2e9872d08c6486c31990eb0dd21a3c18c8121024a045c05c813b0e9a01bc28982150cde06ac10b82931dc23b6435a8edc842f181c72386b51c95085630482150b6248d41f584d0842b0cb426a421383721cb4231921b0c6643ac3958037034a419481b87db0d0227dc5b388b50b0a10c40148293042604840929165099e06ac6044213a1ce028c6ae8c088373)) (q (ReplayFast.packedGroup 6 0x1ee4677434d807a0d1c14b8e92856700f400a87fd0cee00f41a1845f0e820054153911d0e661c740d38db30692256418582250f3d0a9e15982a686931ff401c8bdb10920ae21a3cf7715c63d721a1c03d002a1ff401c834303320aa40f44343807a00543fe8459034e06941ee820507960aa40a38a84867b0a3c673433399ee05d47824311860a1dc414e82970d863a6a182c3050d962582182cfb70d8a3c3a178cf130da23f02177cf131f821ae47e442b987120acc4e2838b0e150a9e38982a71e750ace389829d051e3ba2153c2971d4508b6301885b2101068636186d11e2505de15380ab045a1b8c01e872d1826233482a82b3026641fc0d180371b660fcc6d690e10702063c0d0837704ce05dc24a90ce8567118411642a7807a09fe00a87fc845b0054116427b8e52175a133d055034e04cc949423f98de21dc14f829b1e2d08b601e869a840718c411e8dca83ff00cc84240078dbe001a0fcc90f04f624ba0fac267064506ee02384a9004e01c417f8dc70eb5061e3fc8a2e82f709a4191415182a243ec276416b807a07fa0aec56f001227d49108652828305046d3835d1c1905061a383451b15028e026805105de211417b40958f0628ea03fcd130d5e3452027cbb3009e1cdc03f91070cb101fe5d9804f00fe02540e58958812b1cdc42782a680ff2e5c027c7370e762ecc027865d0be62dfa027c04f0dd222a43488bb30e761cdc03f8937209e24742fa8b7f172214644d2407f91521a445d9873b0e6e24742f98b910a5e2dfa027cbb30e761cdc39787350e3e1c848578693115222448d98637172239c45f789370e762ecc39b9107138617cc4a38b7f026e019c496403188261e1420584f8803716dc00d904f24ce02dc88381e5035e14fc02785e50246046405c8125073612bc0c381a5006201fc2e687270e423f8411f903b0d360f7412489af05e60d8203fc5e513621ccc17e87fd13ba175c143858509660eb41ea40318e5236542eb872504221d64106820307a9006e03f91070bca006c0d381490062025442e87fc812b1ca40514031809e006c0d3817b028a23cc018814900fe16dc5ed901113a20f744d881f1204642041e7871d0c021c1c56d809522de03b628684390f79006e0d28193033203b428687d7032a065c479807f009e16dc88387370bd60f541999187003e00e400d8557069e0c241ad40ed80fe013c1e789fd0e9a069400d407f809e0c8c1e7831f036e01fc41691070e5a494c39b85eb246a46b4860833701da069c42d83d119461f5c1ad814108020e620a0cdb51e923e9c0968f9c81db01fc8d6804f06460f3c8608337063e06dc41691070e5a1ca42f281490f7e45ec13f802908720c4203fc07f0645026e04d8cb9198e0d2465a409b813633fc1af8cf881370d141a68d1680ff013c1e7826704b601fc04a809b063e0b5416582b2813727240db84bb01d902560d78f0900b214140a48145146e21d48fe407f809e096c13383cf00fe3c242c2916f0292441c2f282b90e4e454203fd16f009e23cc134825b049e099c1e785b7035e460c15c807f211e299203fc04f11e6096c1e7831f05720bc44ee90810a1a0d92027c5b7035e23cc027809b029205140ae814100fe007c053832322de08b48118733071e1c7438f81bb012a15140b58cbe812b02548de83ab09a6010415c41bb8b22164c3888e8f057105ae2db809b009e05740a088f3230206bc2a2822d204605140a4807f003e0c7c15080a722de1a8428182d705a607d40fc83050a1a0ae40b58a5d064a11340dd8f82845b01fc02781450292007c053916f013616dc0ae8323063e02b41169107035e1794394882d0f7e05642ba858500523b5c1288545197e0bc43b9886506231434603829318e101fe2db809b009e057403f832283f31ccc1c785d10e3a2b6c28b838d114d050604d8141009e16dc0ae83228283441c393872d009e179433480ab202619dc42f409b8b6e441c2f2804f0292057404d8727014745ec1bf409b8b6e013c0ae81450292441c2f281f90136082c00f80a7015a02ac0a0872522de175c394869b1092028c112830b061224da112c33d06aa0d0c77740a3a20e1cdc2f5835b08a60c243488389162d026e2db8da9009e01fc0d791070e6e23cc09b814902ba07e400985ab0efa2fcc04d8061044a0e3c051916f0bd603e2051c5190622028c1d7430d861a0c3c49b433d92ca3bea051c6f10cbe0edc4a980a31e050c46556884d0de20ed4501870f14163dd2112c22506222ab442686f1076a254c051870f1e050c4653a8a6b14e2476453641f9867a0c440d7804f029209fc1c18075220e1cdc2f5835b1dfa268421c85a1073e19a40fc877d12423cd41be8fc4873f02ac22687128707013c0a491070bca1ca4857837f81761c94809427f8332426c13f90228623013c19e8075029216dc8838737035e17ac1c78383028216ac0fc835b0efa2fcc49082251e6a0c4447d433d809e052447985b7220e1cdc0d7833d071e0e0c0a085ab03f21df45f98ac106fd0e3e811861086ff0894556837f076a21320a0c5e502810e0e02781490bca19a40a0c0ad01561c944568140867b013c44d882d070619a405380ab0e260cf41bf43839eda226a1bfc9a11e0e0dfc6b2433d867a113477b837f1abd013e2db85e5034e49c4893818511a6013a1bfc109126d) (ReplayFast.packedGroup 6 0x47b41074157822e04946b687af1f6d04ee424882d1f823c441488ebf015600e4086c5fb250d037e0908c690ffa02dc109869b01ba02dc6348121182623343fe818f0246045482790210aca1944325908105ee4a541ca40dd802e1d0a06ac68d1e89034e01780a70219033e06e820d05e5028e7878d1f1e29022e025801b02021042031cb13163a018c50a405b8882071c22740578b024632029cd8d1b3a0a4c6df404b802a04ec00b9107123a48f427e403f9dfe0dc2019d06d05c9005e02580530846005c09d803300a6012c01e8015022a048c02b8459135a180c345868d0d12300428981771826233418e88251e8a03c4373803e80af00f400a804b00a600bc06a803308be015c01e8ecb02ee055c091831d022a005c09d873707b20da402d8f8b0116028c6ff8f131ab63bd40d68345142614c43cd40a38202110406782991ade06b415780a301a6147c00240d38eda1e2c29881d4819f05dc08084411c5e351c70781ad055e0f8420e87cf0ede1e340ea80a30a3a0016067800501a1028e18389ee81171b2c01e8ecb119a304c0bb927309c6022c6fa8df11a7a0f840d688ad1461022e14f8d57035a27bc0f18a1280b700f418e801702761cdc0ce80df060e1b0c45c8dff0f96088c73640338096005401e80530066098401780ab08b205dc0ab8c13040a153c12a818f115a21147f080a30132121c17b40338096014c02d8033007a117c38d81f080b700f4025845f002a26b4346868b00a6233460985d70a96108a029c04b007a014c045805b03ae005401e80530d36012c22c81df0116095c102805b01a600f431686f90da60bdc06e843e83bf016c069808b007a014c4438279087e08120a9c6f90df6054a02dc08b009600f402980ab02ee202481f805b04f211643a4405b809600f402980ab207e20240bb87490096005401e805301560a1c30786090c062024069808b119a304c22c842104de224c10c824500b616ec09440d38096210c02580d3032300ec8bd40d390b6034c0458015007a014c0bb804b216e064465183b303af381c22f4191a102182405588450e8227742b48b8d0b6220e42b685491c6d034e045804b007a014c055817701a610ac1dd8cd4811700f4045804b00a605dc05580d308561382069c809207e1582045c04b00a602ac0bb808b08b2055c18080d282af34d483640d38116014c0698015007a116434d804b02ee1d2484088f313b9034e029808b0e82034c00a803d009605dc22c874921020fac0ce820911a242dc60980990ab6208c1ec40d3802a014c01e894f01a6012c029808b08b202ac0bb87490511034e183813f07d6067411d8dff0d5a3802045c03d002a014c02580ab08be26b4345868d01a6253c045803d119a304c0bb815723c205d47a280f112e1055e01e809d02ea18c414e829f1be5027634889768117005401e80530096117c4d686090c06253c101809d053e0a746f9808b0cda0672069c8cd182606142d481a5116a23da04ec09d04662d0a04ecf05046e37fa029c05300af0f74025822d03d5014e02980150bf60aa2029c04b007a117c06989ac8097014c01e834308be012c214842b002a1ff402b909f0e99015e3fe803900ae18041e140538096064c00a803d0ffa209402983171739014e025803d002a20943fe824b002a00f43fe8c690686117c02584250b8610a4215809d03360a8c029829d052e0d346a88e5f05863a8401e87fd0c160cec748836d13921a4483282b9168d014e01e834308be012c2e182a3002a014c1478d550556398a04ec825062d014e025803d002a20941a1845f0b861ff474f8e6d056a0c5c6ad404b86861d0401e80150ffa00e41598101002e0c440258115024621e4029809303d1014e3fe8c69013a0bc43b886d11246429474f8d5b1cda029415a80490c8a03340ef905c809700f41a1845f0566005402583470622344c0ba801700a5012e01e801506860acc188801700960a3c1b080538692279a025c03d002a1ff41a182b300a6126c18880170202117c22083331e0a33dc11580010ec21e2c0eb804b0a620d72025c49b020200f43fe822b0002005c74f8c55088221e408c853d1ab6029402281570322012a115c21b048640547984191814a1d6c3b087a90ece1e2c37780cb019a075c0c883e713ae176c275404b808a1cdc79c86d7106e0fdc3fb82e91cda08ac000875b20e61d9c02580cd106a275a0abc2a1057a0fdc79c4053862200f400a82b3002e0d0c22f874106ca055c1998cf7139a1ff434e8f25004e3a7c08084a909463cc443c9015049a04642a1821b1cda356c2778047014a0ad40294157807a1ff434e81010e6e0d541478c3b1d6630dc6738361047a009c17f83770952128c24f84a71dc621e480a824d0232150c7318d5509de011c036875b20e61d9c0fb84b901a2055c1b986d5107a15e21bbc01713990d9601e8017068e3c4c6898175047a0bfc4e687fd0d3a3ebc0138ec1020212a42518fc110f2405412681190a863a046b784ef008e0294029c06d00a603321b0ceb302ea339a1aacfaf051e3b521a7c7c509a10c461598015007a1ff41a78c6902460c421a7c03d002a1ff41a1845f0566005c3a683550d220d3c1aec34913a90d5614e86c50d660a443658ebf1d863af41268c6901fa18944288e6119ba126c6a986c71d750d3e01e834d02ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c4da89f083c7034409a813f024a3ee40908d1300ae35bc63f8c81044208ec7408fc1058e430c16986511d823f2407483df1eb20be41c88b7b12260f6a0e9ce2f026a068609f831b01a104fe068803d17de1c0a09ac0d10242344c01280571ade01140928fb90202086c18a82691c6e093c67e8fc11d023b0432284ab0f664172068c1011e2603447e481a1026a086c0f18e81027e38bc3fe81d31a2609cc01280c9093602ac2b2828683d31ae47e041e380ae35bc0f18d13026a068478980d11f920ac463f8c810d7a0bbc7e6824d04ae1ff47bb80ab002e114c0ba898122ea212c81f8f4483c704d4068825905dd074e78980d11f921afc0f1413583423c4c0688fc90d7a3f3400b8134834303447e48f1300ae35bc09f8e2f0ffa1afc35e82ef1f723f3409180171a2608cc0d081d31d020b6c7d18449035a27ac238919b07d9074e0d0813f1c5e03447e48f130d7e3ee40918d13004a08cc17781010192126c33941a1827e38bc06882ef1f923c4c35f8fb910a23ebc31481231a26009411980571ade01143fe810103423a0417b826f019203f424d816d0aca2cdc84041a19c5e009410082571eee05d4036875d0f22079c4428f5106ae068c6de413f9e2604fc74081a1044e08a46898c691f81068602b8d6f00923c4c0688fc9240a1e8c3b186bf05de40547dc810104c609947bb8d1310a23ebc0139200827f034426382ee81a30344740813f098e3f0478981eb027e034474087cb0072015c6b78ec1014a3c4c15281011a26011412081a105d23e8c1f68449035a032c3b6878b0d9e3f3400b89eb04923ddc0ba81d283433c4c09f80d11d021f2c7608d1300ae04a41fb824100ae35bc02280a5054a0404277853d019a1a743b58faf0ebe009c45b413f81a23a043e587fc81a3068478980d1044e08746898c691c5d03460d080d101be344a068c1a10c96015c6b780490202018409488511f5e009c068806d02ea3ddc61187fd027e33f4351837903bf037438140d18342015c3258d6f1e260aac02481010eb61d9c42487fd027e33f41718fa3035a034427786a2837718b44d341a19f8206843fe81e90246344c7898fc1045204040dd81de83d307a478941a19e263f040d08d1303d7048c0f4c6d11f7106860308057025202ac485868918fe3204456828880af046402b40fd844e011c1568aae80af03f406e805681fb3ee408b81a11f823c4c35f8fc9209e03f45fd87fc80af17d438140418d3a010402b887a83c7048c7dc41df8f8a3eba0ebc2db016506be31a869282f318cc0a0c05d0d2503e65fb87150f7d033e4738df680bb183c07c90550b9e172433f803122a200ec01c81a5032600a400a805d0c1e41540c985eb003636c44ee90cd19461cdc208835a80bb15244a5847d13ba328a018c0f9033206540c98029002a19f434181250232156c01882f5019e10e2018c6830cfa005401480f9032606540cb8199034a02e409281230232156c41680310c12180c21d805d02d20dec6fb88e707f23ae202ec135028237da018c01910763c2424a805d0a860bcc2f5804f0876270c01883091bed0506336841313161e14222864c826b0c243e140f980521a0c30180f9024a04d44fb83c317ed04d601480f9024a1a0c39240f9834e00dc33f86810052005433e91ad191a439c4478d5d00c7006c94940298d0219fc0148069105a018a034c1a50c25018e09a80690052272433e8681138e17ac307860301f2413c65685f50dfa1cdc65180630a46147c58540f980d200a433e8681138e03e209ac67f0d0200a430790550c2503e68ad893a81e3045c090817880d319fc34080290bca06bc0cc8135005217d439b89c90bd603c407c4029802a1a0433e860f0c0600a48c583c300d201dc0d78193034a41544a580f182822a92034c6810cfa00a48c586030786005434180b911d2077c0ca8199034a167c0348129081e006406b8755066a261c13689b280d300a430183c303be06540d2859f00d202e4105860f20aa06640c988e9002a1a0c08b81d7062a09a404180f10142106c21a88c683af00a40ef81950b3e075a0efc6810052180c1e188e9170602e433f80b703aa005434188b5034e27dc5fb8121099e40dc18c41af8d021a0c33f86570fd648b44fb4029905a00a2061c2931c82030c70640298cfa19fc34086030d06077c04c80d91102183c01488611f7e3eac63b872d13ee3d147de90551b7204b47a640298cfe1a0430180150d06077c04c867d0c1e1824440868f035e078c0148ed11dba27dc7a290551b360504754812d1dbe1cb42fa8ee114361ad41a9856d1db1078e00a86030c1e19fc33e86810d06077c04c81af0c12220434782930cae392c0f181a5111215b43748e470d6a181a0d7c0d9195a06ba06cc0d9017216fa0d7c5eb035e1bf43978737138e24ec05c8667029e099c42d8ca300c60d6c291840115e903660d580d90b7d078e14986571c8206640d290551b1638341f2812d13da114430341df8bca179c2a181ab078648ba0ebc3eb00d107562c580991075055e7278fbf05263b8209dc039105a07a442487c504363f047d6813b04b63a3c1238f751a22055c73f8047004e11a40ba81d51ada040c03688e30eb6061483987a9240a3f0c0938ebf1aea19e4052874503ee09f4194836907be337c7a741d582ae439a0bbc02710de) (ReplayFast.packedGroup 6 0x344c0018595020635ba001c0011f9220443428d128003000c7dc800101a9000e03680031a260004789851900e6001402b810f017e218406480b111fa240c22481c9039e3e8c47288e322de34c459089531d02166c2ec905f01fa206401180270bfd02c628c8001000601b405f80b1019321846898f13021e015c7bb845302ea24cc47181850bc604dc48a895310a624d205fc0031a260004789810f00da015c05f8f7702ea006c47140bf8002001434a803903160bba058c0050d2a098c177406d8006344c0008f1300e6015c00b810f0e06119423388671209018600b91070e05000e00280011e2631a40f44001800a015c0008d1304ba05a41914001826a001400087e31d02011c03980570646096c12f8f771f8205d40d082a105960b243918d6f1f461e8c08180e90ec6000c03640019d8202c4002803900c2344c039805704b6097c1238f77096e3a040ba8047056e07ec3d18763017e238c03680010bc6009c24d87771f5d02fe02b810321ce35ba030c00504ba0182058c057027d01ce002821b0e9901860b48872800b38bc002806100e602c4689804d043631fc64088b11f82088c11c80d11d0102c611d8233044202fa039c00500e6029c3fe8f131c5e015c0668faf005a02c416e8e810846344c08780fd0e8e02ea058c7fd18fe320425a4085816206c41f8828a80e701cc02b8135063d01ce71780c91a26009400281d900ae0a8416882cb05aa3a047608647241a19ec053879d0f2203347d784690c5220340f386dd026a01cc44283231eee09d47a883570c5a36f401b900d20fe41540b1881d010901ce71782a10192344c00282d11d0248343ce805700c20b2c06681350f4a1f443d187631d8219ec32380731f9a1ad47e08269161101ce7d784690fbe1e44023802503b2015c39b803d02f63f0430f8c6d02be12a43a985dd101a01cc33286ff1d15033601d90e68193001402b80a721e102fe7898fc1215a3a02030c0611a261a5402b80c91f8203340308d13000a3ee434a80bf01ab1afc78940bf817e0b2c08d40cd8ffa02fc90b40c98d6e3ee2030cfb9019a3c4c57880c9190200141658c7f16e21a5402b80b100c103267178005215a3a04110802500ae3b0406481751eee09a409f40c9856e48343d18763008e220a030c84b01f6067c4354005800a3c4c0668d6f000a3c4c0308d13020a38bc1198025008a1ff4055805718fe3204064816d01fa01b4740875d0f2206440b88faf1eee18a435c86d903ce3f047e58f5106ae19443168dbd037611dc06a40c99ade001478980611a2604147178233004a1ff4055805711c606447d7862902ea3ddc0b88e810192242424d83a700ae36f409c895302ff36c42a44171800a3c4c35c8fc104ae015c35e89fd002e3f32068c4bf1eed033635f8fb880c300bc00287fd0156015c05d40058d2a001468980bf10e601841358e36817f00f40b48fcd04d605c2030c0051a2635bc71781d900ae440443981f51f82086c1288f770c3e190c74092050f3a1eac21191ad18b23b0401a867b0dde3ebc1ef8469005a203448486dd06723d42002c0611ade04d468981031c5e35bc02b817f0646086c05f80cd063e0a8416482c71f46001474040cd80ae06aa05fcd6f1d820af4052821b1c5e00940228057235a02fc06880cd1d021dac3b48253049e1e4c3d58fc11eee31b43778f51110a0f7c83b40bf80ae13bc05f41ab89de13c42a38fb882ff015c19180570036238c0bf81a180ae0c7a0bfc21b004a011434a8057054205d47bb8269049e3f0471b8e8103b61e8c3b18071093612a47d781911d82151405284ef01a105c65be8fc082d3015c01e88170e0504fe1918135807a012c38140e9808a0afc0d687ad03b5034602482c31155015e06880571ade04840928d131f72011407484a51f8212ac33b87c507861d347e5817f1f5e05c410d82470e16009c7bb820f1d021d9432288c881d3015c6b780d10242344c02281251f7238bc01280e91eee08dc107875d0f221b647e5813503423d441ab813f0dc636f42c9900d026605a42ad41a1826a03440748f770242344c7178025024a3ee402b8d6f008a08dc107875d0f221d6c8398c6d03ce3f042fc82531d02481482e8fc9024e3b0209fc0d10242344c0748f7702ea38bc01281251f72015c6b78045046e083c3ae8791027e31b47e080b9016e183424786e71322413c4cc413f81a2048468980e91eee04d47178025024a3ee402b8d6f008a08dc107875d0f221b647e58f5106ae1b8c6de8037201a04cc05b855b0106099c29a8cad035504d60d080d101d23ddc0908d131c5e00940928fb900ae35bc0228237041e1d6c3b38101054204d476080a5019a032c27881ad1f920b5c7d1413581a203a47bb81211a2638bc01281251f72015c6b78045046e083c3ad9073024e0b1c7e492051d0103a606881211a2638bc01281251f72015c6b78101026a074c15081e301d23a0409f8ec1024e0b247e48fa309e2001690281ad0f461dbc002413f81a204846898025026a078c0748e81054204fc02b8d6f008a04947dc8101014a07ac7d182d7115e3f220f5c0a5004a01140d680cb0ed61d2c3af81f700da0da40b683d281d3034415080571ade04846898045024a3ee408082c721860b4c7608fa31f9202940d684f101d2032c7ac876b05f21d7c3bf806d0a2a)) (q (ReplayFast.packedGroup 6 0xffc48f415584520da48e3892f12b2006c471815504520ef4027924f0fa61eec80d891e837f0374037419f8b6a13320a5c1210ff901b60cf81bf0295005600a806c800b00540024235802a21ca030c01500c1030e00a80c2830f00540c3415d802a05720bdc01502f508ce00a830c8037005400d422d802a0c6204ac0150129013e00a804e845700541ad4229802a24da113c01507a1025e00a8096844700544fe4221802a226210ec0150f09086600a8412841f0054329420d802a168a104c0150a1901ce00a8072814300540504205802a0b9a101c0150ac5080600a87d683f7005434c41f9802a22a20fbc01515a907d600a8b0883e300547b34009802a00220f5c015242107a600a8a8e83cb005419141e3802a0c6a0efc0150641074e00a831e83a3005454441cd802a2e020e3c015147506f600a8b84837700545c541b5802a26f20d8c015151906ae00a8a92834300544dc419f802a27020c5c0151385061600a8b0482e300544c7416d802a10ea0b4c015086d058600a8ad28297005451f413f802a28f209cc0151481039e00a8a0e81b7005421c4091802a2d72031c01500c501fe4cd80910f01016e00a83d680930bec36484ab0461007603f8049003a07240e78a1300ea264a00ec049003a2c52024c01d01ce01fc02480e7003a036c58d807f02c2016a073c0db003a01fc02d80230392073c073807502c22652073c531027e04e42ed895f142a02e42af811b142221a407386e9128d04fe479813e81cf04dc0738139029604fe30a895e8273285c03a899681cf166c8a340db81b6147c00e807f00b6008c05c80b7061209dc4cc81c11432064c1d4859d1c463cba06dc4db0a3e007403f805b004607240e785db017202dc46087ef0fe21fdc40c905f122215c427b80bd0c1a257c41f8a1680ff005400e8023160a071c03f8a0f0c2a01d457f89490b4e14c487788190fe2058458084db118101fe00a801d160a071c0118009160d00762f5801d00fe0054027835a80ff00744e481370271007600a91190b0617cc2fa801b123a00742088193036a27240058137230201fc24c899680ff2afc258811b08e613a4347807f1a523ed4674844d0b5901fe39d845119d201fa00ec5f3023617d428c891d0bd60ea429f801d027e039c06d81371066069a073ca1701ce2c8a09fcb170ace284a06dc33109e61ab406d4139802a17cc08d85f5123a17ac5818139075214fc1ad8aff093a2c0209cc0150be6120c00d898f123a2c0c08d85f50a3224540338cfb15fd03f607e84d1023503b600a80ec826b00542de411b827204fc08d8134827f005409c811b02d2291a08dc0150272046c09f8bab003627244e68037039625041e680b70b3a3d9209fc139039e27340f2813f128105a60e0816c823705a409c811b026b04d45d5411b802a04e408d8b63003610bc16f4169823610bc5b1411b8236291c0b88169128105c60b38193027206f40b88ad682d305a409f8baa823704e408d8169802a061400d81691399061600a801b139a04e4523816723e22b5c26f817183260f7c711826c82db006c4e64169838204e20afc72103321794242413f83a204e600a8b7e826b0724523411b83922eaa084cf0f19de128c78641058006399c11a8dce81fb103c73884ab012205f207dd0810ff903a643887fc81930054287407b802a05d4306807b137e274c2268691000101ee00a85311041012e78e8cf109523c6a011c0151765005e682803c802b005c00a804b004500f603d80c9007a38d2064c0c9070d01ee03d80c91e79032e6a1829f1af1008e9218022818300044658fc6807b0a6c000402380460304011827f215e032c13f4023807a310c01e80150e621c7c84080231309010e2018861008638d472e836320d2370a06ac1890c190346068833d19ed034614b829d19b5032e00b887081930a7451440c79ab60a5c6a840c18e9a005c46140bf9f6e3b641498e46816302c476a82931c8902c614f82971bc501ce54985fd13f101b600d874280c33da43a140578bca3d14563814e809309dc0e6402381822182001d15f1e220874716400180023f24011806d05c60b5c3fe81df0092000c02b80731f9a1d04030893680e71cdc0279243120a0aa446e406d8046077c001805718fe320403689370e8202cc92181f91d8101b6220805700da243418f8f1280db015c00181df0882006c471806d038223e2036c0011f920fdc0ef800300ae31fc640819320661a94925864b1f8219744a0402383be000c7d180570046012c49b40238882008a030c0011f920b5c1848f128093086c0ef800300ae0c1c7898323007a17cc33983411f81008e02b84491e260c7c2248f1300023f2416c8d6f035a00047e480571ece35bc18f82cd1d8202941698e8100920a84191821b00061ed406586450ed63f043a5817b0c923dda001c0031e26008c03080031e2600047e4850700da2724098810f05da031c689406d80c200047e4850700063c4c02b80a723f2043c6894061800616647894023821235ba001c0011f92015c001803d00c21c0c2fa85f31b0a35bc081914d1a25001612d8322800700047e481271d82000c74080570646086c0028d6f0216040c15a8fb91a2644040fa831f1f823ddc16b86451f4641740d6844706de1e843e6841e800b00047e480571ecd000e0008fc91022) (ReplayFast.packedGroup 6 0x1a4400e404d875200042a0811b009a0144086815901661a743e5813480a30144000404d875200040268051809e1a4478c8309040501360ad815d1092216c2b280fa803b0144026801c82bb069405b8849119a304c3fe80dd006614fc17e88ac82b7150406e4135826a037a0acc7fd0002067405986c10d8a1f2c0868f188213006c0df4065929e0004032810882ab31f463a84a917a905465e98c73095231ea08fcacd00dd044e0c782dd0d0d02a615082208147044c06440058146043408f80a900720534002813b8cee1cca002c03918b2082c054814d0002074c150800500c61c8438e81a701921f14834813b05ae3d8419283970411053664682068277056403141138d5a345474188bb1f61028e08680a300c60c5c343410d824a000c139810d022504d614886c51d7d0436092810d00021b1409d4113824a04640018273016e043400086910166044c2fd8844822709cc15187c502b504365e180ee816702cc78a86c51f85039e01c80b70219037e677814d1e21035675f84a91d75028e139800280a301444e9409f82e206140e180e6813b16142a79235099902562548e28805300a46dd40138026029c0a8408182260552032c31d0536128c71440299f5a15647e2400380d6018c00a8003010200a40e581c501ba25bc1f589c9006e45ec0f2901510be057c07d4029802a062c0358063005206ac032830f03ca33ba040c081035601ac00180010052028a040c02900d6018c00a80030002072c051809c80d7000c0008029002e005439b869100d6259c00489d480d71cdc0268051209e046c1408673040634440e0806b13dd014642381bc809b17ac0284029800600a40264051839e0252014c00101be00a2026c02f0006018c04f86e500361d34040815d009a01448b7846b1555020600d8063005e077c0db8aab026a0354040815d8416057206ac11b0a9216fc3318fb6813f005406a809e82bb069c19380ab03ca1ff2051c063061e07943438f110d5a028c3548f1482b31ab468a8105820635c2064cd11020635b2051c6c519de08bc7334029824604841824003814600a4001868700c6032431580ef80621a4a064c0a30052000c34380630252254439b864d017202dc00b80310e5206bc34980c901de1f54082414d89523c32085c11b03a207a40d883a5041a25248a2410582362ab400489ef0cea27cc2398fac81df1cdc00180a300521a1c031812912a2193405c80b7002e1ca401881af0192046c34785ef01de20fc1078aad12622524184814c81df028c01480030d0e018c09485ef0e6e2544326801702b90326827853d1b2a075426985b902b900a600181e5024a486407f8042800708d44a88003005244c404f8051019211ac06ac4c90996326401780d50be212b2064cc9900c600bc06a80c88053048c0018737002e03fc01486930c5603bc0828309041d041600b812301c6046c827815c81df005c091830701c63c4408d865f209e1de2001c0790036028c8b7895100c62aac1198c4b1aae000c0858f551e1d000e0018df51892355c7888e67021608e40cb8f0e814705f407781e512a2028c0c481a0814705f407781e512a206841198c490336056478880a30d5204120accac10b72481c017832d0e5205641b341a18c9a0dd40c1419b989631246fa804d11623c4411c8105032f12fc77d417d81de029c0be803b017503260f980c882fb03bc0f2806321ce088c01b872d034e22248858193036207144f9415596223c3a089c113021e343a077c115023203bc08d888102fa407c33740ef823204540aa84d10c5603ba0aac11901ff18d4077c0290d25038e7878f1109423c32070c1970072066494340b38d661ab478840919a2a3ec42548fc2810b334473d84a91cfd016678689431e4901560ca81a7131a0f0c30083dd00aa005c2fd903b11ae03b202ac11900aa0164176808480b3015408c805905d6021642488b880b3015405c80d7032a069c02a90650786404430087330e421a8c1424055822a046400b80b7017203fc02c805501de171c81f87c510921344042811b01a21dc42558879052e338a042c041008713440be811a803b259c0e481a0802f02dc05c85e90326183419783a90cce038c07081170aaa069c0598017010a21241e190110c021aac45c40178326199c099909b0aaa0ea405b85e9105a00a40bc808b1466213c00b801d0e3a286c0218090810b15542f482fd010a1ff20a8c19b0fb905265668672801f003c05b801b1392216c11383c501b6028402d88c6801f018c396873718b243044e481a70416003c03a408b8ffa0bf413d40758bd6022c115406380ea06640d3803700c605240e9821f034610b4923414980ea06640d3806320ca00dc3908179182623348a8406380ea42cc06e80750332069c39090b303d61efc2a7855500c503d660987fd119a1fb2077cbdb0e6502f61e2828913ba1cca03ac0bd0452255c0dc80ef11f202f40118957045234c403a916f139203d44a98137028a05244a680d3014e007c02c8959076a214c0a885190a42196c83d811a81df02f44ab81c9045102f600d88e30452256402783bd02aa249c1c2892f09c227248ac91f1080e00dc18180bd249603bc08d891f028e19741ff85c112a502f68ac91f1121e25341148303017a1384203801b11c625641de804f03f22bb43ff87d908aa))) (q (q (ReplayFast.packedGroup 6 0x49c00890a105f60124000880b004e153402384a310de1f9c3b2811100c601c410d806a80530134003812721420bec03181f1010100460268007024e012402186f7024a361403180a903a60b5c008901f0cfa43ac86a91ad218218cc35184ff037e40942f5801b09c2046c042802900ce32e46888ca11a2e47ec3ce865d102621b406a402980c6013c10281b30cba0322008c049008601340548007024e000417d82310a9a22ec40540078092013400380110086049401680290596074a016c04d009200440218125000e0b1c3ac81810b4900a602680490022010c09280070152074c16480290e3242ba014c001009a012402181250146018a012c1ef0181004600380ab0092013401481e5043609a412980251a1a32e468a8d0119a200b431481d305963284484835706b20cfc6558d1719f200dc31681a320fe06940b18010804b01340148063000e01240e982cb020a074c1658063004a040c6a0402583ca086c134825303a60a8416580630156040c1d380251ad2352c6b08d390c5248341ab922480530134092800700d60c543ac8001005234543588d0e8053001c026812500d60c543ac80010436012401480450d623eaa022c0270002045c092810104d2094c3588e7d1ad6011c161806e8053013408b812500923ec47dd8d71008a01ac10d831504d21d647bc81770001001e04181130092001c7d88d150106029c02680431f860244092823b02360504084863300a6037c7e740078106029c024804d0052343466e86290cf6044c0218d11024a088432181e5235a43040a082a10c66345c04d824f03ee0b3c1688d011a164354650833b014a33e44d4836b000d026e0148083009a01240538113008605043198d17024a079410d90c104423434016862919a209d408f8ca11212026c17c91ae823f46b402680491a1a236487390d5006e32ac09680d5867233e2014c083009200a4089804280df39f47b991ff02ea22ca035c06b029201ba014c083014e012402681250442044c03191ad21820504150863300523eb406a8db7006e439c0818d6881ab3ecc0f2821b192a1e3c3ca90730eea076c73d824f03ee3dc419b81731e9500a602480a701060134092811303ca086c0a0863301aa19ec11082a1218246b4012811f026e00a408d80df1f8a04bc636878f20e6076c742824f03ee215c0508f7a825f326c19c8313235d00a6026814125c218cc09280630226012424d806709521524014801b139206d40e28968823f013409280630226047c08d84a91b7600dc87380c8823f01340a08633024a01240848dc1009a044c0248125021236ec32184690282185c0f2821b04420a8401281d9023e34e41688d9303b61e743c887df101a079c3768752823f0134092810d8206018a084d1ad18b2044c01b801f21ce02b46ae85b50be6134c2c2814c81ab018c75d80d51d8a037c6cc80370206439c6a940df8f323252041c0a70092013400082fb042a0a5475d80df1d8e042409280630302020415081e50436009400082950c460b4446c854d008e22ec8ff82310f3a05ec3c8897303ce1b641ab833f1d8a36640418ea68213000414a86b11d79037e3578000814f013465c8e3101be0434364812500c602046ef867b009238a406f80010c4204240268cb9021a1b240fa82530a9a191c23481dd0436011c11082a123fe1e7440686dd0f461d8c3d087c704d225cc0928063004e029c46c818d06de2bec24d8067088e05941e386eb1c6618b437e8c590a92122c2bb410d8d620002084c0df00021ab411840df809238a465c804d0226010c71681250952018c08d85090206049462c8d4111b2439c01b855d09c247f429d84ac8107435483f40498f8a00ec02490e722f6018c041809585f60206081811c80a30c5414340498076012408484808093020c0268051023602dc31c87c50e660c04092862f009101460418001209e185441f8050809b013404080838c6a0502040c04d010203bc31580830af616140a884d30235020e026808101de18dc315811f00de000c13c80430e52046405b80b9012a046c29e8d9503aa134c0f585b911b6020c02d4095809a0204077862b008618dc08f806f021a1ca4001815501be04ac03f80d51ce20a3404a412b81de18ac31b8759215e075c734885b0d2e1d2208fc04d010203bc31580430c6e017480f80b70bca413c978853f02361a8c0a880df012222b435c90af1ce10206031808106163c3402681131e2237d4677864d00ba1a4c3198f17023e02ec01b84091b3d047e03180a70d0d044e3158140810320b402640658616018a026c04d00c61a1c0268317009a018c4a7810f009a233460987fd00ca02ac089806280cb019402687fd0322020408d80df129e399c0c180ab1826233408f80370602454208fc0630236019c6fa8d9f02560d8c11f817f023d04ae6cf80471bea00943fe8001025e1e3c3ca90730eea050c62e813d22163bbc095862d0dc61b4c78a8647241a07f415082c106d241047654081929e399c0238183000237d4311804d0ffa064478680ab093602ec01b847d1b3e1a44040411f8c5a37d41a590591ddd02060128475176a1f943f387970eca24e40f34065809a0204031404d82120134032869d1092010a084c11f0167413c06e40658236253c18e8065095618bc0ce404d821200041d4804d00a3) (ReplayFast.packedGroup 6 0x1a4c31a862b218220b405c8017001a39c402187370082048c03c840f0da2011408d904f17ae024c03e801d0006082c298803f04ce426c20c4045881e39c425080e3187a37e2021c00d009e309a004c779001200fc0c3404180ba20b480f800d0d2618d431580fd0082037408c800d0e2a2fdc05b904f0bde14fc04585270d461aec1004041905a003402e86930c6a18ac07e80050e2a2fdc05b801701ba4bc4456804c807f100c200809e8063497c1e7839c8053006c2f585f30e6e06a409c81cb127d008603181b300d900360108117001a00fc05c80ab00820a0c1638211062a41b4840830100621ccc33b81250426001401481eb07d6026446d804501e2135431c40418042049400680ab060200c439986770052084c01f800510b640dc02280b3008100860068031007e0014014806310fe010c0e982cb0042040c0654043801a02ac05d803700760c0401887330426010c840906d00e236c44ee404391fe0032018c00d007e02ac8578031024a012201fc121084500c600690af01560c0483182c90e920b1c34191f3024e00c40068035815601248574031833202e4108885b0266156c45f856b0b1e162c02f400d805200d400681210062017419580ef01fe18dc01f4031801a048401a80290d9200c40218050801b003400d85e503ca00d4030805d065620b4033802f229a02ec2da809d20261ca42fb406780ba0cac01a8029007e01ac440403f800a02fc268811b19c60a4c01f4061806a00a4364803100a20974021c07302361a74012c043000900360068c5900c2439c05d820b015a008c0f28063006a00a403a80670d9200c402881e104ba01cc1b8869d0206009203ac1e500c6055c6bd81e104ba040c1b8406780ba00d40148729028218dc32b87eb03d615aa030cc5900c600d40148039007600dc01786c9034e017419580af03a602fc5c78024801b008c0f280350052179c8d6806100ce055c364805d21820cac0a0872903a601d405f8635023601bc07584ad001a02244798049000a338c19c88c5080a030a037c193168a1952033d1ad00720c5c45f4061804600d4014806100ce00540ab4067807203746204061895a3d840e94035824a079401a8113235a050403081a50c6618d4033801b1ed24a4a033c0370c6a15242a38bd7091a14ac0a74061806a04940a086330c6a18dc110811303ca222403085490a8e12342958023095a318406e80a115de085c4144061824a050431986372182018c4e4801b1112099c651806e806b01843e2812500c2316401a80cd012a018a030c0770e6e0494031806110be46b462c807b0036019c040811d02060bec01780bb041602b402b81a6810347f446c84e080cf006c2f58221024a018c29d811b229a001417d80670206047446c80f311be1114102407b81ba01da030c67700ee018488e812501ba006c27e40778e6a013c33b898480a33b647f982971f6d00c625286c8805b039429e8080805300c408d80290a6e018a014c0310a3200a40168683016e3bc4180828705120b1c164885b0e9204cc2ad80d901e217c2016c02d005200c408d80510c5618d4090800500ee01ec2518e4305263b4a03dc16f000901de4ba800480a303bc014402d905a00a6018811b005a014434e8029202a048401340518236052c00282fb094612ac118862f016100a612f825d004f001401381ed0052128c14b8ed2805b039c018811b024202ac093800506021ccc31c802d008319cc2b28050806314640208063024201dc018806a80ef14640208063024201cc0028117016e02e4827802300ee00ac474848d204e144477885d10ba60bec39981a700f640dc4b9816b09a101de109898480e712941a7406b8d260cac6e9402b80e601dc202806b005501de292851f037901ce0398405039a14c40dd407380d62c6a008c1930bd2069c01b81310176195400987210021010608081d302021464020915b00ed010628c80730202079403a804081031234813851121d642842e886350c66067c1164075891a46b40a0862b0c6a134404680d3243a02ea020c5390a6614640808041091a46b403a80cd01a623640028855012e43542008b6880eb217c2f381010a32144408e85d1020e454401782fa80e70b2c1669026808312342f381e500e6097412f80410b06340a039c1e504ba097c26840718302151c16582cd256d01be0278074800f101c0038209106201ca035c5311c29014e06d8209019d0136003816d019d01261d3885a808f49cc14e927305323912021cce3052e010a022c4d102360d44021829f007d010e43e8fe8805b00b425584a1197a0a7c692402d80520a7c3588e52805334cc2518fec804f12ac2508d25052e3382012c4d10236329c25584a11949001e003821d043100460b38168800f103410c4005804e0044026800700921294021812503ca091c0028024804f20b40034011800e004431b90ea802301340248007094a010c09281d305ae0a846c2812703ca091c10d8001057600446868cdd19a23444234862103ba19e4052864523f61e743d587df101a09f436e83df135241ac8348d1719561a4423c4011809a001c02484a5008604940f282471b0a074c15081270002043415d400780920134003801105a6009c1108042804f0b4c12981e28023013400381270022428401386c9024a00a2013c04d000e)) (q (ReplayFast.packedGroup 5 0x46b40a0801b0c56004c029804d150617cc07b40139392446401b85830026007a00bc007001a008c06e8c27183e00f400ac72102f21cba003c0050006018c006887f062e20b4068810f000d002639887350e3e1c8433b80fa800f040c06340038056003400187fd000e19dc39a40078056003400187fd00120f74006802b000602dc3fe85fb002a046c34e800920ca1ccc38e906901ba00e400b80ed003a1c7c2e885c7131a001c6118261000a034401380570ee2197401284a90a7e016402a830905fe0582003c21b002e03b426b898d03f6001c2c087050f7a17c4402816d07260464244401d87ba0514018401580560034001904f004603744ce40098056003400187fd237e04ea001c02b01560c043988737002e005400e885b00060014016904f001100b60068003005600740d380e1129e216c00290810c12180c08d9161008e12a4335819c8007007442d90810c12180c0d38195005602ac18087330e620034091854b0b3e18ec00186710236458418e80470942067200ec0150172005c01580ab06021ccc00681a520ca03d44668c130bae00cc34680b5005a00fc091831d0082053c099874905c6409c94a811b0a5a0072020c14702a61a84075403f81560c04006802b0e66419460981a5119a175c05a80f50e620de406e4015805602ac18080150e6100ae00680b701720174349862b0c6a00fc1e2906306020664015804102361bd405a81d511150106015800d017200fc05b83c520c60c0442d802d0252001402e86930c6642cc39b81990c6a18ac30b882d002e1a3c02180450cba1984020844500960b6c1398aac808b146467a8dfd1ab2251479a86db25e2242c1af88411e66207c1628e6b05b63c7422281ad038e49fc09f4043801a20b402e86930c5618d401580b9007e02dc1e290630602216c0168129000a18cc8598737002e1a3c1848299060e010432e81eb041e30340958bc28083146405b80410bca4bc404c8aad110e007a020c49b002e1de48e280c5110e042a016c2e101ae04cc3a4402b80f2048c02e86930c6602dc01f83c52166216c18090630c6a18ac4168017001a0104016802b0236010c022852d003a3da489940459c8e0a64793404380f2216c05b8301001a021c099874905b610b402d8270805b048c78880031f6e1afc043802d1f85010602e86930c6602dc01f83c521660c0483180430006086c049811b0cba0102021c0b7007e0c0483183c50056046c32e8661008301e408a812310b602dc00b87790be201a4556857f016a021c28a802d82660b8c3a4402b824602dc01f830120c620b402e800d209e01f4016855b0056313c519403f80ba) (q (ReplayFast.packedGroup 3 0x27240c9906500161ccc153849b22b6492c38e861b062e1ce4008906905e6086c112903b0c82199441588130de61b7c77a8e91052e3bba009c007001a0d22000c77100023c441488ebe801300340048007800a000c2118006801f000c0324007800a07fc0018005005e316410581a70176003407c8729184e008c00d85f30c9d00160018063001a001400380170bca004c00a87290282006c315806f003a1c5407c8e710032057c0078021009a2a0c014808e803b00540018034802b001c00687fd0156004c34d8727002e000c8bd803b006e36c402480bc8027001c00680e9002e001c0028003001a005460f807f18b2) (ReplayFast.packedGroup 1 0x80050006108a000c007001a1ff40028929001203740f58003001e004c00d802100060014003800d0ffa006c125801318d200042fd898d005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29952 : (runProg 6 (evenMask 217) (s29952,get4 s29952 0) p29952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 53] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h63 h70 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,Z7840,(R u1 Z3 1)⟩,⟨Z967,Z5225,Z967,Z967⟩,⟨(R u22 Z1521 22),Z6312,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2506 113),Z7431,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z176,(R (R Z4252 u63 63) u127 127),Z176,Z176⟩,⟨Z1083,Z5367,Z1083,Z1083⟩,⟨(R Z1779 u102 102),(R Z6588 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2713 113),(R Z7535 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,(R Z4791 u102 102),Z353,Z353⟩,⟨(R u56 Z1208 56),(R Z5610 u90 90),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2026,(R Z6839 u94 94),Z2026,Z2026⟩,⟨(R u43 Z3009 43),Z7646,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z607,Z4969,Z607,Z607⟩,⟨Z1389,(R Z5761 u102 102),Z1389,Z1389⟩,⟨(R u107 Z2229 107),Z7190,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3439,Z7743,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z992,Z5248,Z992,Z992⟩,⟨Z1599,Z6404,Z1599,Z1599⟩,⟨(R u49 Z2528 49),Z7450,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,(R (R Z4552 u63 63) u127 127),Z193,Z193⟩,⟨Z1148,(R Z5400 u124 124),Z1148,Z1148⟩,⟨Z1849,(R Z6739 u94 94),Z1849,Z1849⟩,⟨Z2832,Z7575,Z2832,Z2832⟩⟩,⟨⟨(R u70 Z391 70),Z4843,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1252 u120 120),(R Z5638 u90 90),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2054,Z6862,Z2054,Z2054⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7665,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4992,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1413,Z5797,Z1413,Z1413⟩,⟨(R u43 Z2246 43),Z7238,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3503,(R Z7771 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R (R Z5276 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1625,Z6442,Z1625,Z1625⟩,⟨Z2575,Z7468,Z2575,Z2575⟩⟩,⟨⟨Z309,Z4676,Z309,Z309⟩,⟨Z1166,Z5521,Z1166,Z1166⟩,⟨Z1877,Z6788,Z1877,Z1877⟩,⟨(R u56 Z2851 56),(R Z7601 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4875 u63 63) u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1310,Z5675,Z1310,Z1310⟩,⟨Z2093,(R Z7073 u94 94),Z2093,Z2093⟩,⟨(R u126 Z3306 126),Z7691,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 Z783 16),(R Z5018 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1434,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1434,Z1434⟩,⟨(R u45 Z2306 45),(R Z7263 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3579,(R Z7787 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1029,Z5335,Z1029,Z1029⟩,⟨(R Z1673 u94 94),(R Z6536 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u56 Z2647 56),(R Z7492 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z334,(R Z4748 u124 124),Z334,Z334⟩,⟨Z1188,(R Z5578 u124 124),Z1188,Z1188⟩,⟨(R Z1939 u102 102),Z6811,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2921 113),Z7622,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4926,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1326,(R Z5722 u124 124),Z1326,Z1326⟩,⟨Z2179,(R Z7128 u94 94),Z2179,Z2179⟩,⟨Z3355,Z7721,Z3355,Z3355⟩⟩,⟨⟨Z883,(R (R Z5046 u63 63) u127 127),Z883,Z883⟩,⟨Z1467,Z6110,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7415,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3635,Z7811,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7845,(R u1 Z18 1)⟩,⟨Z971,(R (R Z5234 u63 63) u127 127),Z971,Z971⟩,⟨Z1573,Z6326,Z1573,Z1573⟩,⟨(R u113 Z2511 113),(R Z7435 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z4296,Z181,Z181⟩,⟨(R (R Z1093 u81 81) u86 86),(R Z5374 u102 102),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z1784,(R Z6600 u94 94),Z1784,Z1784⟩,⟨(R u113 Z2720 113),Z7542,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4819,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u56 (R u22 Z1216 22) 56),(R (R (R Z5616 u63 63) u90 90) u127 127),(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2034,Z6847,Z2034,Z2034⟩,⟨Z3065,Z7651,Z3065,Z3065⟩⟩,⟨⟨(R Z614 u80 80),(R Z4976 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1393,(R (R (R Z5767 u63 63) u102 102) u127 127),Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z7194,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3471,Z7754,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,Z5253,Z996,Z996⟩,⟨Z1604,(R Z6416 u94 94),Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R Z7454 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4588 u63 63) u127 127),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1153,(R Z5409 u124 124),Z1153,Z1153⟩,⟨Z1853,Z6745,Z1853,Z1853⟩,⟨(R (R Z2838 u120 120) u127 127),Z7582,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R Z404 u80 80),Z4853,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1266,(R (R (R Z5646 u63 63) u90 90) u127 127),Z1266,Z1266⟩,⟨(R u56 Z2059 56),Z6868,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 Z3186 126),Z7674,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z724,(R Z4999 u124 124),Z724,Z724⟩,⟨Z1417,(R Z5808 u124 124),Z1417,Z1417⟩,⟨(R u43 Z2250 43),Z7244,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3517,(R Z7775 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,(R Z5287 u102 102),Z1017,Z1017⟩,⟨(R u16 Z1633 16),(R Z6458 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2591 49),Z7475,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,(R Z4700 u124 124),Z320,Z320⟩,⟨Z1176,Z5532,Z1176,Z1176⟩,⟨Z1882,Z6792,Z1882,Z1882⟩,⟨(R u56 Z2855 56),Z7606,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4882 u63 63) u102 102) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1314,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1314,Z1314⟩,⟨(R (R Z2101 u102 102) u120 120),Z7081,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨Z3320,(R Z7697 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z787 16),Z5024,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1439,(R (R (R Z5867 u63 63) u124 124) u127 127),Z1439,Z1439⟩,⟨(R u109 Z2321 109),Z7398,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3589,(R Z7791 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z160,(R Z4020 u102 102),Z160,Z160⟩,⟨Z1033,(R Z5342 u90 90),Z1033,Z1033⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6552,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2670,Z7506,Z2670,Z2670⟩⟩,⟨⟨Z341,(R Z4771 u90 90),Z341,Z341⟩,⟨Z1192,(R Z5588 u90 90),Z1192,Z1192⟩,⟨(R Z1966 u6 6),Z6815,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2946,Z7628,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z558 107),Z4931,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R Z5727 u102 102),Z1360,Z1360⟩,⟨(R Z2203 u110 110),(R Z7138 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3384,Z7729,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R Z5195 u90 90),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,⟨Z1477,(R Z6134 u94 94),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7419,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3653,Z7819,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u81 81),(R Z5238 u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1578,Z6334,Z1578,Z1578⟩,⟨(R u113 Z2516 113),Z7441,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,(R Z4432 u90 90),Z185,Z185⟩,⟨(R u22 Z1099 22),(R Z5379 u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u107 Z1819 107),Z6664,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 (R u22 Z2750 22) 56),Z7567,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4826 u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1221 56),(R (R (R Z5624 u63 63) u90 90) u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2044,(R Z6851 u94 94),Z2044,Z2044⟩,⟨Z3074,(R Z7655 u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u45 Z634 45),(R Z4982 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1401,(R (R Z5778 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u107 Z2238 107),Z7201,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R Z5260 u102 102),Z1000,Z1000⟩,⟨Z1612,Z6426,Z1612,Z1612⟩,⟨(R u113 Z2552 113),(R Z7458 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4620 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,(R Z5510 u90 90),Z1158,Z1158⟩,⟨Z1862,Z6780,Z1862,Z1862⟩,⟨(R u56 Z2843 56),Z7592,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4860 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z5657,Z1293,Z1293⟩,⟨(R u56 Z2063 56),Z6872,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7678,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z764,Z5006,Z764,Z764⟩,⟨Z1423,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1423,Z1423⟩,⟨(R u107 Z2270 107),Z7251,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3524,(R Z7779 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z5298,Z1021,Z1021⟩,⟨(R u16 Z1641 16),Z6474,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2605 113),Z7479,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z325,Z4735,Z325,Z325⟩,⟨Z1180,Z5546,Z1180,Z1180⟩,⟨Z1886,(R Z6797 u94 94),Z1886,Z1886⟩,⟨(R u56 Z2859 56),Z7612,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z512,(R Z4891 u124 124),Z512,Z512⟩,⟨Z1318,(R Z5699 u124 124),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7095,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3326,(R Z7701 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z797 16),(R Z5030 u102 102),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1456,Z5992,Z1456,Z1456⟩,⟨(R u109 Z2325 109),Z7405,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3613,(R Z7795 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4120 u63 63) u127 127),Z164,Z164⟩,⟨Z1037,(R Z5346 u90 90),Z1037,Z1037⟩,⟨Z1731,(R Z6570 u94 94),Z1731,Z1731⟩,⟨(R Z2678 u124 124),Z7517,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z345,Z4777,Z345,Z345⟩,⟨Z1196,(R (R Z5595 u90 90) u124 124),Z1196,Z1196⟩,⟨Z2006,Z6821,Z2006,Z2006⟩,⟨Z2962,Z7636,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z577 16),(R Z4939 u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1368,(R Z5740 u124 124),Z1368,Z1368⟩,⟨(R u43 Z2212 43),(R Z7142 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3401,(R Z7734 u94 94),Z3401,Z3401⟩⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),Z5201,(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,⟨Z1507,Z6182,Z1507,Z1507⟩,⟨(R (R Z2483 u80 80) u110 110),Z7423,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3672,Z7828,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z988 u81 81),(R Z5242 u90 90),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1586,Z6356,Z1586,Z1586⟩,⟨(R u49 Z2523 49),Z7445,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z189,(R (R (R Z4468 u63 63) u90 90) u127 127),Z189,Z189⟩,⟨(R u22 Z1106 22),Z5385,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1833,Z6688,Z1833,Z1833⟩,⟨(R u56 Z2793 56),Z7571,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4832 u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1244,(R (R (R (R Z5631 u63 63) u90 90) u102 102) u127 127),Z1244,Z1244⟩,⟨Z2049,(R Z6855 u94 94),Z2049,Z2049⟩,⟨Z3078,(R Z7659 u94 94),Z3078,Z3078⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4986 u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,(R Z5789 u102 102),Z1408,Z1408⟩,⟨Z2242,(R Z7218 u94 94),Z2242,Z2242⟩,⟨Z3496,Z7765,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3827,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R (R Z5267 u63 63) u127 127),Z1004,Z1004⟩,⟨(R Z1621 u127 127),Z6434,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2556 113),Z7463,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4640 u102 102) u124 124),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1162,(R Z5514 u90 90),Z1162,Z1162⟩,⟨Z1870,(R Z6784 u94 94),Z1870,Z1870⟩,⟨(R u56 Z2847 56),(R Z7597 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z475,(R Z4868 u102 102),Z475,Z475⟩,⟨(R (R Z1305 u81 81) u90 90),Z5666,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u56 Z2069 56),(R Z7044 u94 94),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z3281 56),Z7682,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z774 u80 80),(R Z5013 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1429,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1429,Z1429⟩,⟨(R u107 Z2277 107),(R Z7259 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3564,(R Z7783 u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,(R (R Z5306 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1658,Z6480,Z1658,Z1658⟩,⟨(R u113 Z2617 113),Z7484,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z4742,Z330,Z330⟩,⟨Z1184,(R Z5561 u102 102),Z1184,Z1184⟩,⟨Z1890,Z6803,Z1890,Z1890⟩,⟨(R u56 Z2865 56),Z7618,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4902 u63 63) u124 124) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1322,(R Z5709 u102 102),Z1322,Z1322⟩,⟨Z2175,Z7113,Z2175,Z2175⟩,⟨Z3339,Z7708,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5037,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6006,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),Z7411,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3619,Z7804,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z172,Z4220,Z172,Z172⟩,⟨Z1041,Z5357,Z1041,Z1041⟩,⟨Z1756,(R Z6580 u94 94),Z1756,Z1756⟩,⟨(R u49 Z2688 49),(R Z7531 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z349,(R (R Z4783 u63 63) u127 127),Z349,Z349⟩,⟨Z1200,(R Z5603 u90 90),Z1200,Z1200⟩,⟨Z2020,(R Z6830 u94 94),Z2020,Z2020⟩,⟨(R u126 Z2978 126),Z7642,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z593,Z4947,Z593,Z593⟩,⟨Z1383,(R (R (R Z5751 u63 63) u124 124) u127 127),Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z7159,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3432,(R Z7738 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z958,(R (R Z5207 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1515 u94 94),Z6302,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2490 49),Z7427,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3683,Z7836,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7841,(R u1 Z4 1)⟩,⟨Z968,Z5226,Z968,Z968⟩,⟨(R u22 Z1524 22),(R Z6314 u94 94),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u113 Z2507 113),Z7432,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z177,(R Z4264 u90 90),Z177,Z177⟩,⟨(R (R Z1089 u81 81) u86 86),Z5368,(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,⟨(R Z1780 u102 102),(R Z6590 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2714 113),(R Z7536 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4794,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1210 56),(R Z5611 u90 90),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2028,Z6842,Z2028,Z2028⟩,⟨(R u107 Z3041 107),Z7647,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z611,Z4970,Z611,Z611⟩,⟨Z1390,(R Z5762 u102 102),Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z7191,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3460,Z7744,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z5249,Z993,Z993⟩,⟨Z1600,Z6406,Z1600,Z1600⟩,⟨(R u49 Z2529 49),Z7451,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z4572,Z194,Z194⟩,⟨Z1149,(R (R Z5402 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1850,Z6740,Z1850,Z1850⟩,⟨(R (R Z2834 u120 120) u127 127),Z7576,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u70 Z392 70),Z4844,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z5640 u90 90) u124 124),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u56 Z2055 56),Z6863,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u109 Z3150 109),Z7667,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4993,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1414,(R (R Z5801 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u43 Z2247 43),(R Z7239 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3505,(R Z7772 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨Z1009,Z5279,Z1009,Z1009⟩,⟨Z1626,Z6446,Z1626,Z1626⟩,⟨(R u49 Z2576 49),Z7469,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,(R (R Z4689 u63 63) u127 127),Z310,Z310⟩,⟨Z1167,Z5522,Z1167,Z1167⟩,⟨Z1879,Z6789,Z1879,Z1879⟩,⟨(R u56 Z2852 56),(R Z7602 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4876 u102 102),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1311,(R (R Z5679 u63 63) u127 127),Z1311,Z1311⟩,⟨(R (R Z2096 u102 102) u120 120),Z7076,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7693,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5020 u63 63) u127 127),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1435,(R Z5854 u124 124),Z1435,Z1435⟩,⟨(R u45 Z2312 45),(R Z7264 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3581,(R Z7788 u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z157,Z3976,Z157,Z157⟩,⟨Z1030,(R Z5337 u124 124),Z1030,Z1030⟩,⟨(R (R Z1674 u80 80) u94 94),Z6537,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2648,Z7497,Z2648,Z2648⟩⟩,⟨⟨Z335,(R (R Z4750 u63 63) u127 127),Z335,Z335⟩,⟨Z1189,(R (R Z5580 u63 63) u127 127),Z1189,Z1189⟩,⟨Z1955,Z6812,Z1955,Z1955⟩,⟨(R u113 Z2928 113),Z7623,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4927,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1327,(R (R Z5724 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2197,Z7133,Z2197,Z2197⟩,⟨Z3357,Z7722,Z3357,Z3357⟩⟩,⟨⟨(R u22 Z894 22),(R Z5048 u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1468,Z6118,Z1468,Z1468⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7416,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3637,Z7813,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7848,(R u65 Z19 65)⟩,⟨Z972,(R Z5235 u90 90),Z972,Z972⟩,⟨Z1574,Z6328,Z1574,Z1574⟩,⟨(R u113 Z2512 113),Z7436,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z4404,Z182,Z182⟩,⟨(R Z1094 u81 81),Z5375,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u43 Z1789 43),Z6618,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),Z7552,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4821,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u56 (R u22 Z1217 22) 56),(R (R Z5617 u90 90) u102 102),(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2035,(R Z6848 u94 94),Z2035,Z2035⟩,⟨Z3067,(R Z7652 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z615,(R (R Z4978 u63 63) u127 127),Z615,Z615⟩,⟨Z1394,Z5769,Z1394,Z1394⟩,⟨(R u107 Z2235 107),Z7196,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3472,Z7755,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z5255 u124 124),Z997,Z997⟩,⟨Z1606,Z6418,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z7455 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4592 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1154,(R (R Z5411 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1856,(R Z6755 u94 94),Z1856,Z1856⟩,⟨(R Z2839 u127 127),Z7584,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z406,Z4854,Z406,Z406⟩,⟨Z1276,(R (R (R (R Z5651 u63 63) u90 90) u124 124) u127 127),Z1276,Z1276⟩,⟨Z2060,Z6869,Z2060,Z2060⟩,⟨(R u126 Z3189 126),Z7675,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5001 u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1419,(R (R Z5810 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z7246,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3519,(R Z7776 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1018,(R (R Z5289 u102 102) u124 124),Z1018,Z1018⟩,⟨Z1636,(R Z6460 u94 94),Z1636,Z1636⟩,⟨(R u113 Z2602 113),Z7476,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z321,(R (R Z4708 u63 63) u127 127),Z321,Z321⟩,⟨Z1177,Z5537,Z1177,Z1177⟩,⟨Z1883,Z6794,Z1883,Z1883⟩,⟨(R u56 Z2856 56),Z7607,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4884,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1315,(R (R Z5692 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3322,(R Z7698 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z794 16),(R Z5026 u124 124),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1444,Z5970,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z7399,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3609,(R Z7792 u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z161,Z4032,Z161,Z161⟩,⟨Z1034,(R Z5343 u90 90),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6556,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7507,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z342,Z4773,Z342,Z342⟩,⟨Z1193,(R (R Z5590 u90 90) u102 102),Z1193,Z1193⟩,⟨(R Z1967 u6 6),Z6817,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2950,Z7629,Z2950,Z2950⟩⟩,⟨⟨Z559,Z4932,Z559,Z559⟩,⟨Z1361,(R (R Z5729 u102 102) u124 124),Z1361,Z1361⟩,⟨(R Z2204 u110 110),(R Z7139 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3385,Z7730,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),Z5198,(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1490,Z6138,Z1490,Z1490⟩,⟨Z2435,Z7420,Z2435,Z2435⟩,⟨Z3654,Z7822,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z984 u81 81),(R (R Z5239 u90 90) u102 102),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1580,Z6336,Z1580,Z1580⟩,⟨(R u113 Z2518 113),Z7442,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,(R Z4436 u90 90),Z186,Z186⟩,⟨(R u22 Z1100 22),(R (R Z5381 u63 63) u127 127),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u107 Z1827 107),Z6672,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),Z7568,(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4827 u90 90),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1232,(R (R Z5625 u90 90) u102 102),Z1232,Z1232⟩,⟨Z2046,(R Z6852 u94 94),Z2046,Z2046⟩,⟨Z3075,(R Z7656 u94 94),Z3075,Z3075⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4983 u90 90) u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1403,(R Z5780 u124 124),Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z7206 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3491,Z7762,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z5262,Z1001,Z1001⟩,⟨Z1615,Z6428,Z1615,Z1615⟩,⟨(R u113 Z2553 113),(R Z7459 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4624 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1159,(R Z5511 u90 90),Z1159,Z1159⟩,⟨Z1863,Z6781,Z1863,Z1863⟩,⟨(R u56 Z2844 56),Z7593,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5658,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u56 Z2065 56),Z6874,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7679,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z767,Z5007,Z767,Z767⟩,⟨Z1425,(R Z5823 u102 102),Z1425,Z1425⟩,⟨(R u107 Z2272 107),Z7255,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3555,(R Z7780 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1022,(R Z5300 u124 124),Z1022,Z1022⟩,⟨(R u16 Z1642 16),Z6476,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2612 113),Z7480,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z326,(R Z4738 u90 90),Z326,Z326⟩,⟨Z1181,(R Z5548 u124 124),Z1181,Z1181⟩,⟨Z1887,Z6800,Z1887,Z1887⟩,⟨(R u56 Z2860 56),Z7613,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4893 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1319,(R (R Z5701 u63 63) u127 127),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7098 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3333,(R Z7702 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z5031 u102 102),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1460 u90 90),(R Z5994 u94 94),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2326 109),Z7406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3614,(R Z7796 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,(R Z4204 u90 90),Z165,Z165⟩,⟨Z1038,(R Z5347 u90 90),Z1038,Z1038⟩,⟨Z1742,(R Z6574 u94 94),Z1742,Z1742⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7522 u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z346,Z4778,Z346,Z346⟩,⟨Z1197,(R (R (R Z5597 u63 63) u90 90) u127 127),Z1197,Z1197⟩,⟨Z2015,Z6823,Z2015,Z2015⟩,⟨(R Z2968 u62 62),Z7637,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z579,Z4942,Z579,Z579⟩,⟨Z1369,(R (R Z5742 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u43 Z2213 43),(R Z7144 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3412,(R Z7735 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z936,Z5202,Z936,Z936⟩,⟨Z1510,Z6296,Z1510,Z1510⟩,⟨(R (R Z2484 u80 80) u110 110),Z7424,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3675,Z7833,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R (R Z5244 u90 90) u124 124),Z989,Z989⟩,⟨Z1589,(R Z6368 u94 94),Z1589,Z1589⟩,⟨(R u49 Z2524 49),Z7447,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z190,Z4492,Z190,Z190⟩,⟨(R u22 Z1108 22),(R (R Z5389 u63 63) u127 127),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1837,Z6708,Z1837,Z1837⟩,⟨(R u56 Z2797 56),Z7572,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z385,(R Z4833 u90 90),Z385,Z385⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5633 u90 90),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2050,Z6857,Z2050,Z2050⟩,⟨Z3105,Z7660,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4988 u90 90) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,(R Z5791 u102 102),Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z7221,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3498,Z7767,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3828,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1005,(R Z5269 u102 102),Z1005,Z1005⟩,⟨(R Z1622 u127 127),Z6435,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2557 113),Z7464,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R Z4648 u63 63) u102 102) u127 127),(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1163,(R Z5515 u90 90),Z1163,Z1163⟩,⟨Z1873,Z6785,Z1873,Z1873⟩,⟨(R u56 Z2848 56),(R Z7598 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z479,Z4869,Z479,Z479⟩,⟨(R Z1306 u81 81),(R Z5669 u124 124),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2080,Z7069,Z2080,Z2080⟩,⟨(R u56 Z3282 56),Z7683,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R Z775 u80 80),Z5014,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1431,(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),Z1431,Z1431⟩,⟨(R Z2294 u124 124),(R Z7260 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3572,(R Z7784 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1026,(R (R (R Z5311 u63 63) u124 124) u127 127),Z1026,Z1026⟩,⟨Z1660,(R Z6500 u94 94),Z1660,Z1660⟩,⟨Z2628,Z7485,Z2628,Z2628⟩⟩,⟨⟨Z331,(R Z4743 u102 102),Z331,Z331⟩,⟨Z1185,(R (R (R Z5565 u63 63) u102 102) u127 127),Z1185,Z1185⟩,⟨(R u45 Z1892 45),Z6806,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2866 56),Z7619,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4921,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1323,Z5711,Z1323,Z1323⟩,⟨Z2176,Z7114,Z2176,Z2176⟩,⟨Z3351,Z7710,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5041 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1464 u124 124),Z6007,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2331 45),Z7412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3620,Z7807,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z173,(R Z4224 u102 102),Z173,Z173⟩,⟨(R u22 Z1044 22),Z5358,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1771,(R Z6582 u94 94),Z1771,Z1771⟩,⟨(R u49 Z2694 49),(R Z7532 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z350,(R Z4786 u90 90),Z350,Z350⟩,⟨Z1201,(R (R (R Z5607 u63 63) u90 90) u127 127),Z1201,Z1201⟩,⟨Z2021,Z6833,Z2021,Z2021⟩,⟨(R u126 Z2989 126),(R Z7643 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z594,(R Z4949 u124 124),Z594,Z594⟩,⟨Z1385,Z5755,Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z7162,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3433,(R Z7739 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z959,(R Z5222 u90 90),Z959,Z959⟩,⟨(R Z1516 u94 94),Z6304,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2495 49),Z7428,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3684,Z7837,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,Z7842,(R u1 Z8 1)⟩,⟨Z969,Z5230,Z969,Z969⟩,⟨(R u22 Z1530 22),(R Z6316 u94 94),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u113 Z2508 113),Z7433,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z4268,Z178,Z178⟩,⟨(R (R Z1090 u81 81) u86 86),(R (R Z5372 u63 63) u127 127),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1781,(R Z6596 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2718 113),(R Z7537 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,(R (R Z4798 u63 63) u127 127),Z359,Z359⟩,⟨(R u56 Z1211 56),(R Z5612 u90 90),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2029,Z6843,Z2029,Z2029⟩,⟨(R u107 Z3045 107),Z7648,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4971 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1391,(R Z5763 u102 102),Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z7192,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3464,Z7746,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R Z5250 u102 102),Z994,Z994⟩,⟨Z1601,Z6410,Z1601,Z1601⟩,⟨(R u49 Z2530 49),Z7452,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4585 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1151,Z5403,Z1151,Z1151⟩,⟨Z1851,Z6741,Z1851,Z1851⟩,⟨(R (R Z2835 u120 120) u127 127),Z7577,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4846 u124 124),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1255,(R (R (R Z5642 u63 63) u90 90) u127 127),Z1255,Z1255⟩,⟨(R u56 Z2057 56),Z6865,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u109 Z3151 109),Z7669,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4996,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1415,Z5802,Z1415,Z1415⟩,⟨(R u43 Z2248 43),Z7240,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3506,(R Z7773 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1014,(R Z5282 u124 124),Z1014,Z1014⟩,⟨(R u16 Z1628 16),Z6449,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2579 49),Z7470,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z315,(R (R Z4691 u63 63) u127 127),Z315,Z315⟩,⟨Z1168,Z5527,Z1168,Z1168⟩,⟨Z1880,Z6790,Z1880,Z1880⟩,⟨(R u56 Z2853 56),(R Z7603 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4878 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1312,(R Z5682 u102 102),Z1312,Z1312⟩,⟨(R (R Z2098 u102 102) u120 120),Z7077,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3317,Z7694,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z785 16),(R Z5021 u102 102),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1437,(R (R Z5856 u63 63) u127 127),Z1437,Z1437⟩,⟨(R u109 Z2319 109),Z7270,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3582,(R Z7789 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,⟨Z1031,(R (R Z5339 u63 63) u127 127),Z1031,Z1031⟩,⟨(R (R Z1675 u80 80) u94 94),Z6540,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2652,Z7502,Z2652,Z2652⟩⟩,⟨⟨Z336,Z4768,Z336,Z336⟩,⟨Z1190,(R (R (R Z5585 u63 63) u124 124) u127 127),Z1190,Z1190⟩,⟨Z1964,Z6813,Z1964,Z1964⟩,⟨(R u113 Z2934 113),Z7626,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4928,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1329,(R Z5725 u102 102),Z1329,Z1329⟩,⟨Z2201,Z7135,Z2201,Z2201⟩,⟨Z3359,Z7725,Z3359,Z3359⟩⟩,⟨⟨(R u22 Z901 22),(R (R Z5050 u63 63) u127 127),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1471,Z6120,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7417,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3639,Z7816,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R Z5236 u90 90),Z979,Z979⟩,⟨Z1575,Z6330,Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z7438,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,(R (R Z4420 u63 63) u127 127),Z183,Z183⟩,⟨(R u22 Z1096 22),Z5376,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1815 107),Z6620,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2726 113),Z7557,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,(R Z4823 u124 124),Z363,Z363⟩,⟨(R u56 Z1219 56),(R Z5620 u90 90),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2041,(R Z6849 u94 94),Z2041,Z2041⟩,⟨Z3070,(R Z7653 u94 94),Z3070,Z3070⟩⟩,⟨⟨(R Z616 u80 80),(R Z4979 u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1395,(R (R Z5773 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u107 Z2236 107),Z7199,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3473,Z7757,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R (R Z5257 u63 63) u127 127),Z998,Z998⟩,⟨Z1609,Z6420,Z1609,Z1609⟩,⟨(R u113 Z2550 113),(R Z7456 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4596,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1155,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1155,Z1155⟩,⟨Z1858,Z6758,Z1858,Z1858⟩,⟨(R u56 Z2841 56),(R Z7588 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4856 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,Z5653,Z1279,Z1279⟩,⟨(R u56 Z2061 56),Z6870,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z3195 126),Z7676,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 Z732 16),Z5003,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1420,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1420,Z1420⟩,⟨(R u43 Z2252 43),Z7247,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3521,(R Z7777 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R (R (R Z5291 u63 63) u102 102) u127 127),Z1019,Z1019⟩,⟨(R u16 Z1637 16),Z6470,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2603 113),Z7477,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z323,(R (R (R Z4728 u63 63) u124 124) u127 127),Z323,Z323⟩,⟨Z1178,(R Z5539 u124 124),Z1178,Z1178⟩,⟨Z1884,Z6795,Z1884,Z1884⟩,⟨(R u56 Z2857 56),Z7608,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4888 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1316,Z5693,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7089,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3324,(R Z7699 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z5028 u63 63) u127 127),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1445,Z5972,Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z7401,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3610,(R Z7793 u94 94),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4048 u63 63) u127 127),Z162,Z162⟩,⟨Z1035,(R (R Z5344 u90 90) u102 102),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6560,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7508,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z343,Z4774,Z343,Z343⟩,⟨Z1194,(R Z5592 u90 90),Z1194,Z1194⟩,⟨(R Z1969 u6 6),Z6819,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2956,Z7633,Z2956,Z2956⟩⟩,⟨⟨Z565,(R Z4934 u124 124),Z565,Z565⟩,⟨Z1362,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1362,Z1362⟩,⟨(R Z2206 u110 110),(R Z7140 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3386,Z7732,Z3386,Z3386⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z5199,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1503,Z6140,Z1503,Z1503⟩,⟨Z2456,Z7421,Z2456,Z2456⟩,⟨Z3656,Z7823,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u81 81),(R Z5240 u90 90),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1583,Z6344,Z1583,Z1583⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7443,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z187,(R Z4452 u90 90),Z187,Z187⟩,⟨(R u22 Z1102 22),(R Z5382 u102 102),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u107 Z1828 107),Z6685,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2787,(R Z7569 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z380 70),(R Z4828 u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1233,(R (R Z5627 u90 90) u102 102),Z1233,Z1233⟩,⟨Z2047,(R Z6853 u94 94),Z2047,Z2047⟩,⟨Z3076,(R Z7657 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4984 u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,(R (R Z5782 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u107 Z2240 107),Z7215,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3493,Z7763,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z5263,Z1002,Z1002⟩,⟨Z1619,Z6430,Z1619,Z1619⟩,⟨(R u113 Z2554 113),(R Z7460 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4628 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,(R Z5512 u90 90),Z1160,Z1160⟩,⟨Z1866,Z6782,Z1866,Z1866⟩,⟨(R u56 Z2845 56),Z7595,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4865 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5662 u63 63) u127 127),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u56 Z2066 56),Z6875,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7680,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z772 u80 80),(R Z5009 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1426,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1426,Z1426⟩,⟨(R u107 Z2273 107),(R Z7257 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3557,(R Z7781 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,(R (R Z5302 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1647,Z6477,Z1647,Z1647⟩,⟨(R u113 Z2614 113),Z7482,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z4740,Z328,Z328⟩,⟨Z1182,(R (R Z5550 u63 63) u127 127),Z1182,Z1182⟩,⟨Z1888,Z6801,Z1888,Z1888⟩,⟨(R u56 Z2861 56),Z7614,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4895 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1320,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7103,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3335,(R Z7703 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (R Z5033 u102 102) u124 124),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5996 u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2327 109),Z7407,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3616,Z7797,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z166,Z4208,Z166,Z166⟩,⟨Z1039,(R (R Z5349 u90 90) u124 124),Z1039,Z1039⟩,⟨Z1754,(R Z6576 u94 94),Z1754,Z1754⟩,⟨(R (R Z2680 u120 120) u124 124),Z7526,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z347,Z4779,Z347,Z347⟩,⟨Z1198,(R Z5599 u90 90),Z1198,Z1198⟩,⟨Z2017,Z6824,Z2017,Z2017⟩,⟨(R Z2971 u62 62),Z7639,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z582 16),Z4943,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1371,(R Z5744 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2222 43),Z7152,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3417,(R Z7736 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z941,Z5203,Z941,Z941⟩,⟨(R Z1513 u94 94),Z6298,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7425 u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R (R (R Z5246 u63 63) u90 90) u127 127),Z990,Z990⟩,⟨Z1593,Z6384,Z1593,Z1593⟩,⟨(R u49 Z2525 49),Z7448,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z191,Z4536,Z191,Z191⟩,⟨(R u22 Z1110 22),(R Z5392 u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1840,Z6733,Z1840,Z1840⟩,⟨(R Z2813 u63 63),Z7573,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z386,(R (R Z4835 u90 90) u124 124),Z386,Z386⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R Z5635 u90 90) u124 124),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2051,Z6858,Z2051,Z2051⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7662,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4990 u63 63) u90 90) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,(R (R Z5793 u102 102) u124 124),Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z7224,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3500,(R Z7769 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,Z5272,Z1006,Z1006⟩,⟨(R Z1623 u127 127),Z6438,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u113 Z2558 113),Z7466,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z4656,Z300,Z300⟩,⟨Z1164,(R Z5516 u90 90),Z1164,Z1164⟩,⟨Z1875,Z6786,Z1875,Z1875⟩,⟨(R u56 Z2849 56),(R Z7599 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z480 u14 14),Z4871,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1308,(R (R Z5671 u63 63) u127 127),Z1308,Z1308⟩,⟨Z2082,Z7070,Z2082,Z2082⟩,⟨Z3283,Z7684,Z3283,Z3283⟩⟩,⟨⟨Z776,Z5015,Z776,Z776⟩,⟨Z1432,(R (R Z5842 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u45 Z2297 45),(R Z7261 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3574,(R Z7785 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,(R Z5327 u90 90),Z1027,Z1027⟩,⟨Z1669,Z6528,Z1669,Z1669⟩,⟨(R u56 Z2645 56),Z7488,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z332,Z4745,Z332,Z332⟩,⟨Z1186,(R (R Z5571 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u109 Z1930 109),(R Z6809 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2893,Z7620,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z547 107),Z4923,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1324,(R (R Z5716 u63 63) u127 127),Z1324,Z1324⟩,⟨Z2177,Z7122,Z2177,Z2177⟩,⟨Z3352,Z7711,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6008,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),Z7413,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3632,Z7808,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z174,Z4236,Z174,Z174⟩,⟨Z1068,(R (R Z5362 u63 63) u127 127),Z1068,Z1068⟩,⟨Z1772,(R Z6584 u94 94),Z1772,Z1772⟩,⟨(R u113 Z2708 113),(R Z7533 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z351,Z4789,Z351,Z351⟩,⟨(R u22 Z1203 22),(R Z5608 u90 90),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2023,Z6834,Z2023,Z2023⟩,⟨(R (R Z2996 u90 90) u124 124),Z7644,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z599,(R (R Z4951 u63 63) u127 127),Z599,Z599⟩,⟨Z1387,(R Z5758 u124 124),Z1387,Z1387⟩,⟨(R u107 Z2227 107),Z7165,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3436,(R Z7740 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z960,Z5223,Z960,Z960⟩,⟨(R Z1517 u94 94),Z6306,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2499 49),Z7429,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3686,Z7838,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z7843,(R u1 Z16 1)⟩,⟨Z970,(R Z5232 u124 124),Z970,Z970⟩,⟨Z1572,Z6318,Z1572,Z1572⟩,⟨(R u113 Z2509 113),Z7434,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z4272,Z179,Z179⟩,⟨(R (R Z1091 u81 81) u86 86),Z5373,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R Z1782 u102 102),(R Z6598 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2719 113),(R Z7538 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,(R Z4813 u90 90),Z360,Z360⟩,⟨(R u56 (R u22 Z1214 22) 56),(R (R Z5614 u90 90) u124 124),(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2032,Z6844,Z2032,Z2032⟩,⟨(R (R Z3047 u124 124) u127 127),Z7650,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4974,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1392,(R (R Z5765 u102 102) u124 124),Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z7193 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3465,Z7753,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,Z5252,Z995,Z995⟩,⟨Z1603,(R Z6414 u94 94),Z1603,Z1603⟩,⟨(R u49 Z2531 49),(R Z7453 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4587 u63 63) u127 127),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1152,(R (R Z5407 u63 63) u127 127),Z1152,Z1152⟩,⟨Z1852,Z6742,Z1852,Z1852⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z7579 u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z398,(R (R Z4848 u63 63) u127 127),Z398,Z398⟩,⟨Z1260,(R (R Z5644 u90 90) u124 124),Z1260,Z1260⟩,⟨Z2058,Z6866,Z2058,Z2058⟩,⟨(R u126 Z3185 126),Z7673,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4997,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1416,(R (R Z5806 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u43 Z2249 43),Z7242,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3512,(R Z7774 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,(R (R Z5284 u63 63) u127 127),Z1016,Z1016⟩,⟨(R u16 Z1631 16),Z6456,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2588 49),Z7474,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z318,(R (R Z4692 u63 63) u127 127),Z318,Z318⟩,⟨Z1175,(R (R Z5531 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1881,Z6791,Z1881,Z1881⟩,⟨(R u56 Z2854 56),(R Z7604 u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4880 u102 102) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1313,(R (R Z5684 u102 102) u124 124),Z1313,Z1313⟩,⟨(R (R Z2099 u102 102) u120 120),Z7078,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨Z3318,Z7695,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z786 16),Z5023,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1438,(R (R (R Z5861 u63 63) u124 124) u127 127),Z1438,Z1438⟩,⟨(R u109 Z2320 109),Z7286,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3585,(R Z7790 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,⟨Z1032,(R Z5340 u90 90),Z1032,Z1032⟩,⟨(R (R Z1677 u80 80) u94 94),Z6546,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2664,(R Z7503 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z340,Z4770,Z340,Z340⟩,⟨Z1191,(R Z5587 u90 90),Z1191,Z1191⟩,⟨(R Z1965 u6 6),Z6814,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2937 113),Z7627,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4929 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1330,(R Z5726 u102 102),Z1330,Z1330⟩,⟨(R Z2202 u110 110),(R Z7137 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3382,Z7726,Z3382,Z3382⟩⟩,⟨⟨Z907,(R (R (R Z5055 u63 63) u124 124) u127 127),Z907,Z907⟩,⟨Z1475,Z6132,Z1475,Z1475⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7418,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3641,Z7817,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5237 u90 90),Z980,Z980⟩,⟨Z1577,Z6332,Z1577,Z1577⟩,⟨(R u113 Z2515 113),Z7440,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,(R Z4424 u90 90),Z184,Z184⟩,⟨(R u22 Z1097 22),Z5377,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u107 Z1818 107),Z6656,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2734,Z7558,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4825 u63 63) u127 127),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1220 56),(R (R Z5622 u90 90) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2043,(R Z6850 u94 94),Z2043,Z2043⟩,⟨Z3073,(R Z7654 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z617 u80 80),(R Z4981 u90 90),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1397,(R Z5776 u124 124),Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z7200,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3488,Z7758,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3799,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z5258,Z999,Z999⟩,⟨Z1610,Z6422,Z1610,Z1610⟩,⟨(R u113 Z2551 113),(R Z7457 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4604,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1156,(R Z5509 u90 90),Z1156,Z1156⟩,⟨Z1859,Z6779,Z1859,Z1859⟩,⟨(R u56 Z2842 56),Z7589,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z429,(R (R Z4858 u63 63) u127 127),Z429,Z429⟩,⟨Z1280,(R Z5655 u102 102),Z1280,Z1280⟩,⟨Z2062,Z6871,Z2062,Z2062⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7677,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z750,(R Z5004 u102 102),Z750,Z750⟩,⟨Z1422,(R Z5818 u102 102),Z1422,Z1422⟩,⟨(R u107 Z2269 107),(R Z7248 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3522,(R Z7778 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,(R (R Z5297 u63 63) u127 127),Z1020,Z1020⟩,⟨(R u16 Z1639 16),Z6472,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2604 113),Z7478,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z324,Z4734,Z324,Z324⟩,⟨Z1179,(R (R Z5541 u63 63) u127 127),Z1179,Z1179⟩,⟨Z1885,Z6796,Z1885,Z1885⟩,⟨(R u56 Z2858 56),Z7611,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z509 u90 90),Z4889,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1317,(R (R Z5697 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7091,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3325,(R Z7700 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z796 16),(R Z5029 u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u109 Z2324 109),(R Z7402 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3611,(R Z7794 u94 94),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z163,Z4104,Z163,Z163⟩,⟨Z1036,(R Z5345 u90 90),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6568,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2677 u120 120),(R Z7513 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z344,(R Z4776 u102 102),Z344,Z344⟩,⟨Z1195,(R Z5593 u90 90),Z1195,Z1195⟩,⟨Z1996,(R Z6820 u94 94),Z1996,Z1996⟩,⟨Z2961,(R Z7634 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4936 u63 63) u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1365,Z5738,Z1365,Z1365⟩,⟨(R u43 Z2211 43),(R Z7141 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3388,(R Z7733 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z5200 u102 102),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1506,Z6160,Z1506,Z1506⟩,⟨Z2478,Z7422,Z2478,Z2478⟩,⟨Z3671,Z7826,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z986 u81 81),(R Z5241 u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1584,Z6350,Z1584,Z1584⟩,⟨Z2522,(R Z7444 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z188,(R (R Z4460 u90 90) u124 124),Z188,Z188⟩,⟨(R u22 Z1104 22),Z5384,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u107 Z1830 107),Z6686,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2790 56),Z7570,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z4830 u90 90) u102 102),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1235,(R (R (R Z5629 u90 90) u102 102) u124 124),Z1235,Z1235⟩,⟨Z2048,(R Z6854 u94 94),Z2048,Z2048⟩,⟨Z3077,(R Z7658 u94 94),Z3077,Z3077⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4985 u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1407,Z1407⟩,⟨(R u107 Z2241 107),Z7217,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3495,Z7764,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3826,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,(R Z5265 u124 124),Z1003,Z1003⟩,⟨(R Z1620 u127 127),Z6433,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2555 113),Z7462,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4632 u102 102),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1161,(R (R Z5513 u90 90) u102 102),Z1161,Z1161⟩,⟨Z1869,Z6783,Z1869,Z1869⟩,⟨(R u56 Z2846 56),Z7596,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,(R (R Z4867 u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5664 u102 102),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u56 Z2068 56),Z6877,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3264,Z7681,Z3264,Z3264⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5011 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1428,(R (R Z5829 u102 102) u124 124),Z1428,Z1428⟩,⟨(R u107 Z2275 107),(R Z7258 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3559,(R Z7782 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,(R Z5304 u124 124),Z1024,Z1024⟩,⟨Z1656,Z6478,Z1656,Z1656⟩,⟨(R u113 Z2616 113),Z7483,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z4741,Z329,Z329⟩,⟨Z1183,(R (R Z5558 u63 63) u127 127),Z1183,Z1183⟩,⟨Z1889,Z6802,Z1889,Z1889⟩,⟨(R u56 Z2864 56),Z7617,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4897 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1321,Z5708,Z1321,Z1321⟩,⟨Z2155,(R Z7109 u94 94),Z2155,Z2155⟩,⟨Z3337,(R Z7704 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R (R Z5035 u63 63) u102 102) u127 127),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6005,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7408,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3617,Z7803,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z167,Z4212,Z167,Z167⟩,⟨Z1040,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1040,Z1040⟩,⟨Z1755,(R Z6578 u94 94),Z1755,Z1755⟩,⟨Z2681,Z7527,Z2681,Z2681⟩⟩,⟨⟨Z348,(R Z4781 u124 124),Z348,Z348⟩,⟨Z1199,(R Z5601 u90 90),Z1199,Z1199⟩,⟨Z2018,Z6825,Z2018,Z2018⟩,⟨(R Z2972 u62 62),Z7641,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z589,(R Z4944 u102 102),Z589,Z589⟩,⟨Z1382,(R (R Z5746 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u43 Z2223 43),Z7158,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3418,(R Z7737 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z957,(R Z5205 u124 124),Z957,Z957⟩,⟨(R Z1514 u94 94),Z6300,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2486 u80 80),Z7426,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3680,Z7835,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3762,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z991,Z5247,Z991,Z991⟩,⟨(R Z1597 u63 63),Z6402,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u49 Z2526 49),Z7449,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z192,(R Z4544 u124 124),Z192,Z192⟩,⟨(R u22 Z1113 22),(R (R (R Z5396 u63 63) u102 102) u127 127),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1841,Z6735,Z1841,Z1841⟩,⟨Z2829,Z7574,Z2829,Z2829⟩⟩,⟨⟨Z389,(R (R (R Z4837 u63 63) u90 90) u127 127),Z389,Z389⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R (R Z5637 u63 63) u90 90) u127 127),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u56 Z2052 56),Z6860,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7663,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4991,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1411,(R (R (R Z5795 u63 63) u102 102) u127 127),Z1411,Z1411⟩,⟨(R u43 Z2245 43),(R Z7229 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3501,(R Z7770 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R Z5274 u124 124),Z1007,Z1007⟩,⟨(R Z1624 u127 127),Z6440,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2574,Z7467,Z2574,Z2574⟩⟩,⟨⟨Z308,(R (R Z4672 u63 63) u127 127),Z308,Z308⟩,⟨Z1165,(R (R (R Z5520 u63 63) u90 90) u127 127),Z1165,Z1165⟩,⟨Z1876,Z6787,Z1876,Z1876⟩,⟨(R u56 Z2850 56),(R Z7600 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4873 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1309,(R Z5672 u102 102),Z1309,Z1309⟩,⟨Z2084,Z7072,Z2084,Z2084⟩,⟨(R u56 Z3284 56),(R Z7688 u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u16 Z782 16),Z5016,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1433,(R (R Z5846 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u45 Z2299 45),(R Z7262 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3578,(R Z7786 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨Z1028,Z5330,Z1028,Z1028⟩,⟨(R (R Z1672 u80 80) u94 94),Z6529,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u56 Z2646 56),Z7489,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z333,Z4746,Z333,Z333⟩,⟨Z1187,(R (R Z5576 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u109 Z1931 109),Z6810,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2902 49),Z7621,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4924 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1325,Z5719,Z1325,Z1325⟩,⟨Z2178,Z7126,Z2178,Z2178⟩,⟨Z3353,Z7715,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5044 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,Z6012,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7414 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3633,Z7810,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,(R Z4244 u124 124),Z175,Z175⟩,⟨Z1082,Z5364,Z1082,Z1082⟩,⟨(R Z1778 u102 102),(R Z6586 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2712 113),(R Z7534 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z4790,Z352,Z352⟩,⟨(R u56 (R u22 Z1205 22) 56),(R (R Z5609 u90 90) u102 102),(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2025,Z6837,Z2025,Z2025⟩,⟨(R u43 Z3002 43),Z7645,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z605,(R Z4966 u90 90),Z605,Z605⟩,⟨Z1388,(R (R Z5760 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z7189,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3437,Z7742,Z3437,Z3437⟩⟩,⟨⟨Z962,Z5224,Z962,Z962⟩,⟨Z1520,Z6308,Z1520,Z1520⟩,⟨(R u49 Z2505 49),Z7430,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3688,Z7839,Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29952 ok29952)
