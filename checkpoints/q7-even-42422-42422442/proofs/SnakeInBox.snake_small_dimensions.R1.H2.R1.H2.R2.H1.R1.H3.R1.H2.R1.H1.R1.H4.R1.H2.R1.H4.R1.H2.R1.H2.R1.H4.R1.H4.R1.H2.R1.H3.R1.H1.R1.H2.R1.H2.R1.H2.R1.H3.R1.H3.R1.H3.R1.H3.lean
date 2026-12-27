import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s30876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262785265742) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 1117002670293975084) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 950362887279837232) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 9002803822876323872788) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885804043) (lf 139650862964862) (lf 2885804043) (lf 2885804043)) (node (lf 7852236837) (lf 1144037459110920238) (lf 7852236837) (lf 7852236837)) (node (lf 1728663) (lf 6936615357632695353352) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 8707709970787567370278) (lf 16712130803) (lf 16712130803))) (node (node (lf 1543675913) (lf 123157516910622) (lf 1543675913) (lf 1543675913)) (node (lf 12953559217) (lf 9371900854828492554298) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 8781289767206029213708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473689) (lf 8781496953679609561138) (lf 3473689) (lf 3473689))) (node (node (lf 1035927981061849222) (lf 109964049055816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 1117024663211212884) (lf 13893214411) (lf 13893214411)) (node (lf 1621357445551784008) (lf 6272631653468280750094) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3539297))) (node (node (node (lf 1335443) (lf 113260637044782) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 1144050656337707052) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573321) (lf 1098994319501459506) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 129752305074196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472331) (lf 136353267605582) (lf 13758472331) (lf 13758472331)) (node (lf 33539064487979) (lf 131954281726064) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 90169080578056) (lf 15101272265) (lf 15101272265)) (node (lf 136905574121688) (lf 7010609518202224869418) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12684845205) (lf 139650862661662) (lf 12684845205) (lf 12684845205)) (node (lf 125908377215173) (lf 136353133625420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 8781587031169715273788) (lf 3227943) (lf 3227943))) (node (node (lf 1044931881915941000) (lf 1144027566325088334) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827939109294114947140) (lf 14161084424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 8560054940210190172174) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 16644595894) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 1008908577555300398) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 14161576004) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 6936777502612443775012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1006739465) (lf 123156577386526) (lf 1006739465) (lf 1006739465)) (node (lf 102816351084699) (lf 136353670414420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 8781442887394336833544) (lf 1827019) (lf 1827019)) (node (lf 14020074998952721350716) (lf 127554758180906) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 86441664369572064459407374) (lf 136353669611550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503777927) (lf 8265060189303468556360) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 6936768482219049484300) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 129755123646526) (lf 3293509) (lf 3293509))) (node (node (lf 26941055131661) (lf 136350984945708) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629957) (lf 14966423564) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8781505941087655018510) (lf 16040943787) (lf 16040943787)) (lf 3506557))) (node (node (node (lf 11208417415) (lf 1144021520219095098) (lf 11208417415) (lf 11208417415)) (node (lf 417829) (lf 1144024264971190318) (lf 417829) (lf 417829)) (node (lf 974937) (lf 6272523563778688778248) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 9002947946860493013028) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 12214190110) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 7822320309438543102010) (lf 1564735) (lf 1564735)) (node (lf 761933) (lf 8707745983091911983112) (lf 761933) (lf 761933)) (node (lf 3195139) (lf 7674728336952530599984) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284316102818) (lf 1080958479844114476) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912455598217) (lf 1117009269511323724) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 8781496932788888633356) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 130857453863016) (lf 3424597) (lf 3424597))) (node (node (lf 59926403915789) (lf 8264979109117012951084) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 1004399484933111844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 6567779561946705330196) (lf 132507057627309) (lf 132507057627309)) (lf 112163272884254)))) (node (node (node (node (lf 1106053) (lf 837764099630121004) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486540) (lf 1117004869317263404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223439) (lf 1004417077924724784) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 9002812830075578630164) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624254603) (lf 1008916280780783688) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841239) (lf 105565600006202) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 8707502788712033533960) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 8707908129171172032550) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 105565598990366) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1117024661466382394) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 6493920523659648335884) (lf 15101305041) (lf 15101305041)) (node (lf 3408159) (lf 114361155321906) (lf 3408159) (lf 3408159))) (node (node (lf 97318121824393) (lf 131954281611376) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893197963) (lf 9372026976508780085344) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915945) (lf 8560027918612425900046) (lf 136904835915945) (lf 136904835915945)) (lf 3178857))) (node (node (node (lf 872488965) (lf 131954482479150) (lf 872488965) (lf 872488965)) (node (lf 34637770711055) (lf 112162400469038) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579145) (lf 1044951124644003900) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 7010528450110397169700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758734477) (lf 136354475827296) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558541550665754) (lf 927851486615552072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 6567806576947399835656) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 8707709972986590625834) (lf 8523833403) (lf 8523833403))) (node (node (lf 1810581) (lf 927853678659469342) (lf 1810581) (lf 1810581)) (node (lf 8412670172896167502018) (lf 1080977173152399438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 7674593209172499939340) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 8781695117560772362300) (lf 3244331) (lf 3244331))) (node (node (lf 90068884478223274941366282) (lf 1144037461929738336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 950349690724188172) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579047833768) (lf 7010555459613533536270) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 107215270133818) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 109964048269358) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762089264516544363790356) (lf 1062977070374420584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 97867541135396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435940873) (lf 94561087356958) (lf 5435940873) (lf 5435940873)) (node (lf 9224227824150620029082) (lf 1144037462869262432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056403) (lf 8707664918298619166728) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 7231925414389403238448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 1144037459110920222) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 9371873840927309676616) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8560081960708442816524) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 9003056050843736145988) (lf 3424585) (lf 3424585))) (node (node (lf 59926403964965) (lf 900819992575541292) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 14161133582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 8560226076996030562318) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 73735) (lf 112163273834572) (lf 73735) (lf 73735)) (node (lf 4094058517) (lf 136353132675118) (lf 4094058517) (lf 4094058517)) (node (lf 778263) (lf 7010393326728413020168) (lf 778263) (lf 778263)) (node (lf 958549) (lf 127554355527716) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 112155286683678) (lf 1220629) (lf 1220629)) (node (lf 69823216607263) (lf 9371846811632964010042) (lf 69823216607263) (lf 69823216607263)) (node (lf 14832804045) (lf 8781695088973470040072) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8707800048277673082928) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 12886278190) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 1144050658485190732) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 8707745985290935238668) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 134156391448686) (lf 3424599) (lf 3424599))) (node (node (lf 97318390292621) (lf 900825490133680172) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 1062972118612672548) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855504637150434525356) (lf 90169885884436) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 123158389325854)))) (node (node (node (node (lf 1597573) (lf 12215148590) (lf 1597573) (lf 1597573)) (node (lf 26941189349391) (lf 8265096202707324796972) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223437) (lf 1062972119417978928) (lf 6510223437) (lf 6510223437)) (node (lf 1080995317913796814) (lf 103364025614356) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476885643) (lf 927853686511222860) (lf 11476885643) (lf 11476885643)) (node (lf 855784546461073558) (lf 1008908583326974010) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 6493920521460625080328) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 7674638261661448142890) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 136351924568094) (lf 1269907) (lf 1269907)) (node (lf 46734412161093) (lf 927851487286640712) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 81373255860236) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 8707718990081450033212) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289445) (lf 954873083440300104) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388921925) (lf 1004384089891045384) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 6494001589552452780046) (lf 132506789388457) (lf 132506789388457)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 102266796531770) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 131953610063918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080978823360118984) (lf 1098994320172548156) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488510795824) (lf 93469494558756) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301854223) (lf 139654621323390) (lf 5301854223) (lf 5301854223)) (node (lf 103916399648923) (lf 1008918478931624012) (lf 103916399648923) (lf 103916399648923)) (node (lf 614427) (lf 93467615510536) (lf 614427) (lf 614427)) (node (lf 16846315707) (lf 8707718980185845383210) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684796045) (lf 136353132675102) (lf 12684796045) (lf 12684796045)) (node (lf 8412670172895966150788) (lf 136353670496340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 6936741460621285212172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 130854501072956) (lf 3359035) (lf 3359035))) (node (node (lf 837764100167843978) (lf 100067101229100) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 950357387305697292) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 8707655914397899292686) (lf 7449960491) (lf 7449960491)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 927843788759089210) (lf 2617368583) (lf 2617368583)) (node (lf 133602945163411) (lf 123158187999278) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311307415701) (lf 1099008065611399276) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919390896) (lf 8707709969688055742500) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219405) (lf 900814488306286622) (lf 5436219405) (lf 5436219405)) (node (lf 499771) (lf 900825491073204282) (lf 499771) (lf 499771)) (node (lf 2056347) (lf 7674692286165279014920) (lf 2056347) (lf 2056347)) (node (lf 140204578824383) (lf 97868346441776) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 94569274654764) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 1117015866312753224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 96766418878476) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 8781695128555888640080) (lf 3490125) (lf 3490125))) (node (node (lf 33538393350181) (lf 1008906383632629804) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 1004410478975811604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 8707908115977032499214) (lf 62129722466349) (lf 62129722466349)) (lf 107213926793246))) (node (node (node (lf 92368171745412) (lf 123158188548192) (lf 92368171745412) (lf 92368171745412)) (node (lf 7852154901) (lf 136353266909230) (lf 7852154901) (lf 7852154901)) (node (lf 103367511432038938879508502) (lf 8781280757807751200776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136355885498596) (lf 130852890460196) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14295408787) (lf 16643375134) (lf 14295408787) (lf 14295408787)) (node (lf 140200551866551) (lf 1117004870256787514) (lf 140200551866551) (lf 140200551866551)) (node (lf 778319) (lf 6051171644292049518604) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 8781695110963702595632) (lf 3326221) (lf 3326221))) (node (node (lf 1324114368157466630) (lf 123156577386542) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7969930299079227113608) (lf 1117015866715406414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8781587004781436207116) (lf 15503777959) (lf 15503777959)) (lf 3539291)) (node (node (lf 130303739125925) (lf 1008911881190768684) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 1062965521677123622) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 7231889370199221420052) (lf 1957999) (lf 1957999)) (lf 131954482479134)))) (node (node (node (node (lf 1597575) (lf 12886237230) (lf 1597575) (lf 1597575)) (node (lf 61027123601455) (lf 8855446056262632734764) (lf 61027123601455) (lf 61027123601455)) (node (lf 7584096337) (lf 14966718512) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 9002893894868871446548) (lf 1974385) (lf 1974385))) (node (node (lf 5167489035) (lf 136353133649996) (lf 5167489035) (lf 5167489035)) (node (lf 1107989974220062870) (lf 109964049170504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729161) (lf 6493992579054663139336) (lf 729161) (lf 729161)) (node (lf 136905708437736) (lf 9002803834970951778346) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12550627467) (lf 113262583201822) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 1144024269400817736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 6936714439023520940044) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 8560172059089269456956) (lf 3309861) (lf 3309861))) (node (node (lf 1044931881915957412) (lf 1080976072030158924) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928820162629) (lf 950362884595482632) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 8707610878401625505806) (lf 136905372803273) (lf 136905372803273)) (lf 3309933))) (node (node (node (lf 10000343173) (lf 123157516910627) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 900822184887795758) (lf 7583703085) (lf 7583703085)) (node (lf 696403) (lf 14966816828) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 8560081973902582349860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113259295359110) (lf 12886278174) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015911276699) (lf 1008919578443251790) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810643) (lf 7231916385199915925512) (lf 1810643) (lf 1810643)) (node (lf 1711434936395595868) (lf 8560226092389193351210) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10551960965571011592206) (lf 136353266909214) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 136355549544560) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 8781415867995595816972) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 107764890763326) (lf 3547567) (lf 3547567))) (node (node (lf 1053944578863022218) (lf 927836086473179180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724033677) (lf 1062965519932293132) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 7010609502809062080526) (lf 15906726091) (lf 15906726091)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1080971125435793466) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177395601554) (lf 927851479636181038) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 16376291444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 8707718976887310499876) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023082331226120) (lf 1008900880973791262) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12953559227) (lf 1080969476168351802) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 103363220307976) (lf 6510321741) (lf 6510321741)) (node (lf 1148555359906676926) (lf 8707709976285125509168) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10773348923200854310916) (lf 900814494748966956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035271) (lf 1144050658216755272) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 97865930522636) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 130855843250256) (lf 3490127) (lf 3490127))) (node (node (lf 59927477755949) (lf 7379535393577343860780) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465414) (lf 14161182740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 129751902421006) (lf 132507057873069) (lf 132507057873069)) (lf 107214866432030))) (node (node (node (lf 109962438189188) (lf 131954281152579) (lf 109962438189188) (lf 109962438189188)) (node (lf 303125) (lf 136353669611566) (lf 303125) (lf 303125)) (node (lf 2023641) (lf 6124958618387998687240) (lf 2023641) (lf 2023641)) (node (lf 136355885383892) (lf 8707655927592038826022) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 253975) (lf 109963377180702) (lf 253975) (lf 253975)) (node (lf 139650863194294) (lf 1117005969768431674) (lf 139650863194294) (lf 139650863194294)) (node (lf 1827023) (lf 7010402336126691033100) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 129754184122416) (lf 3522833) (lf 3522833))) (node (node (lf 127005875298439) (lf 123157517500512) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 1144050658619408462) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960349040712) (lf 9003074034455920082956) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440993)) (node (node (lf 97318390243469) (lf 7600959372857044434988) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 1004406082405629994) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324271) (lf 6567833605142233874452) (lf 69826438324271) (lf 69826438324271)) (lf 107213927809068))))) (node (node (node (node (node (lf 90117) (lf 123158389915744) (lf 90117) (lf 90117)) (node (lf 6936768500368374268044) (lf 9371846803936382615596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 1004406082808283184) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 96766955749396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722763) (lf 139651064529022) (lf 9597722763) (lf 9597722763)) (node (lf 7852236821) (lf 136355548889134) (lf 7852236821) (lf 7852236821)) (node (lf 1827015) (lf 7010402333927667777544) (lf 1827015) (lf 1827015)) (node (lf 17114800375) (lf 8781496947082539794470) (lf 17114800375) (lf 17114800375))) (node (node (lf 188425) (lf 131953610063902) (lf 188425) (lf 188425)) (node (lf 106115624304816) (lf 8855446063959214129210) (lf 106115624304816) (lf 106115624304816)) (node (lf 1585320401457348696) (lf 78074720927756) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490073) (lf 9002857882564526833714) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824421) (lf 112163072311372) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 6493992582353198022670) (lf 136905372803303) (lf 136905372803303)) (lf 3162467))) (node (node (node (lf 1597587) (lf 113262784528430) (lf 1597587) (lf 1597587)) (node (lf 34637770743823) (lf 102266795671598) (lf 34637770743823) (lf 34637770743823)) (node (lf 132505178595529) (lf 950367286131720252) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 134150351650836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835723) (lf 136353267867726) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638576115755) (lf 16644571318) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 6272640657369000624136) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 7231970447087142141994) (lf 2056315) (lf 2056315))) (node (node (lf 12684845197) (lf 1008916274136809502) (lf 12684845197) (lf 12684845197)) (node (lf 117111478853765) (lf 1144026468424073292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 90169349013516) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 9002947960054632546364) (lf 3326247) (lf 3326247))) (node (node (lf 32438747504683) (lf 1144030864859971668) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827885064449117683724) (lf 14966390792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 8707628892800135020558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473))) (node (node (node (lf 13221601413) (lf 139650191876222) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607913) (lf 1080966172666970158) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 14966882372) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 8707664933691781955620) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288457229) (lf 131952670539806) (lf 3288457229) (lf 3288457229)) (node (lf 138001260109995) (lf 1144030865799495764) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 96766150443016) (lf 2056415) (lf 2056415)) (node (lf 1711431637323710524) (lf 9003074050948594499626) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1843393) (lf 1144030862041055262) (lf 1843393) (lf 1843393)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 7010555458514021908492) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 130854635290686) (lf 3342661) (lf 3342661))) (node (node (lf 59926672416811) (lf 1144008871808188460) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 950356287928270862) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 104463134605326) (lf 16846250155) (lf 16846250155)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 109964049014856) (lf 13356032135) (lf 13356032135)) (node (lf 417813) (lf 927853678659469358) (lf 417813) (lf 417813)) (node (lf 729111) (lf 6493884492663606050824) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 114360215797796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 102258474074142) (lf 12013723795) (lf 12013723795)) (node (lf 34638576082975) (lf 8265042167208377647162) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305045) (lf 107761266884616) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 8560172052492199690288) (lf 3252619) (lf 3252619))) (node (node (lf 8412490009117514285188) (lf 136350985945132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 9371900864724097204300) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 103363488743436) (lf 16577798375) (lf 16577798375)) (node (lf 3473749) (lf 134155988795496) (lf 3473749) (lf 3473749))) (node (node (lf 59927477723149) (lf 8855274919476792344620) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858300615) (lf 950362886474530852) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307497500845) (lf 6936714443421567451156) (lf 130307497500845) (lf 130307497500845)) (lf 113262784528414)))) (node (node (node (node (lf 1138821) (lf 878304193461829676) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 9371864818334892130348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965263) (lf 1044951123838697520) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 97866467393556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403045515) (lf 1080973872671359048) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322675) (lf 900822192269885498) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 8781289765007005958152) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 8781713119864653971494) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595987) (lf 918836583665713182) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 9372026955618059157562) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 7231790286609372577804) (lf 15101272273) (lf 15101272273)) (node (lf 3440927) (lf 9003074055346641010738) (lf 3440927) (lf 3440927))) (node (node (lf 128104984289447) (lf 16644571304) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772246155) (lf 1144050659827368032) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 8707601871202370748430) (lf 128108608430249) (lf 128108608430249)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 16644595758) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 113261912113198) (lf 61027123585063) (lf 61027123585063)) (node (lf 132506252353741) (lf 1062965523153518652) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 7674611236765148987428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918828891447050372) (lf 1144037463741677664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558541550600218) (lf 1008916279908368456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 6936741458422261956616) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 8781496949281563050026) (lf 17114816755) (lf 17114816755))) (node (node (lf 1548429) (lf 954875276826345502) (lf 1548429) (lf 1548429)) (node (lf 7822338331541218279556) (lf 136353267843150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 8560036924712169029644) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 127555966140476) (lf 3326251) (lf 3326251))) (node (node (lf 90068884532266470469812234) (lf 136355549347952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323595) (lf 1004392886252634124) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052578913616040) (lf 7231916388498450808846) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3482023))) (node (node (node (lf 1105927) (lf 900822190994817082) (lf 1105927) (lf 1105927)) (node (lf 131954281685160) (lf 112163071557678) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632852) (lf 1099005866588143720) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 7010609514903689986084) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5436219407) (lf 100067101212702) (lf 5436219407) (lf 5436219407)) (node (lf 9224227824150619963546) (lf 136355549462640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728667) (lf 8781451894593591590920) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 8560090987698906873904) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 136355548889118) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 8265096218100487585864) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 8707655913298387664908) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 129755526299716) (lf 3457353) (lf 3457353))) (node (node (lf 33538124898317) (lf 918834391085056044) (lf 33538124898317) (lf 33538124898317)) (node (lf 8117504253868195217548) (lf 950356288330924052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194667) (lf 8707800029585975410702) (lf 7584194667) (lf 7584194667)) (lf 3506559))) (node (node (node (lf 598025) (lf 113262583898190) (lf 598025) (lf 598025)) (node (lf 7852236851) (lf 1144026463994478638) (lf 7852236851) (lf 7852236851)) (node (lf 974919) (lf 7231754255613330292744) (lf 974919) (lf 974919)) (node (lf 136905641320661) (lf 8781713118765142343716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704425491) (lf 116553870065694) (lf 5704425491) (lf 5704425491)) (node (lf 106115691405495) (lf 7822338323837052616762) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 8781713103371979554824) (lf 1810645) (lf 1810645)) (node (lf 3178765) (lf 8781587024572645507120) (lf 3178765) (lf 3178765))) (node (node (lf 1324083581831888902) (lf 109962437656622) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 119311039013001) (lf 1117009269645541454) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 130304007577771) (lf 918839888643194924) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 14161313828) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218401956012) (lf 6936723450620822208532) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 131948911812638)))) (node (node (node (node (lf 1138823) (lf 13087719470) (lf 1138823) (lf 1138823)) (node (lf 61026184060971) (lf 8855392013067104190508) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965261) (lf 1071979318672736304) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 9002866873271107174420) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13624500363) (lf 1008918477656555596) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161190) (lf 1080966177365033018) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729173) (lf 8707529810309797806088) (lf 729173) (lf 729173)) (node (lf 136905775554793) (lf 8560081977201117233194) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 1144016568389681182) (lf 1269899) (lf 1269899)) (node (lf 46734143692805) (lf 954873085050912840) (lf 46734143692805) (lf 46734143692805)) (node (lf 876647) (lf 6272631652368769122316) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 9002866895261339729980) (lf 3178789) (lf 3178789))) (node (node (lf 128104447385737) (lf 1008916278968844360) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162635) (lf 950356287525617672) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835899593) (lf 6936723447322287325198) (lf 136904835899593) (lf 136904835899593)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 12886392995) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 16644489262) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670284) (lf 12617146428) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488242360368) (lf 6567833613938326896676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5301985295) (lf 94569274638366) (lf 5301985295) (lf 5301985295)) (node (lf 103916399583387) (lf 1080976072969683020) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 6567833598545164107784) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 104465013653546) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832607381) (lf 1144026463994478622) (lf 14832607381) (lf 14832607381)) (node (lf 1630279) (lf 1144030866470584404) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 7674611223571009454092) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 134153036005436) (lf 3391803) (lf 3391803))) (node (node (lf 1053944578930204834) (lf 837764092583591980) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871693) (lf 950362884863918092) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 8781442890692871716878) (lf 7181262891) (lf 7181262891)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 927848738104918074) (lf 9597689991) (lf 9597689991)) (node (lf 133603213598867) (lf 131954281152558) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771093) (lf 15839420524) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367650955440) (lf 8781496945983028166692) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436219401) (lf 918828887084204062) (lf 5436219401) (lf 5436219401)) (node (lf 4094124077) (lf 918839889582719034) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956932425629850) (lf 8560136001704948105224) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310388927) (lf 7010609521500759752752) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400995) (lf 100067102228524) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 9371954905720602493000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 7231925394598193938444) (lf 16443547845) (lf 16443547845)) (node (lf 3359055) (lf 127557308317776) (lf 3359055) (lf 3359055))) (node (node (lf 26941055082509) (lf 1080963977670688812) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 1044951121959649300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 8781695092272004923406) (lf 7315497005) (lf 7315497005)) (lf 13086605342))) (node (node (node (lf 109960357789828) (lf 123158390112352) (lf 109960357789828) (lf 109960357789828)) (node (lf 499749) (lf 1144027563506122798) (lf 499749) (lf 499749)) (node (lf 1777875) (lf 76974940848136) (lf 1777875) (lf 1777875)) (node (lf 136355885498580) (lf 134151425392676) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 14295408773) (lf 139646432821278) (lf 14295408773) (lf 14295408773)) (node (lf 105565935583414) (lf 9371864826031473524794) (lf 105565935583414) (lf 105565935583414)) (node (lf 1040479) (lf 6272532573176966791180) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 127555160834096) (lf 3375377) (lf 3375377))) (node (node (lf 100616656707719) (lf 131952670539822) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560226109437932765320) (lf 9371954909019137376334) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 114358605185036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 130304812884139) (lf 1080969475228827692) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 1098994318696153126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 8560054943508725055508) (lf 69826572574799) (lf 69826572574799)) (lf 16644595742)))) (node (node (node (node (lf 1204363) (lf 13087801390) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 1117015864433705004) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858317001) (lf 950362887414054962) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 114359142055956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167751181) (lf 1144026468625399884) (lf 5167751181) (lf 5167751181)) (node (lf 1531963) (lf 112163072426060) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 6936714436824497684488) (lf 15101272277) (lf 15101272277)) (node (lf 136905708437720) (lf 96768432144426) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269909) (lf 116561118134302) (lf 1269909) (lf 1269909)) (node (lf 117111747322053) (lf 927853686309896268) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 7674584201973245181964) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 107764756545596) (lf 3326245) (lf 3326245))) (node (node (lf 8560081976655523119240) (lf 136353133428812) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388872717) (lf 1004417075240370184) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 6494019603950962294798) (lf 136905372803241) (lf 136905372803241)) (lf 3342701))) (node (node (node (lf 11074084997) (lf 123157517459552) (lf 11074084997) (lf 11074084997)) (node (lf 1369155862660497452) (lf 918836583665713198) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1745107) (lf 14966833214) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 8707655926492527198244) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113259295359110) (lf 109962437656606) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001528610995) (lf 136353267761230) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810635) (lf 7674638242969750470664) (lf 1810635) (lf 1810635)) (node (lf 1711434936395595836) (lf 8707800044979138199594) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10551960982613777399830) (lf 1144027563506122782) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 1144046259633373296) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 9002776796880513089548) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 8560226103384309628990) (lf 3178821) (lf 3178821))) (node (node (lf 1417261) (lf 954857684640055340) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 1062972117002059788) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 7674692289463813898254) (lf 15906726059) (lf 15906726059)) (lf 3416479))) (node (node (node (lf 10134610055) (lf 136351925428282) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376418857106) (lf 1008916274136809518) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 5239505895649074839560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 9002866882067200196644) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023082331209736) (lf 1080958476085461022) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12685107373) (lf 136352328269882) (lf 12685107373) (lf 12685107373)) (node (lf 794717) (lf 7231979435594699227144) (lf 794717) (lf 794717)) (node (lf 1148553160883421374) (lf 8781496952580097933360) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 95119098552453) (lf 927836092513239084) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 8265069198701746569292) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 7674692288364302270476) (lf 7449944167) (lf 7449944167)) (node (lf 3539279) (lf 134154378182736) (lf 3539279) (lf 3539279))) (node (node (lf 59926672416781) (lf 7527109346167288709164) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 14966489108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 130851414065166) (lf 130307900154029) (lf 130307900154029)) (lf 12886237214))) (node (node (node (lf 1138699) (lf 131954483134576) (lf 1138699) (lf 1138699)) (node (lf 958501) (lf 1144030862041055278) (lf 958501) (lf 958501)) (node (lf 1777815) (lf 6272532570977943535624) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 8781442903887011250214) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 112162400469022) (lf 12282159251) (lf 12282159251)) (node (lf 139650796044470) (lf 9371873833230728282170) (lf 139650796044470) (lf 139650796044470)) (node (lf 2089183) (lf 7674485122781442850828) (lf 2089183) (lf 2089183)) (node (lf 3375385) (lf 130853695766576) (lf 3375385) (lf 3375385))) (node (node (lf 819747502366670982) (lf 105565599891514) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663051) (lf 8855446078252865290324) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 129751768203276) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473761)) (node (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 14161362986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 7231916391796985692180) (lf 69826438094895) (lf 69826438094895)) (lf 13087719592))))) (node (node (node (node (node (lf 90119) (lf 94568939110444) (lf 90119) (lf 90119)) (node (lf 8707709976289488486564) (lf 8265060173910305767468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 950367285326413872) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 6936777493816350752788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403029131) (lf 927851485340483656) (lf 10403029131) (lf 10403029131)) (node (lf 7852040213) (lf 1144046255204073518) (lf 7852040213) (lf 7852040213)) (node (lf 1826967) (lf 7674485120582419595272) (lf 1826967) (lf 1826967)) (node (lf 16712130791) (lf 103365233573926) (lf 16712130791) (lf 16712130791))) (node (node (lf 172041) (lf 16644489246) (lf 172041) (lf 172041)) (node (lf 565315) (lf 1117015865373229114) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 6051198665889813790732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 103366038880306) (lf 3522841) (lf 3522841))) (node (node (lf 92919941079177) (lf 113262583939150) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 1144050659022061652) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 6936714440123032567822) (lf 132506789404841) (lf 132506789404841)) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 123158389325870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585067) (lf 12886392878) (lf 61027123585067) (lf 61027123585067)) (node (lf 132506252353743) (lf 950373883201585212) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 6494019616045590200356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 1144027568137027662) (lf 11610988677) (lf 11610988677)) (node (lf 94902964506261946789871642) (lf 139650863120510) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16711885001) (lf 6936723444023752441864) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 7674692304856976687146) (lf 1040507) (lf 1040507))) (node (node (lf 1220749) (lf 1080973869248479262) (lf 1220749) (lf 1220749)) (node (lf 125908377247941) (lf 954876383585796174) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 6494001588452941152268) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 114361826410556) (lf 3162411) (lf 3162411))) (node (node (lf 90067113590792198824411146) (lf 1080987067146436704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 950340894631034892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 8781415869095107444750) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408241))) (node (node (node (lf 11074183301) (lf 139651064447102) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944616) (lf 136351924568110) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327135043605) (lf 14966980688) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 8781451909986754379812) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435940877) (lf 16644374558) (lf 5435940877) (lf 5435940877)) (node (lf 7010609527555859234970) (lf 1080987068085960800) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826971) (lf 7231925392399170682888) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 129753781469226) (lf 2089087) (lf 2089087))) (node (node (lf 1835200) (lf 1080987063388209182) (lf 1835200) (lf 1835200)) (node (lf 1646665) (lf 8855365006862502707272) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 7231916387398939181068) (lf 15906709733) (lf 15906709733)) (node (lf 3375433) (lf 134153170223166) (lf 3375433) (lf 3375433))) (node (node (lf 33538124898341) (lf 837769597792239660) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886822541) (lf 1004399483456716814) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 7674728318260832927758) (lf 15772246187) (lf 15772246187)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 109964250579016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 958515) (lf 954875276826345518) (lf 958515) (lf 958515)) (node (lf 680007) (lf 6567671468958578475016) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 8707908128071660404772) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 12885278750) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 8855337977568157040698) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 8707800026287440527368) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 107763951239216) (lf 3350935) (lf 3350935))) (node (node (lf 1026913085091496068) (lf 1144008874627416108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 119310502109321) (lf 8855446073854818779212) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 104463000387596) (lf 15638257863) (lf 15638257863)) (node (lf 3490133) (lf 130857722298476) (lf 3490133) (lf 3490133))) (node (node (lf 97318390292645) (lf 1116994973712465964) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967755) (lf 1004406082002976804) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994218402152652) (lf 8707601874500905631764) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 116561319460894)))) (node (node (node (node (lf 1204357) (lf 1008900885470511148) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 8855364991469339918380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 1044957720908464176) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017742) (lf 8781496937186935144468) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11476787339) (lf 136352865214536) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 918836590779400250) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 78074452492296) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 6567833617236861780010) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595979) (lf 1008908577555300382) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 1144050657277231162) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 8559955859918876213260) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473695) (lf 129754318340146) (lf 3473695) (lf 3473695))) (node (node (lf 128104447402121) (lf 139650863005822) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 1144050660901109872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 8781388847497343172622) (lf 136905372803301) (lf 136905372803301)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 139648916504622) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 116560447045678) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353737) (lf 1062972120223285308) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 8560054952304818077732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 136355549569136) (lf 1171471) (lf 1171471)) (node (lf 105016045559987) (lf 1080973873946427464) (lf 105016045559987) (lf 105016045559987)) (node (lf 761883) (lf 7231889363602151653384) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 9002857878166480322602) (lf 17114816747) (lf 17114816747))) (node (node (lf 1810573) (lf 1008918473160097822) (lf 1810573) (lf 1810573)) (node (lf 8412634141899923931268) (lf 1144027567935701070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 6494019602851450667020) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 8781713131959281877052) (lf 3457327) (lf 3457327))) (node (node (lf 102815948431499) (lf 1144046258022760560) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082829) (lf 950356287794053132) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 7674638246268285353998) (lf 7449976939) (lf 7449976939)) (lf 3506545))) (node (node (node (lf 1006706695) (lf 900827140340645946) (lf 1006706695) (lf 1006706695)) (node (lf 102816619585683) (lf 113262583201838) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007239381) (lf 15570985064) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367919587504) (lf 7674692301558441803812) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288440841) (lf 837764092583575582) (lf 3288440841) (lf 3288440841)) (node (lf 9224218816401005428890) (lf 1144046258962284656) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 97865662087176) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 8707664940288851722288) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 1144046255204073502) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 9371900862525073948744) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 8781442889593360089100) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 130855037943876) (lf 3375437) (lf 3375437))) (node (node (lf 59927477723179) (lf 927841590339813420) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707800064226900869260) (lf 950362885400789012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 8781587005880947834894) (lf 7584194637) (lf 7584194637)) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 113262785462350) (lf 110512261111943) (lf 110512261111943)) (node (lf 3422855189) (lf 954876376337989678) (lf 3422855189) (lf 3422855189)) (node (lf 581655) (lf 7674476113383164837896) (lf 581655) (lf 581655)) (node (lf 136905641205973) (lf 9003074047650059616292) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 172037) (lf 123151745138718) (lf 172037) (lf 172037)) (node (lf 140200686117051) (lf 8265060181606887161914) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 129751499767816) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 114361021104176) (lf 3244301) (lf 3244301))) (node (node (lf 1324114368627269666) (lf 112161460944942) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128107132035209) (lf 9371900865823608832078) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 8560226075896518934540) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 103915460059301) (lf 927847087897952300) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 14966620196) (lf 113813078204559) (lf 113813078204559)) (node (lf 1067481769849749676) (lf 6494019607249497178132) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 131952334995486)))) (node (node (node (node (lf 1204359) (lf 102265520603182) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1117009267363840044) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223433) (lf 1098994319367241776) (lf 6510223433) (lf 6510223433)) (node (lf 1144046262788341966) (lf 104463537258516) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7453250302387237781643) (lf 1008918479804039244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161174) (lf 136351925583930) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288969) (lf 81372987424776) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238745) (lf 8707655929791062081578) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1532059) (lf 109964048269342) (lf 1532059) (lf 1532059)) (node (lf 97926681079912863791333380) (lf 1080973874617516104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6493992581253686394892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 104466221613116) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289417) (lf 1144024267790205000) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 1004399483054063624) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 7674593210272011567118) (lf 136904835899561) (lf 136904835899561)) (lf 3195245))) (node (node (node (lf 4630814725) (lf 109963377180707) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 139650191573038) (lf 3288719405) (lf 3288719405)) (node (lf 1080987069898670280) (lf 14161510460) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577312604388730732592) (lf 6936768495413189017636) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43433863667727) (lf 11274666014) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001394393259) (lf 1144026467752984652) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608356753915930) (lf 6936768480020026228744) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144052310303654074) (lf 7674728333653995716650) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 990895282450497676) (lf 1008919572671741982) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5302198343) (lf 136354475802720) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 8560054939110678544396) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 7674728344649111994430) (lf 3506491) (lf 3506491))) (node (node (lf 1053936882281627786) (lf 900814488306303020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301381) (lf 1004406080392364044) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1008913531397734458) (lf 10134560903) (lf 10134560903)) (node (lf 837769598262853778) (lf 16644571182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 15839518828) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 9002857874867945439268) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1225023080049508360) (lf 927836086473162782) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 499757) (lf 927847088837476410) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 8707709954294892953608) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 7674692308155511570480) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1466531) (lf 837764099965665324) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 1117024662405906504) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 8560090967907697573900) (lf 16443547813) (lf 16443547813)) (node (lf 3440975) (lf 8781713142954398154832) (lf 3440975) (lf 3440975))) (node (node (lf 59926672416805) (lf 136351657066540) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 1044957719029415956) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 127552879132686) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 12214099998))) (node (node (node (lf 900812293645844612) (lf 131954281152547) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 499733) (lf 1008922871206674478) (lf 499733) (lf 499733)) (node (lf 1827033) (lf 5460875831733246869512) (lf 1827033) (lf 1827033)) (node (lf 1117027414004498644) (lf 6494019617145101828134) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 102266795671582) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287689398) (lf 7822347331036307374138) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 778271) (lf 6493893502061884063756) (lf 778271) (lf 778271)) (node (lf 3457297) (lf 8781713125362212110384) (lf 3457297) (lf 3457297))) (node (node (lf 127005875314855) (lf 16644374574) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262138234951729288) (lf 1117024662808559694) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 8707908114877520871436) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 130303739125901) (lf 136352328155180) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 1004399485335765034) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 8707628896098669903892) (lf 69826572574767) (lf 69826572574767)) (lf 139651063988254)))) (node (node (node (node (lf 1335435) (lf 109964249595950) (lf 1335435) (lf 1335435)) (node (lf 34637770743847) (lf 9371954890327439704108) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573325) (lf 950367285460631602) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946257) (lf 8707908119275567382548) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797121270128132100) (lf 954876383787122766) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638710399027) (lf 116561118937172) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 8707601867903835865096) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521933528) (lf 8707664936990316838954) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269901) (lf 131954281152542) (lf 1269901) (lf 1269901)) (node (lf 125907840344261) (lf 954875284074168396) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 8707601870102859120652) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 8560226102284798001212) (lf 3162407) (lf 3162407))) (node (node (lf 1044928033423917192) (lf 1144026466813460556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 1062965519663857672) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 6936741461720796839950) (lf 132506789159081) (lf 132506789159081)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 123157516910659) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 927843783054671918) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 1062965523690389572) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 9002803831672416895012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13825597578) (lf 112161460944926) (lf 13825597578) (lf 13825597578)) (node (lf 105015911211163) (lf 1144027567264612430) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 8560081958509419560968) (lf 2056413) (lf 2056413)) (node (lf 1711434936395464764) (lf 114360618450986) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 10551960982613777399822) (lf 1008922871206674462) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 139654621298814) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 93467883945996) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 114361960628286) (lf 3195205) (lf 3195205))) (node (node (lf 26941055131685) (lf 1008900880973807660) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1098994316951322636) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 8707709957593427836942) (lf 16846282987) (lf 16846282987)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 136352529596474) (lf 11208351879) (lf 11208351879)) (node (lf 8929061901273685835922) (lf 1080973869248479278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 5460866824533992112136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846348531) (lf 104464611000356) (lf 16846348531) (lf 16846348531))) (node (node (lf 1204243) (lf 136350984929310) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 1144019870951653434) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 8560145008904202862600) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 103365904662576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 954857690277511212) (lf 125905692598437) (lf 125905692598437)) (node (lf 119311039013061) (lf 8855365009061525962828) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 8560136003903971360780) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 8781713156148537688168) (lf 3375445) (lf 3375445))) (node (node (lf 33538124849165) (lf 7600896322462261133356) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 1004396186398179364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 134149948997646) (lf 132507057823949) (lf 132507057823949)) (lf 13087801374))) (node (node (node (lf 1006739467) (lf 16644571299) (lf 1006739467) (lf 1006739467)) (node (lf 958485) (lf 1080987063388209198) (lf 958485) (lf 958485)) (node (lf 1728711) (lf 6493893499862860808200) (lf 1728711) (lf 1728711)) (node (lf 8523800691) (lf 7010609516003201613862) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159239) (lf 113261912113182) (lf 12282159239) (lf 12282159239)) (node (lf 12953575613) (lf 8265096210403906191418) (lf 12953575613) (lf 12953575613)) (node (lf 1843297) (lf 8559928838321111941132) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 134152230699056) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981128999074) (lf 900822191330361402) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302231115) (lf 1117015867118059604) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 134149814779916) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490145)) (node (node (lf 130304007577741) (lf 8265042159511796252716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 14966669354) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 8560081965106489327636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12886278307))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107213926809644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 8855355984270085161004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 950373882396278832) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 8707664924895688933396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476770955) (lf 927851487487967304) (lf 11476770955) (lf 11476770955)) (node (lf 105015642841255) (lf 139654620758062) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 8559928836122088685576) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 114360350015526) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056275651919880) (lf 139650191573022) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 581699) (lf 9371954898024021098554) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 6272559594774731063308) (lf 15101305049) (lf 15101305049)) (node (lf 3359007) (lf 104465550524466) (lf 3359007) (lf 3359007))) (node (node (lf 128104447402149) (lf 116561118822484) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 1117024664016519264) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 7010501416418004992014) (lf 136904835915977) (lf 136904835915977)) (lf 3228003))) (node (node (node (lf 1089541) (lf 131952334995502) (lf 1089541) (lf 1089541)) (node (lf 61026049810447) (lf 109963377180718) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556937) (lf 1004417078730031164) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 6936741473815424745508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472325) (lf 136353670520916) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558541550665770) (lf 918844287360794696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454554312) (lf 6494019600652427411464) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1007675) (lf 8560136020396645777450) (lf 1007675) (lf 1007675))) (node (node (lf 1548437) (lf 136352864206878) (lf 1548437) (lf 1548437)) (node (lf 117111747289221) (lf 1008919579114340430) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 6936723446222775697420) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 8707908141265799938108) (lf 3195179) (lf 3195179))) (node (node (lf 90068884532267570048622626) (lf 136354475606112) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100344827939109294114897932) (lf 1004384090159480844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 6936768483318561112078) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441009))) (node (node (node (lf 13221666949) (lf 105565599850554) (lf 13221666949) (lf 13221666949)) (node (lf 131953275011240) (lf 1144016568389681198) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632900) (lf 1062977069569114216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 9002812838871671652388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288457225) (lf 139649252048926) (lf 3288457225) (lf 3288457225)) (node (lf 9224227824150620029098) (lf 136354475720800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728715) (lf 8560090965708674318344) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 134151828045866) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 136354475016222) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1117005970707955784) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 7674638245168773726220) (lf 16443580645) (lf 16443580645)) (node (lf 3408201) (lf 114362363281476) (lf 3408201) (lf 3408201))) (node (node (lf 24741897609229) (lf 105565331488812) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 1004417075643023374) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 107761669537806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255))) (node (node (node (lf 1122313) (lf 112163072270412) (lf 1122313) (lf 1122313)) (node (lf 4094058533) (lf 1008918473160097838) (lf 4094058533) (lf 4094058533)) (node (lf 974931) (lf 6936606350433440595976) (lf 974931) (lf 974931)) (node (lf 7852679253) (lf 8781695104366632828964) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 109955994992670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 1117002671233499194) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843421) (lf 114358336749576) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 8560226095687728234544) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 102265856147502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1117015866581188684) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 7674728317161321299980) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 134156257230956) (lf 3539285) (lf 3539285))) (node (node (lf 103915728511147) (lf 9371783753541599313964) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 1062965521542905892) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152620) (lf 9002749779680795328532) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 123156241842206)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 26941189349415) (lf 9371873825534146887724) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192781) (lf 1062965522348212272) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 9002857866071852417044) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13624270987) (lf 1144024269602144328) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322663) (lf 954865387798429754) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 6272559592575707807752) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 6936768498711723900970) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959676955) (lf 1080966172666970142) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 918844288031883336) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 8707529812508821061644) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 134152364916786) (lf 3490079) (lf 3490079))) (node (node (lf 97318121808009) (lf 918844286421270600) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 950340894362599432) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 90169483231246) (lf 132506789388489) (lf 132506789388489)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 139651063988270) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 123157516910638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322191048) (lf 1071972722408276028) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992464) (lf 8707628904894762926116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154370575) (lf 1144046259834699888) (lf 3154370575) (lf 3154370575)) (node (lf 103916399648939) (lf 1144024268729729096) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 7674611221371986198536) (lf 1007691) (lf 1007691)) (node (lf 17114816699) (lf 103365502009386) (lf 17114816699) (lf 17114816699))) (node (node (lf 1810621) (lf 1080976068271767582) (lf 1810621) (lf 1810621)) (node (lf 8412670170696942895236) (lf 1080980471687282772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 6567806579146423091212) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 129754989428796) (lf 3178801) (lf 3178801))) (node (node (lf 129205167038635) (lf 139654621102206) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 1004399483322499084) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 8560081961807954444302) (lf 7315742763) (lf 7315742763)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 918841538850160698) (lf 2617319431) (lf 2617319431)) (node (lf 133603213631667) (lf 116561118134318) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771141) (lf 15571083368) (lf 134704738771141) (lf 134704738771141)) (node (lf 8892402629997261095088) (lf 8560136017098110894116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435924489) (lf 105564659351582) (lf 5435924489) (lf 5435924489)) (node (lf 1548349) (lf 139654621216894) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 7231970428395444469768) (lf 1663131) (lf 1663131)) (node (lf 140204578889919) (lf 9002812845468741419056) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351843) (lf 139654620758046) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 8855446071655795523656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 9002803818478277361676) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 8707908152260916215888) (lf 3391821) (lf 3391821))) (node (node (lf 59926403964941) (lf 954863188104085548) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 950367283447365652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 114358739402766) (lf 7584194605) (lf 7584194605)) (lf 94568939094046))) (node (node (node (lf 110512261111941) (lf 116561320345684) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852154917) (lf 1008919572671741998) (lf 7852154917) (lf 7852154917)) (node (lf 974871) (lf 8707493781512778776584) (lf 974871) (lf 974871)) (node (lf 1117027414004498644) (lf 129753378816036) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 696341) (lf 131948911902750) (lf 696341) (lf 696341)) (node (lf 140200686117047) (lf 8855355991966666555450) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 134149546344456) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8707908134668730171440) (lf 3293453) (lf 3293453))) (node (node (lf 10847144907794593103878) (lf 113260972589102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8560262142083443769540) (lf 8855446074954330406990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 8707800028486463782924) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 95119232770189) (lf 954868685662224428) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 950362886608748582) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994217999302828) (lf 6936741465019331723284) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 131948912074782)))) (node (node (node (node (lf 1335431) (lf 107214866432046) (lf 1335431) (lf 1335431)) (node (lf 61026184060967) (lf 9371900847131911159852) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965257) (lf 14161412144) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696983758) (lf 8707745989688981749780) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 1080976073842098252) (lf 1155085) (lf 1155085)) (node (lf 1107986125593821334) (lf 1144016572148334650) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794713) (lf 6272631650169745866760) (lf 794713) (lf 794713)) (node (lf 1121531563521933528) (lf 8781442906086034505770) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12550627475) (lf 112163071557662) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 136352865189960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 6567779557548658819084) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 7674728343549600366652) (lf 3227941) (lf 3227941))) (node (node (lf 792726454291169416) (lf 1008918477992099916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 1004400582565707784) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 8560036925811680657422) (lf 128108474212521) (lf 128108474212521)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 113262785380430) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 105565598990382) (lf 7583703087) (lf 7583703087)) (node (lf 1080987069898653896) (lf 12617244732) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107241) (lf 7674638258362913259556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597698182) (lf 102265856147486) (lf 9597698182) (lf 9597698182)) (node (lf 105015911276715) (lf 954876382914707534) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 7010555456314998652936) (lf 1827037) (lf 1827037)) (node (lf 7852630077) (lf 107763548586026) (lf 7852630077) (lf 7852630077))) (node (node (lf 34636696870935) (lf 1080977167783411742) (lf 34636696870935) (lf 34636696870935)) (node (lf 13893181639) (lf 1144037463540351072) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 8707628891700623392780) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8560172060188781084734) (lf 3350935) (lf 3350935))) (node (node (lf 8633913990596238000266) (lf 918828887084220460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 950367282910494732) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 7010564466812788293646) (lf 16846266603) (lf 16846266603)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1080966176089964602) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620322978) (lf 139650862661678) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406084) (lf 15973638254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 103365099356196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023082331226124) (lf 954857684640038942) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106115557187757) (lf 954868686601748538) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321749) (lf 8781496930589865377800) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443547838) (lf 8560136023695180660784) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 105564660367404) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 9372026963314640552008) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 8707664920497642422284) (lf 15369543845) (lf 15369543845)) (node (lf 3457359) (lf 129756331606096) (lf 3457359) (lf 3457359))) (node (node (lf 33538393350157) (lf 1144014372453990444) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028331806735) (lf 1062965520469164052) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 8781713106670514438158) (lf 132507057873101) (lf 132507057873101)) (lf 12214362142))) (node (node (node (lf 109962438189190) (lf 131954281570416) (lf 109962438189190) (lf 109962438189190)) (node (lf 958525) (lf 1080980466318344238) (lf 958525) (lf 958525)) (node (lf 1777863) (lf 6051171642093026263048) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 6936741474914936373286) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237015) (lf 12886392862) (lf 1237015) (lf 1237015)) (node (lf 139650863194298) (lf 8855364999165921312826) (lf 139650863194298) (lf 139650863194298)) (node (lf 1843423) (lf 6936615359831718608908) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 9003074054247129382960) (lf 3490065) (lf 3490065))) (node (node (lf 127004935774343) (lf 139649252048942) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 9372026966613175435342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454227529) (lf 127552744914956) (lf 62129454227529) (lf 62129454227529)) (lf 3408225)) (node (node (lf 103915728511141) (lf 7527172396562072010796) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 950362886877184042) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 93468420816916) (lf 62129856700463) (lf 62129856700463)) (lf 94569275613228)))) (node (node (node (node (lf 1597579) (lf 112163272884270) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 9372026947921477763116) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595533) (lf 1062972119552196658) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946225) (lf 9003074038853966594068) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988683) (lf 1008919579315667022) (lf 11610988683) (lf 11610988683)) (node (lf 34638710399019) (lf 123158188703840) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885013) (lf 8781388844198808289288) (lf 16711885013) (lf 16711885013)) (node (lf 136905708339416) (lf 97867943788586) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1548443) (lf 16644571166) (lf 1548443) (lf 1548443)) (node (lf 112713432342661) (lf 1080976073640771660) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 8781388846397831544844) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 8707800054874742849596) (lf 3211559) (lf 3211559))) (node (node (lf 1044931881915957384) (lf 1080977171541786702) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928551661581) (lf 1098994316682887176) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 7674611224670521081870) (lf 136904835670185) (lf 136904835670185)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 123158390030432) (lf 10000375941) (lf 10000375941)) (node (lf 132503030833321) (lf 954865381221548078) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 1098994320709419076) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 96768029491236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13825597574) (lf 116559507521566) (lf 13825597574) (lf 13825597574)) (node (lf 138001528610987) (lf 1080980471016194132) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 8707655911099364409352) (lf 1810587) (lf 1810587)) (node (lf 1711434935858593852) (lf 8707908131370195288106) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 10551960982613777367054) (lf 1080980466318344222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 7600977402648716738632) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 6567833600744187363340) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 127556100358206) (lf 3227973) (lf 3227973))) (node (node (lf 33538393350187) (lf 1080958476085477420) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323533) (lf 14161117196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 103363622961166) (lf 16040943819) (lf 16040943819)) (lf 3473789))) (node (node (node (lf 13355835527) (lf 1144016570873266234) (lf 13355835527) (lf 13355835527)) (node (lf 499763) (lf 136352864206894) (lf 499763) (lf 499763)) (node (lf 729159) (lf 6051162634893771505672) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 8707800041680603316260) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 1144008871808172062) (lf 10134659219) (lf 10134659219)) (node (lf 105565801365676) (lf 7600959380553625829434) (lf 105565801365676) (lf 105565801365676)) (node (lf 761941) (lf 104462731952136) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 104465416306736) (lf 3162371) (lf 3162371))) (node (node (lf 774711505958748292) (lf 1008900885806055468) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107132035269) (lf 8265096220299510841420) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 8707709956493916209164) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 129757942218856) (lf 3391829) (lf 3391829))) (node (node (lf 59927477723173) (lf 7822257251347178405932) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929432590) (lf 950356289404665892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 6493992585651732906004) (lf 132507057823917) (lf 132507057823917)) (lf 109964249595934))) (node (node (node (lf 2885787659) (lf 16644595904) (lf 2885787659) (lf 2885787659)) (node (lf 4093943829) (lf 136354475016238) (lf 4093943829) (lf 4093943829)) (node (lf 2023635) (lf 6567680476157833232392) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 7674692302657953431590) (lf 8523800679) (lf 8523800679))) (node (node (lf 100065692762246) (lf 116560447045662) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575601) (lf 8855392020763685584954) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 8707502790911056789516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 8707709977384637136946) (lf 3424537) (lf 3424537))) (node (node (lf 1035920284480454790) (lf 1144016571208810554) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 9371954912317672259668) (lf 5167996939) (lf 5167996939)) (node (lf 1621357445551800392) (lf 8781316789903305113614) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3514795)) (node (node (lf 130304812884133) (lf 8855337969871575646252) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1004400585250062384) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735787) (lf 8707655917696434176020) (lf 140203907735787) (lf 140203907735787)) (lf 109964250382408))))))
set_option maxRecDepth 524288 in
private def p30876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254645987b912ca41c44aa84f50286257c07c89510e0e1f143ba8f7312c2181c4ad84091ee1254608784f502760b8c4a8475f89ae10e407c849709ea1d7a849c69f0a8e19da2ffc5ff0c0614c2847c5f50d951f0e27987c2a10f1f143ba50738e0e04ea3fbc2d10d791f0e28187750f8a1c1c3e190728f73255c3fb895505a21aa4279866502861ee44af47f792ae1fdc4ae8143210e257a846c4a50b321a7a845c77521131f143e150878cca41da3fbc4eb022a255c845895f09b61a94336866b09e6422433287b91166125c07c85030eea1de43e287b10e0e1d4c37f89530ff201ac4ac908f09621fda3fcc275020d1fde27987f709f2256c20480b1210e0f723fbc2eb08761fdc3fc908d0d0e127c848c5870d3d423e279813b05d225423dcc4db0d7a1ee43dd8777210942361bc853109a617141655089a112257c845c14312ad422624b84db09de0b3c33285030eee1eec3dc86bd0d4e255416c8956a10f17ec4a85085892e140a841c33706ed42067ca86bca0ff1eec3dc5077892610e426b90768ebf112c3af87bb0e121bf43bb8139020e0324280507781de41da83ec7650efe1f0435e507b8ebe1eec3a347618f621d8283cc439091e41de2258f971ee941d63af87bb0df941ce09d846f0d9141c6357868309f60bb436b506f8ac21b527cacf950f7141b634184fb0b0614c435685ff0da941ae05880d8a0d310ec3368f9b0a611c3e3bf870ea0cf1a9435e5065893e1a6a0acc03502b1418e24e84eb08b14186274831b08b115c60438fbc8adf15c42b7848ca0bf1704307505d8d5e1a3c36b505b8a4e14ac072825aa0b314ac290805702fd1c0e3bf8702a06f157c81b50198ace406282bc54d0bd9024604884d2a0ab15840ce5053894a12327eec56d0b823f740c050518b6e40b2827c5bb0365413629385e6a09719142a285670316168a824c155050e159c0c5817c8f3705543cd50478b6a082a822c5b1044e02040d450438ace062c800504180b612323a5c47708f21d2a81fc5610c1d40f6040821f035140ee3439039894a167c34e5037828e08ac0b65035811a06d2819c7250e2540c60aa865b04b11dce0aa866104b11d063b98740a05f1c74389502d87660f1c269502b86720dda814c5630a61409e0f481b6a04b0cec012502380fe02720d2c2110102051c0de81a4a04318642f2501f8c32168a80ec49d09193e7e2a385a48f5f18dc2d246a1808e3e7a34cc69908f21a823c6c7af0f19406e2da85e6822f046408b8024a03301740c050178da2183a80ac7290dc63eea36fc5270c1d001e36f80068dc31b8400350138aa2179a808c5c309a5403e3d7879686630c241e283308a7f0c1429f844506313dbe0a78f6e8e0b0f041d784d28dd31ba4382500d899a0f3a0b2c14f0a960592805c5512013053c0b2500780be1232802c3090661400e2b085a4a00301740bf4fff8aaa05860a781609f83053c7e0479b81c23f32372c6e50f351c763d9871c8bdf01fc1cf85ef03553ff60a780490aae0592390c7930ba91b8e37187209ff716bc0d34ff98bca3fde2db85b909a504ce09984d29feb14c401281790a6200943488ff381fa0a627f8c65b0ce13fbe38f87278f6a1c9a7efc183029e3fbc0b185170a323f7a7f7c009001605fc29081b49fdb16ec0da4167829e002c0b34feb822a0b227f4c14f02cd3f9e39286ea9fcb0c24024855706593f8e18480490aae0cba7f0c14f0a960582392c7b30e493f7e0bf8fdd802606d21e9c47b05310f361e984bb07993f6e1848331004a13b41c283ce9fb3005407a4fd79f3204d2377c7730ddd3f5624e8fd389d6116a7e8c6ed1f9f1ebc39f4fcd8cb6096a7e5c07f039e02720afc14f02bd3f260a780490aae058a7e3c7970e2f1ebc38b4fc58b8a024c0db4fc381c2196c157825a9f83155432d825b001a059a7dfc6eb01391e1e37187870a293ef62e081b48bdf175439287b30f2517ae2f585190bdd3eee0a58051043e05ba5aec6f3017f1f1438340bd817a004c05f4b3f96ba2cfc5a1840316892cfe209840b167d3da60aa8111022a096a5aec417081a10145ae4f639ed23d8a7dcc04f0aba05ba7b4cf670c363da27dbc5a1032215141054fb582263ece04984d29f63196c2a3866e9f5f023c2694fad8b6a185a3a5c4f70a161b5426683f28b571eac3a545a98b56145c2d44fab89ee10ec24d848c9f5313dc20e838107e93e3e27c8f8e9f4f17043084fa58b8606d27d1cf9b0c193e8616683798d661ac4298437386f211dc1b94f9f861211542a983309f3b053c2ab81669f3716fc2de84d29f33044408980249f2f1ddc2c0c7bb0ebd15fe2c0850f0afd3e563dd87768eb3053c0a8819c8d9f13ec24686cf09a51b9e37387589f27128427b84211f1a12ec286446988de11a43644f9189f20cdc1c0841b07e93e3e19b83f89f1b0cdc27b842107e93e2e35786d89f1313dc21384e50a193e1e1c083c89f0b1abc330825a8c2b17040dc46138c2a14843094f838e0e1f1437d4f818d1e0bda7bfc6c91efb1c3c3bf87ca858f06c40da81150b86171426942b3856602440db42c5858e13441624f7b8ab616c42fe4f798a8e16827bbc6210c3a3c9a7bac4ef091e135c2814f7389de10647b8c4970a0913fe26c84ef0822022624b84fe810b021404484d29edf01140b34f6d81c209627b5c14702b1) (ReplayFast.packedGroup 6 0x142c1fe8335016244544e38749226f25541a8513593ea1bfc2cf911b028a142c86a51338dae1b5417085f1027e0f74898c7570e1901e602d8078a25f17d4365512d8d4a1b1a895c4870d3d44a625786c6a24f021405551258a62448e1c3860107e51e162d685330afa17543c2878aa2430b0c269511f815e0ba409f8f7d09e5447601c80729fb7126c7ed511ba22627d288cc037079544060509100a22f02347de447188e2445638587550f61444e0a2911189ce43d2887c49312b1443684786d4a2170c3c884c46d069d441e01b80ab002601ca882c5c90c61440e7cd83ef071944061c283caa1ff0cd41ed476f8af61dbc3c550fd807a0caa87dc54d0bcd25463328950a1f30e0c2694fb781fa3eda87bc70f027d43d6251850ca1e702fc3ba85029f2f3dd47cb8446a1e31b541f284d28dcf1b9c3d650ef8d4a13ca876c5cd0c6143ae24b8504a1d3154c196467987020fca339c6790a3619ca873c4b107b543967cd8610a1c71a3c36b50e18a920cb286fd075020d3fce0b98ff29f3b01247ce50c9817e1dd4282507986fa0f62839c047065941a63528956a09f1a1c34e503d866e0dba813c039007a11627fdc05909193f76192906c9fb7138c2864fb781f600923e2c3a107b21d4c3a647bb808e3f6a3dac66b20d11ece7db85a88f6313c486445ef8a7617ba163c153058d1eae24b90728f43135c83c476580823e72277c4230ec90226277808882b3150c0ac479d82a6413a3cac153204d1e460a4903c8eff054c7ee46c982963fea09ec4f5027905ae0a4816a8a0b13bc282416f829205ba0b6c14902d906a60a581a88357052c0d541a78296069a18ac30506290c5e182831686330c1418c43db89e20f6a225c4390895111e21c844689e713cc364414189ea050209cc4f5027104fe27a813e8d9713cc36546c789e61b1a366c4f30d990f8627883e087bf13c41ef43d989e20f621eec4f107b91db63bf876c8def1dfc37b476f8f6a1dba370c7b50dc11cf63da873c8e2b1ed438a47858f6a1e5237ac7ab0de911c63d884708ed31eec3b4474f8f761d3a3b5c7c50ed51cc63e287308e6f1cdc3d047838e6e1e423a1c7370e8514563d98514800f1ecc00347718f661e7228ac7830a291dbe3c28514896b1dc425a476d8ede12d23b5c76b09691da63b684b488e31da42384f7f8d52043c7bf50dd8aba05c60a48170827713d409d50db892e14062778500a0df006c12d4457893a13a422b506389f641ba7b8c1551ee114fe21d9062806700cc29f501982a24062822c14b208940d60a99034a0030544800457182a615c27e6c1551f9943662b68fa69f4b054c7d24f8b89f63e2a7c2c1551f0918560a9861486530c24194432f86120cba331c43f0cc50ace0a982b281cf11040734163829e058a0c0c151030106c60a981b08a1b13dc286417f82a205fa0bec15102f905ee0a8817a88bb10ec22e4459887611621c6c30d07190cae184832a865b0c2419643f589f20fd21a1c30b068506e60a981b88367054c0d941b782a606da0dac15303690fde27c83f687e713e41f943f989f20fe21fdc4f907f51b7627d86dc8dab13ec36a46d989f61b6212dc15504b509760aa825c84b3055412c425582aa095212bc15504ad3db60aa8f6c8daf13ec36b46db89f61b6a821c15120853f160a98fc49fbf07947ef4f8989423e2286bc4e712c143564e3869ea1a700f41e550d180a601c4867c00b0171271e34389c6a19b0c441a750cb881e17347ab50c9827212c41ed50c787020f3a862c03700e141be346906ea01f1ccc384473fa01e1cfa3a8c77f0ea1430e39c87c0a183199434c50ad89ee42b285fc54b0b49140e277850292c713d407c813a8e931ec43a447c38f86118c2308962a17b1d4c3a244498872112285dc7530de5421e341869aa10b13d48424fbd82a63ef23b2c337210d1ce63bf87648df31ce437c47538f8a1d4a7f6c1531fd9115e21d8456a0c310ec83047a98f561ea273dc47b09161a6a73ac6850b061a5a6c8ce751b22089c73d50b988463e3a396c7ab0e593dfe173896389e63dfa37fc6ff12c542de0748106a0bb13ec82e495d8702134a149c4ef09b61a944ae42918522122c1494f7f9efe04ea82ec2f120b942d61f580bc9fab10ec7ea47338f761cca859c0370155423e344868d0a613f4e21d8fd292c313dc21684a10a19257e3e487578f561d5a4aec6c92116140a4acc0ef020d255e27982e9211d254e13e8106916710fc26947b9888210ec07a46ff8f721a642ba89570286257c459849701f2254c343869b093e12944b0895d12b201dc3bc806b082a1ec467787490dfe0d4c858c445020d42be343869aa15b1394215850ca15701ac0835085a10a03e43c0813b0e231ce438850a985023922853c779214b1ec437f50a38d0a42863408530a13f139c84c50878c0e0fca839c4ef021e14043ba87c501f20b8c8394707a10e1c1a84ec3eb0c21426e35686ab0a61116e21d84e908b541de3349076a13310ec22d44578636115a84bc4ef210942562a285e6a0db10ec22b477d8efe1df27b8c0e104a901e619d848c80ef01dc004807892cb1abc16f4961893e128c252895d12be256427784d701131054044495b8b1a41b23d7c5610a8a1eba4aac5750d3d1ee63dc895692a310e4077844a8f731ee44b2868309f6254436d82ef12a5)) (q (ReplayFast.packedGroup 6 0xd661b48359091947c62b28563091947be24b8b7ca3db052c0de8158a3bb07140e88e9aa15347748f690a91e0947b6135826f1cad477673991dd1e6547ae2a882011fd147a61888448a3cf197c7b651e58cb63db28f1c2c91f4a0b128f0c00b0369477e0fa8feca3bb099c78751db847a08328ecc1af0a61475e19b842306ed475608a91a286470c8c079853ea3a711dc28651d180ee31ca4e9c9d306dd473e37285d4a39b1c940d451cb8be219328e4c687211946de17588d6a36712942cc836ea363093c33b51a9801601ca8cbc4a3215d18ce11b85f50c6546561758302a02708dc06c4f978b3e10da50bc5bb2025129e2388143094d285625d850c94231aa417284f293ff446c08782e70d521c243858733214a27f608387f904c60aa24fbc087036927be20f83f693d3015c86249df882210544fb49d99eda096409a801b001a02aa4e9c03d2009273e18684d2894f465c2538a1b232a28524e4ca2113f6270246bc2430605129e8cb89d3094e236446b88d109ae27a2253c4a7232e27bc4e989c908e2273c5088a171426136c4ff87c313bd273e07c8471094e465c4f789d3139227f426b89cf13fe3e5c4ec89e993d202224ecc7c313b13e5e26b8a0313ce10548db49ff85b20bac18182430dfd273e07c91cb13fd272646589cf01f227f426b89c9082a01ac04487750f0202fc37c8f9713ae424e3e189c49f2f03e423882d91f2e46cc1814f97846646c406c49d393de11c425389d30d0e42345098a1911b61a1c26b8f97211a287c3e189e29f2f1a1c25282d905d61a7c84683030b3e091a4fdc2e92381274e46589cf13de465c4e884a5094e135c4e9859913f60ff48468699090e19941b7830f1f2d27ee2cc84d7094a46ac84686990eee1e0424386650b0241fc37c8447061e0dd41b78067084610a44eb89cd13961a9405886b9073e03524f7c471232e129c34189ef05de1b6c2f8909313f6236446b88d111b6135c20a80890c0e1dd446a88c90ea60cd405983de93f741c48e48a1113f6277c26d84152351472607c86830db627f48e68415081247228e6c9e9235527f68e589fca39327fc30389f8a1271a0c17786d70d56129484949ef894e27bc8e488caa39701ac4f651c9939e11c483889d11392271426b8415239146ae26b8500a34f181c1f949ef8d0642344e944a788e2050c253495980d62562253c4a7232e28448d389fd00d627bc46c50938d1e424c84349bb846e02bc06c49518cd21fda253c471234e25442539197232a235c26d84191ee61dd484489bb20e246aa8e4c7ab1361471e2b0909a92a3469c8cb8950a38b1b5c36d90870d3e1ab435585610a8e14c24a8c951232a235c4fd8a1709b63dcc07c806b0eee1de483f90a52387041c13e87f920cd46ee172912e92a311c44a891bb05de1a3c34f869b0dae151c355867692a325444ea51c1815e04fa4a8cf730eee16044e7868309ae254434d51bfa1361b528dec5c5012606d28d3d1a7094a286c8cb91a7094a46ee7b987770b02271c50a47c3821e0b9c35487c2a37301047f451b78f56270a8dac58b0b2e14c28d9c2e1027e46c605789b0a35f15348d6c5b50a61469e8d38a1109b63dcc3ba877711ae422483f91af0fee273c8d689dea35f199450a90af139d46b682e89bb942e41a44dd51ab93be46a63d589baa34f465c8d347f78d4e1fda8d3d19514361bfc4e891a58d0e46827dfc00b1f7d468e35782c89f7f13b40508fd6800f001c7df5155816245541ee51a18b3e1a7a8cfc0d50272025c0848134a33b02c406a519b816204e28ccc4ed09a5446e087911aa0a30e0c27683cb0792047482851978926125c508519593d23dd28c9c7430e3546462cd8698a31f182c3048530a31b153c196518b816243fa8c4c6a70ed5461e02980baa2b7456c09c4f798a8e3de48c2c5230ce1460e2a98328a3030e141e8517f8cb219c28bec6af0db945ee2438376a2f30cdc1f951778c0e1b528bac6810cc545ce021832aa2e3133c1e7516f816204f28b6c32f0a9e0f3a8b5c05d03013e1e19a89f28e43107c7c345158a2a1c828b4c6830d3d459e3838500a2cb1a0c36a5163849e198a8b0c5950a61457e2ab9004a2bb1d5c3bd515b88da0f6a8acc5f322af0f7c1ee846d22ab12c409c5153a1121d4c8a8c6a50be61b1c23583dea29f16d42f4514d80ae06628a5c2e11fe5450624383faa26b1584308511b85ce258a88ac0430659437e3308f6ca1ab111c861d0c30d71430607c80b1020e429488a49f5810602aa4f8c335016244543a4835093df03e44f6c0ef21be271a4f4c7770b02271e26f9140919f03a422c447188e227bc4fa89c70dfe166c24f90d488e327d423890c113e111c64e386ff0b3610e489a89e90932446c1fe850b084a1a7c4f688cf0cf613c419a80b101f211c2860c9c70dfe166c26f913513d2126488d83fd0a0243043bc5149899a0f428a3c1750d2215ca8a2c6870d3d430607790c0a28700f4039514181de19a4225513f8b3e165419650c189261d84860844a938f271c4fa513d80a601ca89cc0f913e702c43d849eb8d5e1b5a4e3d13522360514285850909ee27cc467913913da10744f585eb0b9a271a878c1150d5e43c24e3c9eb13d201ac6298ced227627bc8138073067e01544e3848ca277110c18890fd1e9544e607c913513d21264035911b028a) (ReplayFast.packedGroup 6 0x6f48fe42a78aa60a9a4f4c18913d149662729258a49f00ec9275321811a06c2880c4ed22014bde2519086938f124c4e344ef89f613ba0acc14702b13f0e0f5879c8f8f05547e1473589364bda279c42d0c210aa615487350e661c3c3e384f2a45f0fe41fb833f245d4c7e3468689213617fc36c501d8876407298ec4d32207023c88147c586fa1f12809c06b20254c56184852d0a3a13ac98a531b9d763ba40df8f1ea0fb19a483e5319893e48da8d1c2d9022a0bb48d153178936138c8364d698622174c6b453158ce241b27a8c6b509a53d3e7a78ee70c3e3d42989d24b04c2379a988c60f07f54c3e0c7816289e7043c09dc2e709e611bc09d530d8486166c0cf415782ae3b440ef9260857b0af4269530ba4de08128b7c2e722dd4c26186830b234d46ce184830b23654c1e0c892f2a60b127c981c4eb08b14c0624f84589e0307ac2f44e5381fe1232722ce4504c2097c7294e459c8a09cc78052ff9fd208f480452fd90d20c444374795810e1e52861d2810bca16dc36a444b89be430c22550ed882643b281ec42320794bde2718458854f115419742a5854e12cc15251618b1245822dec5610b7a14c2361c4a30d06471235dc23925ed12ae35d84ab0d854bde2e78630a5d713e460188d501662322601c0b1015e26e25fcc4ab096642125fac7cd0d952f765fa8c0317f207445ee4c03837e4bda5facc0317c207145fa4c2d8012004c0554c11985a4bac0e881df18214bae5f081d917d10cc6021854f06612eee17188de976b4bac5da8bab03be2eea62acc551872077c5f652fb82aa054c16651df810e477a5b9c4f909f613dc5b9841516913ee63318530829305247dc52f982a606dc2948024a5ef06f45f24c2d985a300c0ea8be4a4b7010492d52f5810e06c2979c54b0082058a978c56702f930660f08c5497fb30645e081c117f94bbe0878962a5db152c0c9803b02c54bae97581e103ba30b2975cbe503c62fa2974c36d00e94b9e48d831112294b961738a88a5c716bc0d452e1a5c20ba41728908a5c313ec49082e315b94b7e2b6817ca5bb01740bd52db85d22b7296cc0b114994b5e2d685d4a5ab015c0bf52d380ae4b462b3817ea59f17d42f9896ea59b136c3e152cb89f628dc47282e714ad4b2602792b0a58f0624962c0570ada05fa961c4fb05ed4b060278170a57f13e427d8612978f13e40698bc6a57b16c40d452bb8c464ae62ad857ca56f014411692b0a56b088495852b392ce25dc17388b4a563157c0b752af816229ca956c61925014aae7dd8fef20894aa60468614933f102420c899ea3570b841654bc7817a2f1a247c48f23554a9e2048504a54b11ac27952a38afa4a863c18722a53f1864309529d8ada400294dc27504f2395294cc2e505d2233294bc02b1ed54a56031805d07e94a4e2dd81eb20693f1e29e92911f8e175290fc55b0a6e487c948509d8b6a15b431c909ca52300bc7b5528f9fca0cb401e81a0a51b0d847f2528b8a1e144c2ea528980fe083c0d452878bf61b2a942c5f7080e0f72941c27904c638ca940c5b50bc949fe302833d07e549f62748381083e177419283c8a4f70d9c2a4803d065d4676201919ca4f315142a68696a4ef125428251bb8d5246ea93ac4ed015204d2939c7c90f961d5c3be83d908be1402938cd411c6a078476c526f836606e4043820ca4db00f42a48367065949ae1a285a0a4d3049422c52678ae249969328edd1c7e07746a85265a4ca395c0e98d62a4cb07440eb8d229c7338e47538e4f037a3b5a71cce39037e07447164e399c72071474952638c0e10bc32a5257a4ae38c469e81dd1d5d495e92b81cb038a348a92bd2571cad3b469318ed11a62072468c4ed1839e3b42931cd5f1ca2071c7545261a4c2072c0ee8e2ea4c334dc0e28d1ca4bf08740d3525d839e3c7a045c08b016d496e2a881629d670a847595259883a143292bcd63038e3aba92ace4d1ab6074c76a4ed183c2389a736ced104ca098c1308efd1c0647e471f4d219a4239b40ed8e3ca4a738fc69181db1cdd49462e081b2a49f063c0af524d8aa23dba925d2491c8e09f46f0524984f609e470441618aa205828b5c56d22d5491e1ee924589521402921c6d90db61a3484d52418b3a475a91fc65507d6193291ec0450092116291dc5250a52184291cc5190c2148de275906ca46b153433852338ce2154c22c5231886a4184219522f87120092830c49d20c1039e0738024a45b06d42e085bb0ca148ae01f804308b1437e16590df058948a684786daa3d701048f552278d4e1af2912c0830175488e21186070ca5488677680cd1ae5487e2be921d8f061c6a90dc4cd079119d62938674a43301ac673500fa01e0aa290bd193062948560e981e11bfd484e1f58432a4230df41ee520f899a1b628e5c5c9239548363a2834ea417173435386bea413019c1b8520782220e34269476d8eda1f021b4c33506d141f683e844aa40b1ab436e52038e2e1bb2900c49309be19a44e387610f7a1fda8fdd1fb2406480474781dd1a59480e0de81d303a234c2900c1c5038e35028fdd1fb1c6a34540e58e24a3f747ec68981d71c4d47fe0de81d503a23aa28fec1c503923b628fdc1c1037e34627ecc0091fb147e602291f78aaa3fa28fad1f505d20b9447a51f591c20b9c51151f38016006c07a50c1808e40121b4c06b2181))) (q (q (ReplayFast.packedGroup 6 0x46ac09f41a385c6068aa39c4d1099a51cc09a458f881213642808775017e1d4c2c75485a4fa5082459c53106f222caa41c4ad0a01483e34782ef0db5163e1be80b122b513be303858f09de0bfc907422f89da0c6c83081250795068e11a81a3045d52063ba90daa8ff043ca1b5309a34e121c9849176a48f1c3405f87570eea491a984c41f099a181c1fb91a724fe13bc98486db00be0bfc05b86510ca600742ee933b0b4d469e1c0841f234d4fae9f583caa8fb17ec529547b867a1232a3cc5750c5d4c7e98f86d6a8ef043c4235475822a4beaa39c3d1054f011c153547182e60192a37c7370e4551b622c90e9213151ae022815ea8d34cf47ea546782aa054c1625465808a4db2a31c33507fe0d3aa30c54f0a9a41b2a2fc75b0e2204e2a2ec3cb079e516e2a785e6a8b32c641748a48a8af14842f342b38b760aca869c4ed099e434c7cc54558a56179aa26c2d528990b4e16986bea0fb137c83e504180be4102842c4db2109514e1718a4aa8a3014c012516da2da0f2aa27cb5d01b14e662e69398a2df043c8b74085810a0e32a26c5cf0955512e02e80b6a7f70e849fd86b8a81350243038425097612f41f984870da951267ec911ca88f11f426954458dc64ac29dec31b20c244049de5443822a134a9dec323277a4cf2a1fc673099a12f48bf8325287d51062f080a9079d50fe2a683c8a87b136c281543b8e6e1c6aa1cc75322a950de07c8138a84b5094269543594fa181c53754339aa2330c0608db4a83702c41be941aa86307bc9b9542f8376449aa16c2db026950ae34782f122f950a62a78328a84f3c1c70a826d1cb94fe625093f8a83704fc898941aa84b1abc9a782cb284717141c6542186f2134aa0fc5f122f9507605880d6a837100c1ed518b881a0df48c5509f8936427aa0cc4a1066e10841b8502586164092a0bc06b14c11b9e20982370dcd505618783a2a82706b41045411866a44e2915c49b24564f1aa07c09b1af550360938fd293a7108419b84a113a6420aa05c09f1f6d502630384250e961432a03c23901b5119627a8464a80b17fc36a54038d1e1b52232c37d0162100c99f813908ca50063b48708a7ff0b8c52b53fd89ce4fe29fdc30f0cca4c5a9fcc4210a194fde2ce864ea0fb03bc83e53f5837a395a9f9c6a50d4e2b727d9cfb3058d4fc62a285a0a7cf12f49f353efa26248429f6c68d0db94fae2678134a7d318549df811309a54f9e2688134a30b145c8c253bd9f6e4ef29f2c51d0a5a19c29cfc517273d3d462968529061a3d4280cc19720320682988c525061614a41869310a7c7020c05b93e1801202aa9efc08327b12b8e1888ae2a7bb07ac2f553db83f2493a9ecc053016d4f5e1b0835f0342457e024915ea7ab0cac1948fe5007a15240d053d3808a40229e8c0af02714f3e04180b6a79b146428d86b4a797038412d53c981f2447a0bdc17b02fa01842b753c78936427c8748734a78b05fc0308294a7870d84813832ca783174411c809b1a954efe04981b8a77b0cec80e53bb83a239ba9dcc5bb036d4ede0a7815304054ed60aa824d1fe90e9e16e85ea87470e8c25483a6a76747ac09a53b188f211ec14b53af815e08dc6d453ada746153c26986b30bc943861af90e0a757030c09c53a981c20a529d3c1150d5e0b2a9d2c0af046e035a9d1c54f0b7217929d0c5bb0bc94e7e29085e4a73b16ec0dc539b808a03d29ccc5d3143d4e5e23c847b05294e5632c86b4a7270cec0368374a72314642938670a71f02c41ed538da6ee48d29c5c6590d6a14648bf538980a601c29c3c2ef21c54e160fd85ea81f70a4414c80fb04b54e0e0f49372a7031a9c3528b0a85130a2c144848ca6ff1a3c36d537d8f6e02fc977537b83fa17aa23ac47509a54de632d9350a6ef146c29385e4a31313d48c45241893a49029bac5511fd14dce04380aaa6df03c4079820d041205740d781ad26de4cf29b8c1ad05954dbe7fa868b1fe54db62aa9008a21b443417382e9148144368868b06a6d713ac9a5cfd52695163e303858ea6d33abc74d81d11c614d9e27584d2a6cb493c72b523389d6488e9198fd2a21b0b8c540458f89de488c26683870b1e44329b1c2ed1f154d8613f8e62a29b45340d0535f85c64bba557c06b155d4d760358a8aa6b73e543fb535985de0c0a2ecc5d90a6145368a68072a4c7498c3265357815e291a8e0c0f923814d561768302a6a74bbc1718a52a6a315543385205a50248142f2534f89f61abc7d982caa69b0bb44f5534b9fca11729a4c0f901d204148cf5347896604f29a1c0f91efd1b9e2fb93430dce18c29a2c4130bee4d0c37390eca68717dc90853418012002c05b508389421084841533f86fa02c409c913107b54cf607880f300494cee2c2859121354ce671d91fd1d294cde6de8d8b038a368a99ac1b70a323fa2999c30b087a1232903c01b0882481a998c5190a42169a997c11307120252682cd0f1a0a0754684532d82aa054414b532b88fe10fc12d8296a6530ddc1b8854920094c9e029803700e93c2675e8f0905423c9221cc43909ba1da28c4c10f231119d628c8674a64b1a3c3448258a64717342e988daa3d313748f44fc783c23f1a905c4e1241527b624989eca20712ec8814f018b763c025e3c0c7178d4b861748a24a5974b84965528983824a2294dc27d253549261309248a3fb) (ReplayFast.packedGroup 6 0x25dc417896f146926ae07c8497287a1de485280e9020e019c092877720fe1dd405f84db0d4a1ae42e4806905c20bfc09f80ad018e50ca034c49701d203e4a1e8779214a041c09287750ea602fc4d589fb00d125be11e936e80d303e4034896f00d608bc4b5406985b2519c24f843b024a0454276823d23b6057403484f9070208bc26983d128e60c245064069a8ce208c9b7806893570f5408589ab12e64b3ca5049ab85b208f44d585f3294126aea33882926de28c2203d089159e0bac181823d12ea26ac83489ae864b03cc24b80e901f250f43bc90a5020e049427e814505b21ddc83f8775017e136c20389b913920c9483386bd138612cc9e8432585b2199413d9319064a3fa472b49b989fa051416c8125092e03a407c943d0ef2429408380f3080e1ddc83f84db022a26e45018b590d462fe417082cb18725272501c0f3022a1a9483386bf0cca099413d85c926320c947f48bb51da23904161949c937310ec16c8497287a1ddc83f8775017e136c07c84ed159e30e41758f1513722a1c5ac86a3235526e635282e90d7e173c5414407892e50f43bb907f0eea42243a980bf01f20b5413b825f04e61bfc4e484071386287c20c806b2936280c1178a0e880f127c21d84db022a13b435284070d7217244dc84f9070208bc26983d128e60c241928fe9141a05547234a0d8d621acc8b083790d0a1a724dcc9b920d22832183c4fd028a0b6424b943d0eee16044e3907f09b6001c08a9275060e129c4da82d504fa38424dac2d5289a419c5c1430789da045427e814505b204d405380a124ea125ca1e877720fe136c21d9061136a0c1c980845b07720ec43328b6d20ce1af435184d316e6309a5b6d1f704ea09cc6f4430785b2125ca1e8779214a1ddc83f877509b603e408a8acf060e30e41758e11058e0b2c351827d0d7926d6276811509fa051416c8135014e49d41ea9231081226d2203c3d509b6419c08582d5180626fc203915896b31af435f86650b9e115ca454abb861a0c241e84ab78b9229e635c82770d7d27ce12793b4939b2e045c285cf10871a9435f45dd867a19e2183c2d50ff201ac500410d88322dd2003c4fd028a0b6424b80f9022a13b4a1e87750eee02fc2c089c7000e0baca33810d0d0e235c18185dd048202f41838835093e1a7c2c18843215e1914324813508aa0f32421c43b022a13b409280a702be4c0418483b1064a0de42698bed17b609fc61c483594da27ec5b643078dfe0b540588dbe821b125ca1e87750ea602fc07c811509da04341ea80bd016210247c383070852373a183ca5f13f62d6210cccfb019a36b2086c10d0702107ca699485170a27ec53c410d94e227ec5bc410b85d24a1a003c497287a1e0437c8779214a1dd405f84fd028a0b6407c811509da2b3c10c813501d2041c42180bd00d210240034069945627ec55e40078ea602fc07c838f13e602c47c38069060e04e46e78d031b7e04340858429019a0b5441a80068433125ca1e87770b02271c83f8775017e136c16c811509da086420489cd108703e42ee881113f6210a10cc0a70152049404b8497287a1ddc2c089c70f021be483f877509b603e410c89cd083e26d670d8f2526c20a0c8fb8f5a84331d4c05f83d5294202f4058941d21ce3e1c6df8dcf04320b5421489b4939b04940548abd156e2aec4e6845b05aa199483354e1888210fc12c5361a6c23c92a6fc7b508b5537627d86af139e0f3c1e5854f11652afe5169069157d4a1e352928721ee1f2c23194db8efa50f287bd2870f9602d487b517d85b20bb48ea811509da45f47b68134888f0c3c22354d9a48e04faa4ec4ed1f66110421d84c723e603d40da8047293945f617682d909da02a48be445b893e116aa6bc59906e5511e98888a4a69303e43c086f90ef242943ba80bf2691177627c8381083e49fca2394d3116616342ee86990aa60f22a6ac2e9250d511e3598601288d534e00c801f061602dc1fa51c1817e439c8e08a2aa1cf1d4c05f80b1027e04f423690e6959f02fc5678a3305d24702a68c0f9027d533e24b943ca88f13e41c0841f288e19e2a66d35f1035532e0209430a993030466f54c785c62a228bec6af022a13ec1658fb30ae211fc8be50f389b243cc9af400781ae03640148006a5b302bc96c54c5870a0252a61c4ed0152178c1e783d1063a10d24e7c43d139d53060e58e9aa97f02bc51f54bd8c0e27baa5dc5e1079d52e60578a48a96f0f441e68381086952d626d9066a967045409a54b187020fdaa57c4190a0950b608a942c9f2b3e5435f444789ae111a169c6a70b9e0b4aa0ec409283952b627e814493df0e044f75485887613e41c0841f24fe52124aec4f912b9456e20480b1095f1d4c05f84b3095e456a117c381083608baa55c0b122b152a61df83b307e52bce535935f15e5529e27684cf023a0f42a52c48700c95266a4c94a0a9471cf43c554a188124552a4fc0b122ad52762dd83d0a20b0e0420d948f079e17c4882549b815e17dc8ab549988da0f7a9a4d349020d525e0579012a92b13b405485e3041a155c1e850d3a1a604d2a49c0bf0eea50f2a44c10f02724d7c0569488a9230b8c842548f8702106c8bc4a9395264bbc1718a30a91b0e0430588b2a91701ac5ab54899f222972922c70d017e1d5c3ba924507b5521e27c927f116546ae08a80af1f66)) (q (ReplayFast.packedGroup 6 0x136c9ad943c88b7111c19392cd150e125c2828775017e116c2238327259a2a1c07c84970a0a1de4852877720fe2c32543c419082a2d5a22dd35f282d0c9e2238a87000e0c9c22d8b0b1ee610643bb858115d2271c5804ae98ef242943ba8753017e125c07c84a5000e08bc18d906115f603a489c8107066625fc033859f06e928e632d867688b728e4003845b08322bfc7ba877510be290a22dc497147213f40a280070a0a1dd442f845b1f22106c574830105ba04ac253932115eb35cc77681c11d792ba67c880ad08360cdc24b84a509da4d2403383770b3e259a22dc00708b528e6003822f08b6256620c840915ed116e24b85050eea02fc3a9885f148652ac51e4327888e001c57290eb0ef24294193845b16022ba407c849712b1217e1748b5888b7001c193844715ca43ac3bb8581105a01ac24b80f90ef2429483f84db08b60b3c4a9906688b703e424b8007088e2b948758779214a0c9c3bb8581105a01ac08384ed269203bca5f4327800e111c57290eb0ef242943bb907f150e13f40a284ed08b6218442f8b0b15d203e424b806b020e254c3fc80e9152e51344bf84db26021a1c4f386bd064e0b740548bf922963f5a22dc00715ca43ac3ba80bf01f227ec51c845a95cb106420a8ae494731a1c24b80f90ef242943a4849f000e13b434f8575147201ac1a98107061e03a49804a6189b61ddc46bd07f14f1116e24b8779214a1ddc83f935d12a61fe4a5a4447888e1dd4a674447950e02fc22d844702764d7c46b91c91469235e46b8f75155e2d3246bd35f021e1de43a480f9092e235c09c8381083e02b41fa8a6108ee121c199841500d644da46bd35f021e03e49578138888f116c543800711ae10a42cc91b3094a111c1c0927f1f22523c81e91d70c020c749ec801d21424232223c4471eea2bd4570c497254d111e21484970eee16042528599211a1a6424386870cca0dbc2238a8e91af116c00388d71eea2abc57048d78eee16040038a8708b6235c20f838109da2d24095882d079645b420a806b007a339a5a4c49717ca1054035934919ce02b403b83f50b3627be23b912a91af25f487587770b021d4c05f80f9105a3e1c03589ed15e920b64e38ae088b702fc54388d708b6043c09d935f299e2d2441680ad286d20b693e8381083e49fc24f89ef0c02534c4168a350a6219ac8574b49817e04ec3bc90a50eee41fc08780f9092e04e40588b4900d62c3626d89530fed235e24f84290b320c6c895836e88b72a1c00388d7083e116c5f28415161a2aba5f2c0bf15d203e44fd8a3888b7107c1c0843b09da049c08f812b08b625741e785d727292c367928779214a03e424b8be5161a2ba25f2c0f91e4a1de485280bf13f628e4586c06b0ff1235e003897d21d6001c4be8b0d150e13f40a2877711ae41fc167812708b61994a5a4bdb895a419a586c753017e2ba4a088afa91af235c4bec409082a2b7a46bc779214a1ddc83f80f9092e235c56f84db0d4a01ac4a987f90d79235e07c8753017e280c7c382e111ae25f209dc10f211202fc354813a950f001c26d846988d21dd484b4469817e11a49af87c3150d11a658686a508d229125dacb8101f2125c0834b85816251fa5c0c06b15cd2de627d948c96eb02c40578a7096e7035c04b910496db15b482f4b59817e2d642344a0f816210245078505095a12a422f813d22624e3a55fc463157d2d660579346958712b486d4abf8162517c1ee4abd8162102450790db05c21dd436e80bf0ea617c4a4c4ab78316092a557c41524ed287e20f83ca941f102486d90e70ee9283608a82db24e9280e20490e6939b4b8455240b5892e03e417485fb016a53623d8c4090162125404483350eea49143a987b09393093c8b049b98b361a7a003c00709fa0514176905d13d61a248be49b58aaa19da4d5c2092016080a234d089017e0ba423489fa9347076c68c49a18d0a1a7a4cac6692899264605880bd1b7d22be011801101e920d6070939a905f01ac4c844078a963dba192d0a7020d0c1e13c8e1082170ab414c40698a9a19da003c497287a1ddc2c089c70ef61ea43bc90a520fe1dd48448753017e136c00380f909da13f40a282d9060e03a4092810700d20c942538407021629ec5c1806b083226e411b8b4d220a20d2085c4db0d4a2afc175868728ce042c41a8381156e47cc55d83d1008e03d47db824d0529042e08580b10812456453b432581f20b544da89cd0cca0c9456189a300d640ec5a643258d4a1afc2e789fb14ed01a624b80e901f250f43bc90a5020e049427e814505b21dd405f8325080e22bc332827704f64c64034882f05c204fc4b7c0c11ac520be21d849701d203e4a1e8779214a041c16c877720fe1dd426d8115105e172435f86a305961c140f88be480d322bc332849f092e50f43bb907f09b61a9435f85c900d20b84149867b0d3522be07c8497287a1de485280e9020e1dd405f89ab115e0b84175813f146a02d44e448af81e203cc24b80e901f250f43bc90a5020e0b643bb907f0eea02fc26d811528ce20bc2e485e30bb61ae425986a302720b2c16480ad035a456c4e4824f288e3fd2417c12501f213b441788af1372272455d896f134208bc035899492df0b64a33896e93932af41178aae93731d4c05f80b5027212c494248af85b2519c4d68acd115e25ba417c2d928ce) (q (ReplayFast.packedGroup 6 0x1f043be848e95872b0c77986211dd92b0e31286231ea5095e32d8256957f13b41c0841f28812abe299855d069a189c2be4aad8a6a0524554c31515171cf438f4a73886e050c58a49d9811a06e24d1c9d9134529b635784fb2849118e231846d06a1040e24c846d02060d424acc7532112256252fc2ef0d1e127c8e24a5d89ce143252cc5bb0b6e0b2a515c3f307ee0cfc05b4a0f8cee4c043384a0383da0abc445825b00364cd24fcc03b02c92776028821502dd27664ec89dd03a2074c6af49dd93b2352c0ee927093b3077c0f081d51a81268e4ec89a31a2a078c93849a383b2268a4ecce3b1a3a075c728499f8b8606ca4bece2304f239ca4b1c43b087e19da4afc41720251b7634786dc92b30f7c1ee846b22511b3682e868f0372170c36a441b8a8a169a169c40906461dd456182d287c304fc09e846d08de12c425983e112be1b3218ec40914060c743ba841a91431abc36a488b801a002c15781ed036e149c12d4885805214cc1cf885786960c52426c2b70c29209e0f89374904316ec81a48118522148c34593c488bf164c2c3909a883704fc09e846329050c8e3a980bf293d0c7638692470eae117c1ef42d3a1b614142548abe834702c405f875321ce0b8436d85f122ad04361718a5481b7439c3ba8a0e8113005c00e80b680f30c9c086868301f2125c044838101b63e44a47841b094a02b430594d300f21b5c1709493027d01e627d84c900f202dc00e9101063a426a06dc4fd028a0c9c0868089064603e400380db07fa105420c8ae514ba222ca44870d0e5a068c1778aac834702bc341838129a60c8c27686d70db61aac35685f1231e20840d18851110a129a06dc49701b60b4c170884c85a7125c28283270112043434184fd028a1b6c30586d701b60c8c1c080f9092e13b43ba87770ef202fc83f90a526be209c408885710a2228416e82d2914313b4428877720fe2214169c4a709b60b4a442c4ed0152178c1e894730a921a62428c66d10a1215e268849709b60b4c84d880705ba215a408c15502a20a444084857903a201c03590b724e9209e34186db0c161b5c26884fb01f213b452e8829104e01ac08380e929be27b453b40db89fa0514193810d01120c8c07c8497000e13b406d82e105de0bf426d85010eea1de43c080bf214a1be44b18a8b152604240359497020e03a409a9275012e501c4d940db89fa0514193810d01120c8c34186d70db61aac356860b09b6036a428c49f1fb9213686492ee9097133c881482d8d16458a40ac3af274517be24891e88b8b17149df45bd9ed22762277c4f921e10f4e1a2913a8297052c2f740dba1b61e0437c800709da13f41e984ef0a62036c2a291610a9252dc09580a9048e0c0a06dc7810df21ddc2c084ed0d3e1a6424f854d0aa620b4a5b806b012e04ac06d8233060513be42b884b292e20521e9c859109a525c40b43238d06469ca5e917708ee0c2c19f86ab016e00744ad869e81130c9c086868309de022405f87750646129434f859f09b6267c86d4323811202fc3ba84ef092e0c8c4428504864702fc3ba92a6811313bc193810d0d0613f40a280f9000e022425283d30d06256419184db21b61dd43bd87a90b7a0b8417791c08b7b2bdc429885112b21a0c27e86db0dae17c426686ab0d762774a6185bd0d3d02262778327021a1a0c27e814501f2001c04483d3821e4d7c977813905c202c436d86d70d5a0f4a442c419082a2d121e9ca2b0c2215842b683d30d3d208627682dd02565172301d45b07950226276808889df0c9c27e8145021a125c00384ad09de1c3439688211142102420a860305de2aa2301ca59015e221c44286830db61b5c2f88603099a068c84d89f905ba0904a4a48a1892e4324277485b80d627f2410c0bf0eea25f428244ef89fa0514193810d095a1a0c07c800709da0224087935f25de04e417080b10dae296441088230d5601ac4ad916913da127c53644ad8d064232044c49712fa0c8c56f8a3d09b601ac04480af0f024d2437c82dd01b208d44ee432381f202c409c813f095a0b8486d86db0eea17c4a1c410d892e03e4277810f10b604347c880ad292604e2086c4ef14be0c8c574840902190c8e2778a5f017e1dd438590a50e12160442d849701f210a426d85010812228419189c716d5297e08780f914e5216e277832709fa0514557930910b6297c574c0bf0eea43aa52fc85b0702043c24b80f926be4bbc09c82e1015a297c0358ae90be22a0c51984db0d1e1b5c26880890ef21dec85287a9020e03a435d89c105ba49d2557c10f01f229cc05f877515f22abc5a34af9817e2b9e3ba8ae094e72dd409c485b883210545aa44ef892e0c9c27e8145000e13b426d8ae709de2be457f840922cd13be42e885b09de29cc5848f73083229143c0877b046e1be43d48b7295ff125c07c8af90162102409f850105c21dd43a991550be21b6c3478a9495cf03e419384fd028a001c2768ae71702105404487b10eea1de43c08af9017e429437c8bb501d24c245848a73233e036416e823913c92ba68a086da94e702bc522445b8d4e1b02191c31b0646418424e910101d203c48129209020d111e23586cc864f111c193845b259a043c07c8ae915fe3dcc3ba80bf027202c40568f9126be29ca57fcb831eea1dd405f8139015a02c47c88b7695d3125c22b8665150f) (ReplayFast.packedGroup 6 0x200a400c75f0a52149430c85f30c1a10cc7ac43df81621aa41ef47e58ebe10e440087e510dd0f7e20583de90b7126442d486f88721aa43af87e905ce03e487b88248fcb0c2420484db0f86436c3bb907f0efa1fdc3f2866526312006455840909b6436c3ba80bf170a1fd2223c80104ca492a0abc157176904ce0908132887310e40a187dc88731d7c223814309e2043c1be84390e12533221cc4e10d4e0c2483f843910de4c5c33287f688cb03e423244478ebe004400f8019016202e444881431f1201cc2234891828621a2223c86500d632321efc7110f9a1c343ab85f305ce111c1ef4887885a46ca436c4a32159214e0608cd8906f13b41e448238d5e13dc2738115139d1d7e436875f11452006925826326251d7e41188af0ebd1f8e0c989f88ebf20dc28e852d104619dc8cb889f113a19a4184801101de3864400903b110e0c4444888531bce3fa416e92750fc604243af485390462274334851d0a5a19dc077802304e6492470782d904b5208e3f192cd10a6050c44f9071114a136c07c90970eea02fc4fd8822a59b050c44f9441114a4b343f15441a882127c41b86830a521494177920f06061a7c31f8610a883050c44f87e305b2214c08794911045130e26484c30919295e59685f714ad50e60fb8ffea86f139428649f181f227c22ecc5df0bb150767fb9094a82f128c34b541184be3c32a03c55514714fb60f291a4a51316bc94453e1818636fa3bec4db0efa25429e9c1fb20f14f46168920aa78b4db434b50bd81064f8491243db866a0c441be9463217a0f6a4b5c06b12d5478e8f181b50a4e09629dfc5f31ee94ed626983ad224d4e3e343938e93731a1c4dc53a385de1a3c96786d6a71f128c4dc476d8eda482a1f0c5f3229602c41f0502fa05e4a5a9b7c2e9137942ae24c90aa92bf12641b4414181f202bc4af8140a6c348f48fb49f1893201ac4f8535d86da10da9adc08314554d260c692d2a68f45e404793d8a35f1a143408655235e194a14ac25b0529257e5ae895e90af00b442b53358032008c07f9332a61f0bbc14c5309893e1a7a970c06b066a02cc20280d921760f7a967c683094a117c34f51c78d06309c8e386d6a54f00e407a52a3808e0caa950c4e929094a1e2119178a50b151c337927d8a46169a93bc42d1fb549c62a286370bcd498629a83470c42494618a8579a94615e2923c5b50c7617a2922ca2b017948c61dc90e0a413152488a51fd8ab615f43c4871d044205228f4c55d0afa4a847dd51db8ee217f28e2c55d069600b429d8aad0292174495151c1808206ec0af51bf83763e728ddc54b237146ae0dd924ea34b00ec987519f807a46328c9c5270a9a0b7c33b84eb022a3fda8bec4870d2d459e2938676a2c715540dd849f1fd213ac91e515ba72217b22bfd4a30afd456629385eca2af3dbc8fb8677141e113c91e5155868a01ca8a8c66104b541f6249907ca2971c443e6870d0eae02c48a8413d827a3df44ab51418942108450a9178a24312948d250c58a860c5c566d19302b12b2e02e80ba958b01ac20280d49567217c37989ba95430cd420283de9527014c86249038d0627aa160c2c1224104f605782e9027916fe4818aa0871b16fc1c64a31821e4212481ca31159a240c0a18ac5092e50f43ba80bf159641c45494a319206050c5628079156613fc3ba885f146144ee2a4869692ff145c2b086770d2d22de45b82e305ca231a45bc8b705d225fa75ac15502a20a4242bc53510ad2dae2af85b104422daa3c8c71d0e4a3eec28987909b8b3724642834b1b8932be75a834b195d05f60be92df27d944e62a285e4a26f3cc475782211d0944c6a708f6d0cc2134a897c2611e1544ae21f825a8957187c2555129967208dc52a5103846e23927e8cfd1013943c604284d2a1cf073c71250c98a2e515a33ac67521f542de3348b30a14f19a445350a19f360f941c649bd9eee26f2829c115057e3eca7bbc14308e1394682e899f24a21b522d1c5a50b461a1c8294e359c6a3ddc78e861b1e3d38d67908f290c4e3cb2713ce2723fe47f47474e279c6a39440e18e26a0f306447f0503d804a045c9b8495b8c7a256a812c02b258240bc7b5501583ee493a809c2af04b53f7629e81e125213e1e10b85fc9eeb1d4c844907908d61b1a7b4c6870529284e2e985cd1425385678a827304ea39749e98e149e07536c3e042a98d52043c17382a89da31a948974e55a4f217a2723d0f90a613906031817e92b7256c35591649c1310fc8c74e059e5e395c0e48eae81bf037c07a4de189c6409c9e34dad8a8a1a6268cd0150f21309e34186da98071524197428387320d2418a42818b5e06aa13fc3fb086109ae009800b00e909a6134827f17ca0a041338e0884d309ac1348e5504e23902134c2690506391a135cde11bc609ac6f34be584fe38141378e0e84ff0a1413f826d1e052ed6768926103c607346894b818c3e4b5a5bbc61d25ad2dce391872b16d705bc00281a896b3181c84791be96af12842864b558eea42248dd4b4d84f209847054b4996922d346f482691c912d3613f82671c152d2672b8e1104da3c125a3ccd906963c6a5a2c33906e92c3600f801101552c0600e800f01552bfe2a9911495f3129425184368d27151c349867095ef0e1c1fd4ae9802a006c05d4ae58c4618a47b24adf9ffa40242a583748efb))))) (q (q (q (ReplayFast.packedGroup 6 0x9240dd9043017a07ac0f485071b822ed42e283ef056e371c1308efe9b8f14f470c8fdd1bc21c4c1ce871d1b8d38666938c671ac2157c8124de18a7a3f74389871b0e3a1b946e38b771c89371e7908e7f19a2157c9604bb5811a28ac4268bb504c2306a6e0c507011a02dc02d805f05fe02f427c83e7028a142c61a82bd091a1b4e7c082f28a0f023417f80bd0976141c51585090289141e25c808d016e016c02f82ff017a13e42b0905f0da6123428381449a4b0bfc12581911cad2ed627c83ef057a4aa2364c16b1fde1b225bcc2ff02892b9e27c8a2b0ac2134c7cd901695c313949404abd8b62088455e4acb8d0e1a0c17c4abda5923fbc0d44a17883a051215ec2bf057920ae345902890270d1c3d843298652460c89d47d3905602d43e9882d061a14b4185801f0a3a006405b83fb102618f4343869f0d32127c33b4829816a207e2129110903b10947ed47d3816a1f4c40e881f083a20b240ec8290b9a1474294838f0bca1f4c0088019142e20740398aad80d633b250bc0b506120c3400f8f8d27b25062412c019003e02dc44b48178966201e2e68a608fa7201c4168437104a01e43e94807905202d4186830b003e006405b83fb112e3e4440f85cd016a17c4412841909b6285c3bd87a90d76201c3bb907f0c0e18c4119881b102e0b5c9aa4817904a136c40b86a705a21afa50bd0db1049206e43d8237103527e6322937a92bf020c1f58aca92b319049094951805a2ab242cc23710b11ec601a87b0916302349ec432389320c8a457c035218922ae24d8de0914b1a3c72842838a760a0a451c1d3252121262208848908b007c422414b839e052a18cc54306310ac60e182b0913f07c450b489d8d06505a44dc5b524e11a4e32b8692905b0c344164897a62202d2425c4c7109522460fc9306856707cc159488f8402496a444c093284521462748850910f18245bc488389424ff2439ceb51fe921862e093e890bb102ca55485981664d121e9c38f07a51b9e05986e690ab4f5c9ea484f82324d3a424c4812655211600e8fbe829716bc0a5482da9a602d2411c4df12a12006271922a863300d418c47f5831a4b523f8c5170a461a142c493090ced1f86358882c8fbf13b427590048fb301fc7e847b18a86485c0ac476d8a7a3daa158c21101024b8a072c2b101ca3f323afc51922cd183629e92968b1f163c745821b1b31163e10b82151bad14966928d4d045a33d226cce791dea08b46d84343868a0d0a24ac5b10d950f8617490f686d33d4c7ab861b1eb10c8e202836881ff10f47a840b5816a050c3ee80b501fe0c8c1f0882311050c8e05a84e707c202d419184a30a1a0ff426c875f0162006400f80b9016a0c8c184849510da221c43292fd1b8d136619180b50ebe0c2400f80190e6a03a405c80b1092a221c4af8864892b1b143af85290a4a21ec30685f31bb50f860a180b481ff02d407f814310910c7620583e0816b02d407f8855063a22ac24a82f1107d125605a80ff10aa0c8c18e890311550c7605a887301fe215418e82eb107d0c7605a831d0d8a1fa43af8529003e149400c80b90162209430b82e91b810c7605a875f0bf62092169c40b229504de04d8d6e81b72564a4040b58fbe0c8c07f875f0fe21db405a85f101b60b4c3ec40db8be21d7c20480db0d0627ac170831d0fc248448ae8ae081b717c43af840905a61f843fa86a509b102d605a80db0fb2213c3fa40db89b61024400884f1136036c42291c9111e12543d881370b1d213e34188a090031024430868303462b9a05ac409100243ac05a87750ea6213c8c5881323922072427c409016a207a400c6a508121f8426c85fb0fa5136626c837d24e63dd4363877508c214023f8c4fd0866006400f80b90ebe102407f85290a3a179442788010d061abc3b68dcb10b21fc444b84d915792166204885901b60b4c170941e90b317343f048018a3a14a42f284fd0866006400f80b90ebe102440090cb1b9e02c43f8484f8a3a14a42f2884f0fb2216405885cd1b95210629a876e9003225c400889a8edb02c43b647df86462104008801900e6217400f80b90ebe001c3ef806b0eda3232420c85d0872125c3af84091082001c3fa87f1295e17cc3ba876d12b1217607f80790fb1210621491b289ab13a498044398d5e13ec186843d022a4662191c323028621fa191c7f30ebe03fc42e88a905a610e408a840909f61abc4e784d521b61dd419185f12856210221cc8b10bf620aa07fc0ff0fe603fc21c88a9021e4214171882a90073a9474881d11c551db605987d289e31a9c278837d0ed91ffe7378d7b038e3b123fdceaf1dba070c79747e58e6a47e498b46db89364c5212ec10f01f24cfa07fc75f1006102407f84db10361eac3ee40ff853610e43f28803111203fc3fd868300220064039875f081214a42968023003e14940dc87ff04ba060498684350c221b6c17e8f088fff1a0c296802305de0a523fdc6830a4a00640bf930f0ff503fe0088019111201cc3f2875f1006102434185250a3a11ec07f869f1122169431e8ce700d61ffa448c7e50d0603fc23d869f0a5214942cd861091131f9434184fb094a4ccc44480ff8046006490780fe91131f94341908d247521be25291a090071f9421c875f10e6200c2f8920f107d200e3f480f9021e02c409c870d0eae20fc55088892242) (ReplayFast.packedGroup 6 0x130c0a7808f15ce42d405e83e9228e2fdc17f8379194b05745ac824897ef006400f80b6898702f457383e9011e2fdc652819d051a0a3c2614ca595ce0bfc285814497ef2b9c9a082ff017a014c0a2842100e52f960358926976b0fbc9a080f496b310940a24ae785fe0b8405681451fb6139c888850d0942247c5988b1701f204fc38590a501de42aa50bc0f9110701ac4f6482b84b20b323d9c4ed22d91d2e2098419168118263048d6b1e8e0e747a543ed89f211f41f684d28e4f067412546cf9e4a09dc7ad46098c123d5c1cd8d7a8c130e641cf8d72825313b41e7408f85fe04a43249113017a0bfc09486490c7e19140d3808f13151686092859591064a6c6f1827b1c1d069e7ed8144811f20b42cd85850b2219cc04782f305ee500c266933b003a28aa047c82d011e02dc5158017070e069a047c01d011a023c1bc85c7034f2d6429887e105f104a617f824902520b6c0d34507881a2c521f7c015003602da0d3c2ff05e60bdc0a281a708e612e428341a7817a0bfc1258129034e051417b82f3032213e408f8127025e134c36886ad0d561d2c02f91410a1a02dc1f4801d003e0a248b08f79088d06ae6fb81051961069e17f82f7017a12ec26384cf07120fbc30480b682530bfc12581910492410c05e81a7024a06ac2ca82f30b42082c2a282f705e6046c09481450e961b3c26494028d9f13e492c8ff88b43046c09484f9011a06e42e285c31092134a2cac1a7023604a417f824b0492410c05e84f90b2a0be43678153011a0afc15b81af016e273c02d82970b4220aa367c2ff0b2a06ac0d38125049606441249341017a082c2a286cf028a046c09481250f720bfc12581910492082c2a284f909a63fe420e8727105a28ac19e801d06f11b3e17f82f902364d0405e830d099a0e241c383ed28ea0b347db882b01c205147d580f48b2b069c08d812505fe092c0c88249017a0bc4357859504160b343678381070e44e2367c11b025213e48984595811a02dc17f80bd034e04a408d81ab0b2a131c304c05f028916860c885472151017e02d805f0e9616822cac4f90d5e134c23f88a08357069c08d8129024a0bfc1258191049202f427c90b507de158441681ab06b21b443049475116615142a3820b011a144e42690a886b3183c82f9046835742d441680bd07de069c08d8129024a0bfc1258191049213e417982f70da64aa45da86d104164cb426985451c11069e17f851308e612e42648145034e0bcc1ac82f6834f0bfc2898473028a11fc25c81a705f206ac45041a78a26132426582ff049212e409a81e9059a092c21d81a703221b3c2ca91b111051b3e21d8a168a270bfc0a282ff0492410c9a080bd09ce144c05b805b0d9e11e428584a309422b9c17982f7052e1d2c42683ef0ac232943d94ae78d9e126c251850b2682139c28981a705fe092c0c88249017a0454a168ae703d213341668a179f62220e94d827304ee379a367d34109ce144c05b805b00be006400b82ff0496064412480bd09f212348f886d3022a50b40f485a105f20a247d0854704d1168636783e70a19144e009801d003e020c7eb450789920d66a0181aba16a14320d3c513034e02f41ac81ab26b616820d5c5070a260bfc0d5829b05ee069c05e84f90ac21b4444184d28a0f285c289850705fe092c0c88249025a13b410592810b41220e17f824b017a0d64283819104920474105911327e2220c0a24bb588f629740a243598a2606ac14d81a705fe092405e84f9216a0fa42d080830152047409680b700b60d6250bc51305fe06ac14d82f3034e141c1258191049202f427c851d0a3e15141058083014a02a408e812d016e2b9c7db805f06b1144e17f81ab05360bcc82188488357141c17f824b032a09240dd90430356144c5f78bf71a4e2e62289c1ab0be2144c2d0c50705fe092c0c882490416151405e85a1142e13e47fc84e70289285e0d3850705fe092c0c88249041616842a280bd09f213b42ed895d0e4e0c2c19e805f016e0074459909b05ed1c9e17f8a1707e5168617f84d1022a3702289c1ab0be2069c69282ff0496092405e84f9010602dc51580170032017c02d80a9023a04b4269812506b20aec35886b322c246d47bc8be486b30bcc17b868f0d9e0d64285843683572ed417f85071a4a092c0c88195049206ec821820b0a8a06ac85a8561222616840a284a1195506ae7558cd71d06358403f87270e3e4b042878513252e40cc0d54cab8a8a42d4570850c994b04745734bb5824a3494041812d034e02f408e8ca5216a2b9c13c8bcc834f141c69282ff049606440ca82490376410c05e84cd07020f9c1c483ef016e012c5da85c9041604946e3829b034e329613c8e0c834f16b46f08ca51956069c11094450e51378629e92970e261c743928de116d604146f74de184f237aa6e3c2ff1b812ed617f824b032a09245da829b1b830bcca0182f6976b06ec5da81fd1d523a0466a8f2d1a4f16c411081a71fde4b225dac1bb176a37046938ca5256a32aa693cdc71a4e34c411092c89b8f371c0678ea49b8f01fc55e80cf1cfd1c9e38a8727252e14440d54bb58e3e2ed46e0cf2119ae033c6b04bb58e4e2ed46528cab0b62069a5dac71502b21c9c94b85110a822ed40d581a700fe349a5dacead1d461a8413c8dee834f08840d345079a4a0bfc1258191032a)) (q (ReplayFast.packedGroup 6 0xfec05a4b1d88524fda575d1af0d3129965aa8f7292572bac5b1927d16be24ac07c849714ca524c4fd46cf8d9e3c9413982751cc6519470d4aeb963a4214575907116c1403e08782e3201e4d7a842c92b24fa2d7c087908505c6299293ec143163948f6106820328c24e828a3c88905793e36271849b1ef23e348a351dd8be61a9427085cd06fa3dd43a687b727f53c3e44484d2968748f45a1936d26952b3656683189ce71cd41dc8fda84d30964134416580820592721cd631e5e073c7574e3b829e055413449cf816a13e44e748039006390c0e28e3a9c8747747264ae79c86345c0ea8ae69c8709841328d209c6739cc724827b1e1d345e68b8e3303b6390a796c51b24f9382e705825f1e59382e78282751c15341e6848d06a57b32d40e28ca6a56b11dc23c8572a567347476e94c11aa14a6e7498d4903963b5a8ffc1c103ae3a9a68ecd1d1d5e075c69e51dd900606fc71b4e3b9d4a06f476a4e2fa6d238bc9fa8edc9c5f47740df8e3e9c4f0c2c18683f30169389671391ff1c4a06fc0ec8e2e9c4b38ec0e68e24a3ff389c8ff81df267147862e08616a2fb3aa41f9510d88ee45f2754d117237a0fd269bd1e102c50666326877f033134c632885610ca93296652910d11da0b944a44d1d838206fc6b14cab995634c469b81c11a3934de6988ea903ae34da698c1d903b6070c69852998a96154491f46638a5e1a2c01282510cc54a0e01d9374994b44344864bff994a2ffa938c03b25da47dc34c4e99807606140af4e8d83b63a32683cdf51bda076c6834d3b9d3234ec0ed8ec2a1cf070c6bc4d099a1207040e78dfe9a1334240e18d0e9edf3dbc28d93ca82cf06cc0d8851902cd40fe837888b1fd1405e9b0906c9cf7405c91482911f8239ea80bc6870d321a7c7e0847b1ed139ee3438e7b05313a560de81d31a7934b69388e3e983f16d431b903e97ff3a545ff81e121cd2ffe68a81c91a592fa65f48bff17552d365a690171bd12ffe5ff81d504c2307a5ffc26117fd2fa69418be197d2076c5f0528384c2078460f5273a4e609e41308df8a4e74a0c6ef52719d36071c6a8525b83c23542925cd231c7e0704718524984f22eaa4bec97d247709ec13e8de8a0df146428d906f036d48ae2aa91b8a453061c7f05221a442339a90bc043180548468f58e20a3df08cc06980c7043146ce119925303aa074c6bd51b186023be28d6c115059522ee03588baa3433df44fd46df8a461b7a8ccc85f0bea1e8c3184773858a1dcc165499d933a17344d650e392e2230417489a8933310642088998852b0a5487151838d061b5a45bc8b7256545ae26686d107f514e6274849f20d9145629c8514a2cf1dd427f4e95994a38ec74a81c71a9539ce13082651ce545760da91bd036604642694a25944a531c47b484f8366213c0da4e3da2ba3b3c1308e3ca2bb09ec1328e32a297458434c5147a62e41cc84f513b80a60fac05d51318c364b5a897c53b00620c523c2c61b0f0902ee04680baa25718fc3208376a22714dc7b550f78b6208840d450db80fe071c55e50cb9bd60fca34bc9630d2d3ee624f832e909b054c4268fb8a18b127c24650af89d2431a82fc54b03221692823c05b016d07fe2a881ff1edd40ce24991ee852b1aac357868f01f6483c2b6817f002a03f414a50298aba3462812c595279642a2151cf1505463c122ffc6ab0d5a17fc91442a385463aba80bc2631c913aaea328eaa9feb05d414c4fefa8c217927d8d0b71f613e5624f8f949f7f0c2c05a8bf70c0e0fea7cacf8d0cda1a5a280cf950a013ec63398f329ea33d448574f8d8a92151c8364f8185c605027abc68309464bdc7a8c5470d3d3cb61318e109dff126c9114ed98cda427a756d16b1d093aae7fe8555141d3a8e02281649d07087c1138e828c07180c2f54e8f888244aa5ddd2991776279a0f9c1f30f3939fe10b8e7e987b2f5c62884451879312e35b8c4a9d1718e49404e81830a4b5273fc55f02d92e6635b8b989cf3084c95e4e51887e10ec4da4e458e821e643c7928b0af927762ae89dc9c3314dc2ae857c9c1f0d1403b4e0d8c7a484a704c217259137ae2b08dea92a30d2c4a84def899612e409a4deb887e10f42a291ac9bcf18ec6f1c5b50c210ab621f8441055a096a6f0c051045205aa6e3c037087a110404194509abf2f340828b9888eb11cc23a4d2789d20f3a692c55f256e51bc2fe4d1d837e357a689c1bb03863dbc6834cab9956344c69681cd1a81344e0f181cf1d1d32ae6a58e9503963b62652cca503a6076c0e08e2e994b2ed468e81bd1a6d2ed60e181d51a252de60e981db17cd2d0e7f2946520d92b9e13d912e90570d3490f45098bea43b2225c4930895130e2a68962811f145c28c860e8117105420c8b4280bf0fbc05e84f905fe2b9c85a83e7011e0be417986af114211fc344805f011602dc269808d025e20aa02fc2ff028a0bfc04782f915ce42d417988a108fe02f4284811500bd023e04780b70106007417f80bd09f22b9c1f384c3216a37045bc8509084a09246528bf726820b6c5da8fd6811f130c05e84f915ce0f9c5bc850905fe023c85a8dc1084a09241258115194a017402982db176a04d40fc819c994b10eca214b5988764d9a261c0bd15ce0bfc2618b590495130e261814f011e2b9c85a80bd07d2451c5fb82ff19560bdc652909a9957) (ReplayFast.packedGroup 6 0x12b430380bd085e36fc7928ae30b36090c9fb865295c701dc0648cd88c0f3efc341860722ee309c35586ad05fe28142cd932b229645a4931849f00d1281603b8cd9132701ac4c9486f8212227449686831182166c437824322d2498c491849f285226469a7893c913b050c0848947158e18649078607017a4fdc6df48959242242417b88e505ca3c52449cdbf0ed303146b144f1841e08441098eac872b16ec2e2809103710e4682d84d282db28949f8410982da04240a1890d128a24b47cb945f0f7e3cbc3d488ed046e3b748d790ed27ba0894757416d82120e440b643938bd628147974391828630cc61b839116ca2c0c270810f0d4e2e1c3418a7d26be0b8c38491af20fe1da49b886bf072621bc21b8f2487230e4457685cd08262c147978f250d062be496a439198660e5427085cd24163cbc3db80bf23120e449af8a7e87231a0c86192790a9e2be478d83911e490e561ca84f116cd1dae2198b5b08163c92278c89511264e8c5584395886e2d0420b8f24821b2b8c57e410982da05142738c33186e043448e9441122e242479784e108261a9c9058f250f6e0e54084811d09e21dac6b18919072e108478d89150a9e0cb4035803d19b10e5648e94411e5e30d461c8ff71ff244e42a6889d123d04360a28395021a2b6459c86a709c2128c9a9870920fe1af43329086821b264417085cd1e5e440c0868adaa207128c8814b3f967e10c479251038d0649e490249918b9a3cbc4c88adb0d06128c96a4991a6fa482a1cacad328a6043c58f814509ce0e54587814114950e569fc8991163505b6890839502da3b74a008f2f27024f349848d63186a30e488184e726164fcc27086bf0f6e02fca2e8add021e03e49d5545da5ca0b9c56d80f90186128c343813924f204247fc544580ee143e0668cd882db500479785eb273e07f49c293dd1d5e358c03f8e57005e06ec17b824b06b23c5479882250b6206a439487170dc63dac287853702da3cac0c58e84a80350049c093cd923a4f3459d540185ee3c54a0094418b9a245aa00c5cd26174c2c59153cd85ce2b629c0c2f71e294c2e1738ad2a243050c1cad441072a1724a228edd22424c2c9848d62a617034406180cd1e4a36fc66c843724260db479886231e554c262f58c351872027c096811d1ff24f342a284d31e56188c3168f3121423c92890cb8916ca2c0c4a284e102764c227cbd20b12590e56a208c33186e3cbc5029121288a3b74a28812d023a517ca2e930b22be3c6c1ca862b0c5217347928f2b1f2e265a1cacb8916ca2c0c9c0911b09c20e540879400a61730d461c820526161714808512189d63cbc50294451dba514409280a528ba127ca368ca51e2a0bec890937112e15176a2e8b66a8bf25142e6892ca8bb17345c3544584665112a28cd6304123b7406180cd1b7e22c466c4fe79fce39e2502d45114321734502544185ee5102826c51b2099516e2e186b4a5cf4b9c48b510980d612643a490a52211515e0dd8248a29b00dc8a654518b9e174c5b24491a8c21242a26c6a520f9456628d9158a88f173c2e98b1ea88b32948d754438ba635ea9b8c23713494abe08b802506f24dc28cdc0af255d0b4e16985f32336217423787570f9244b2a20cca51e2950d65c3823714fd508e11b91aea83f01ac4c05417a82e17d42f98a4ca82f51f4594513186f244c2884d1092155500e16b9194a3bb10048ee53fd84820c0a87fc0b321fd4fee3f18cd89feb2ce42e68b209f231a447fa4ead9e623ab46df4873835a06bc4394a5b9f22296a9fbc0af016250d29faccb50182369a917c00b245d4fc61798f14a45f0e148b65131a3b20b2a7c3c55f1f0d428626390a09c4f389c917512f8a6644c25dac1db17693d463438f50a22700ac8894283873e44ba016c02d0505228e29b88a2908b004c4225231808648c2425c4c110954fa604f85eaa14312ec850425d880609728abc55522ad456e2a6915a8f0b156c3c249f1880a27c2892c691090e1a2c8924c8d81863232494c8e9016624a29ebcf9d0fc92dd65ba88f1016624e29b6cedf0186370a87fc37d21fd2d56185830d16a943964ae90e495c31a0c251927915c143fe1ff90fea6d319047925367887621442748e4786f2391a87cc68521460de487c536192ba1acc1bc90a328f52bee5858a470bee2bea9adc43b28c23fe29aac3f50169103e2e6840e89233fdc2f343db89220ffc1ed530f89ca4c3a9a7c3111e354d1615582130d954cfe14b89631c8114562fc8514a67708b46c853398ad63e8a8f3c41d0cf13906246856f1c8142ee8f3848c8b4b15242d24f9f8d363e7c34f4aa1954242ec06c533389ca10748635311847e4c42996c20502ca0822930c55b24c13efe1868fbea1034204a1e532b802e003c0398758a627148c989531fa1364592081d0ab082e040a989c5270c21103e2078630a623177c2c88654a61f10aca5d40d980d6101406c53098f6e210a983cacd1e8d466611b9198a5fb354468180cb1ae54b5e34192d5a4f2430a90bc4cd099e0b228b7c6990d0219da1efc3df22dd422e6988651242e0e0484552cd8ac21a7a960c6211dad49f69a0913ca42f19541e49217079d17fe2ff931ea35f3b7417f8f148a03136c35382d10a0143ae25e84cd0795422e1c18616a10b422c8754b638a96155434e4b61a4ca2d7e8ef8e2e96ab))) (q (q (ReplayFast.packedGroup 6 0x52c323863b0c8a07f40fd8f251e623cac6b1882b1cad0afe0678f2482973cbc273896100ee336430c829b057e3abc27881f91fca358c0a58f1a89e33cbc75785af0376139c4b0807719b20a6c72b820b0c1a027c3898725050202046df805f28963c5492f8e84857f3cbc0dd84e712c2186408a81e503d2395c6b181350a7a183438c871b0e821b943c182bf1e56221478d92a31fb61904798855b0af50afe79786490c7e2254792860916ee3cc20a6c14d1dba0afc03b8cd912d608dc0a18988892b51146b142bf89ce050c42a4173819a358a0a6c143049501360868109029a01320b6c0831b7d0536273816d029a050c24a8471084a143423b912302e617b42c885510ca6499c71741738ff63aa4328414d82da3b742738115186a30e40a18173092a519c0a684250ede3c94416850d262211dc8919487099a0b2c27882be82e73b7414d8143092a1094792911102e64c4427881a523d60932278c1f507c703446b141738286139c4b08c35187205cc104812510023ec215fd38f28ce3f6c41693111a6219cc3f09130829b50240a641a59d5e3b7427389611cae080c05291151e3647b43898725034a36fc05e913d084a3364147c0d31e4909366b180d11e4905ce2738115057e06b40d79147139e10947ed91110a1a4c443288d3108f219cc426416d89ce258430c8115053608fc121816d049a3cbc3238a590bda3f6c888854d02e50936238828f1d5e09340e78dbf27c6358a147c471186a30e41638087011a358c6df81e107c6395c7f2886e82db08fc27389610c320a6c61a8c3900be414c6df8eaf049a3cbc323816d1e49093612681c91cae063c0c881831fca3cac7428b470a6647a2126c081137a0a0410f87291d0a1c5c0c5818303123cac72b8cd90a664a5a10dce850b5a34920a6c6af284901360868143021a139c42a804d1dba206c084810d09ce045461a8c39167e053410d94672252128c343869b0d3e151c2c4837909a60b241c389c88437417459f881b09ce045461a8c392252128c88886870d361a7c2a38589043636fc04483e72841086e2a38115186a30e410d84d3057a1acc1bc8eaf0c1e054474188188437045461c838707124284798913904363cbc30f8a52829b2cfc0268edd021204342738115186a30e43b786af09a61da489484e709e1013608684e702862154084810d02861dac82e84e7022a30d461c804d1e2a519c12684d30d621acc0a68dbf17ee4d0489e828f1e56181c5a394591229181e7f290e91cae09ec799428fa2c23e347bc8173a16e3cca0a6cb3f049206ec82e8115186a30e405683e3112e05cc0a68fe5112a450c9d6819d1e5e05d429885530d323fd20a6c24903763c6c4378e5702b21c4c38e8de1029909360a19467167e09242738115099a485c165824d03d204d41478dbf26820f9c7ed80f4851f2cfc1c4830d049206ec05683e302e6181c99e92a2809b050c12484e7022a0a6c61a8c3900be36fc1f1828f00990f8ea5c8914809b134c15e82bb1d5e3c1402682611cad01360dd818f030607ec66c8e851e5e013410f86c8851f09240dd8b3f00be05cc6df84e7186a30e43038fe5112a3cac8a18cd9033a0d34147828d1e4a142c1f1848c912b152490490730269181e1248f1b10de395c303814d9d0a2adc0c4814c90df063c0c8814c8c0f06ec0ac87130e3a0144303816a82e7002402580fd02e60cfc7428065032a063c7958e5721ba1c7c38a81591e3609ec8748f328ed70434273876f0ed621569fc84948edf0be478a89cd11ed1dae59f8109021a139c08a8c3518721abc269876b0ed31abc3b4476b89e22a8a3b4c6d913d60f9423c850c8c0f08b410f8f311d5e0f940f487691e4913c68888acb09dd12b61a2842e87272774742417ba52636fa086c109021a05141c99195072612b476e8ac702f6166c51784f11d5e02bc6df80bd116248fc04681a103e23fb20bdca050b3212940bd8dbf268202f49c491d6895b23048db8900872705141198243235e25c41c9905d21c50e4e46082e9159241c4563417d87d63e9a086c109028a0e4c0868edd286a41c40be830305d612b46df8a2f09e23abc458901903e207bca2844ad9dba28bc10a84f104363a147578b6d1e6105f618182eb12f105ee76e8303186a30e4175817b1d0a08544b8410d821a0e4c61c8233047a46bc502833702fa4d049c484ad21c505f617f8233235e0e4c11e8dbf21c64174357817d1d0a08a451744ad822a4d349b186af08f242d44258b5926510aae0dd80aa82db03140648d63220e33620a6cb471e5504362198f25021a2d942018b6e821b10cc79284130ed50426084810d028a05b4256889509ce25840a6938f05550536273896116422b6c58b814d081a109479244ad828a502424ac0bd1b7e0bee96c8919016623920a6cb21162e053459542ab80ee507c66c414d866a0972086c4ad0212181c42a81430c32329478a82fb23920bfc50289b90b36127c79593d51e360aac0a6810c8557299c5a080af168e49f46df414d821e14d4182886f05521aa40a6911b26861c24388867d0cfe1ccc3e6876f092a0aaa437cb7f06222d4a42ac143125a329478a82fb2392248c17f8a05081a26e4792849f10aa2642303c143095a32944a38b05021e46bc9778b8b14fe1c2438886a90e661f349a244ad8286042444e886f0c32) (ReplayFast.packedGroup 6 0xc1c66c423b9dba3364797828f1dba336427884fd19b201040418e0d01563cc40f78eaf06d6084c30f8e090e3a1cbc11d436b9d0a159c0c39000860f10dc217923f09e1089672b8099024a0c1a0d2c61b257104361cc87b08133358c04c82251e3606942a7810d06c23c941b5839b0edd1b26108820f1b7e3a140c2929c86d7089478d81a50a9e358c72b836b0376071c75785bb0bd90dae1128f1b021a49b47958d6301320d8479281a5005a1dbc29b8d63005e05ec1b586078dda1c5c7b5436b88220272086cd6319b2181c1128f1b021a06940fd8f9c821b358c66c81a50c0e395c6b18cd906d6033c0868f2486d7395c66c81c71d5e4a4c126c0c11b7d06961128f1b01320d146b18f2f049a0d8401e926d034a3c941b5876f031e3ff21b5cf2b1e5e3c943138d631cae07841b58e850d92083432a8a068d9303146df818927110dae70c921d1fb909367978d6319b2181c1128f1b1ac60264126855700921f7c66c8345005a13f461a8c3906d63c941af8f2b0a6625bc6df89591e62186c2878eaf23fa3a140c18ffc8a1f079404682c686d71b246b1424d99b2181c72b81e119b20d1401684fd0d923c941af8f2b018236fc4ac8f310c36487a112c0991ac6143c112803b06d63b743338f2f12f202642878345044a0dac6b18edd0cce3cbc126836d1e5614d401684fd0de23abc03f80c31b7e0c5c7988e790e521e3495d46f18076209a126c24d1db9199e1a281a50a760a0c0ed874101a21d0c06187991e4a01fc6df896b1d5d0dae112850f06d63cbc2b7c551073707ec8d2436b844a143c04c83451ac606941b58f2506da3cac8d582830e821e6429d802d09fa1d0c897807d1e6225646df436b86d606ec0e791a51d5e146481a80c51b7d0dae14187410f3214ec3a18b7700fe01f47988eaf1b7e079488b42258a1e358c04c8345005a13f472b85430de23cbc1128edd01a23c941b68f2b11461c6c3c180c306b74aec6df8f31062f18e490942259ac6026428786f11e5e395c11281c71d5e4a4c6df80c51e4a191c9ee42259ac6026428786f11e5e05ec72b8543068a00b427e874307363c94323835b06da0dac2198f2b27ba3abc4c88f310ab60c5c2d88c3518720564389871d0e4a2dac0d48e85044a062480092dd1e2a0a342b743179e6216c42a181471ac600c41828dbf07f6411425d84cf0e5204d47e7878701d20c5c33387a0932325649638dbf1d0a1e4438981588e8700c47e883148de3395c0188345034a0a0c0f087430de2027403d807d27b236fa4b5c36d22763cac8978f308a1f358c66c850f0c0d22768008dbe8a1f0264287889d12d6191c9c2496b83f625aa44ec50f19b2358c0188099068a3cbc29d839f05061d043a1878f0de222740dd81cf1d5e3f7c742896b13223cac2ae80c10afa36fc30d91171e6126463248191048d25ae187907906e5227601684fd018202746df80cf00fe3c94757895900be3f7c0f28f311e2a3a1411589b68a1f33646b18099068a395c2878f2f019e3c943238769021b05ec01684fd021a3cac88987130e4a03046df895925263cc4757805f0b623c5411281a8821b191c01684fd0a8a3c0475780c1086636fc1f590430219143e72b839f03c21ec21cec0c1208636fa04ccd63073a3b7428780991e3600f444e40998a1e0e7476e8d6312d602624bcc1bb26e925ae01d889d818621be89e8dbe909b0d1c18a409990de21346b1850f073a3b7493288850e261c6439286ef01a23c9431c8f31018636fc4b580991cf222724b5c0311163030c6df809d00fe22764588eae910b056472b484d9ac6143c1ce884d1e4a21bc4428edd005a13f421793e1112b00ec029923f032601d2442c86f109a358c1ce802d1cae3cbc1cf8edd0c323c9427e842f018636fc1f58f310b5a3f1a437c84d1e4a00b427e843690ab0614962476b8ac21daa426cd63073a1dbe0688edc8ed7064c85f4607819a3b72287c39d1dba143c6b1439d8c0e21348cf8f1b0c0e358c3b5884d0c8e3c941ce86451e5605ec01883470a6a031418a8dbf0e864a4c3b786f11d5e395c0e3809c909b1dac3038d631e5e1dbc72b81e1105701dc40dc23f048611c23b7c18f00ed1dae3038d63005a13f421b8f25073a022a303cd6319b2181c3b58f2f0c8e0afa3b5c61919b2033c79286490c823cc4795855b0a6633643b58f1b1fca395c0f0860d0e361e0c2bd476b8ab614cc1a5857911091da60dd85ea82f701fc03e817b1d5d1b260678cd88c0f33646b1802d09fa10dc15f45919e4a3cbc32a83990b2117a62a791148b23482478d439d873a0e6c797919f1e3512562f485bb1c5d06961ce839f1e4a05361b08f1a821b3cc486d8e8482130d140ca818906c23cac7428f250c4e3862026cf31227636fa016c10d009a139c0a68961005a042476e86ff029612548ef888f1c5d052e76e8c3518723cbc3fd81db058e021c6b1410982860912016c10d009a139c084814d12c201dc66c829b02963b7401685df0b22069444781728b23139c4b0807719b207d40b9402d82120434026814d02963b74273896100ee336401680c71b7e02f42738961084a48fc94c91111a62169a016cf2f1dba06ec273896100ee336472b820d0c1a1c643a084e712c201dc66c8125100245cc78d802d1e4a109405e84f1818e36fa0a5c1bb09ce258403b8cd90c32)) (q (ReplayFast.packedGroup 6 0xe3c1dc8f1b006a05b479586290eda1c6c3728783251615ea0b6ce57006a3cbc76e81d50a7a05b4742876d0e261c6c38e87250dca2e0479881731d5e083c971800502e105ce89d8dbf042a01440b5416d80ae06343b241098212336476e828f00060efc0b9410999b23b740b98f2f021205b40dd87fb0ae23cc47ce81f484370af499041f59e3614ec66c8003071e46ec79581a5968e215ca5181a482db336476e828f1e5e042466c8edd00060e3c1dc8f1b0a7605b47958629168e391442b416d9dba3cbc0b68f31029e152c31e856103e90846181847083eb0eb41dc83bd186a30e40638dbf07d602d4a5384d321363e8a0b8c7130e3a05aa0b6c3b91e3614ec1c78b810f261e5c38e87251f9e382442b8e851e56159c0c392f303de3abc158889c8213336476e8003021205cc76e8e57071e0efc1e28f251e360d240b887b08213336476e817300060e3c76e8f2f1cae14f40ea8cd900561db438d86e517023cc40848f250c5617542d78eaf015215c2084c003071e3b747978e570a7a075466c802b0eda1c6c3728b811e621c643a087130e4a0ee478d831510ae0d14795810902da07d46df82b10ae23aba0face571dba075488b83eb12be3abc21a8e8509fa083c4de416d8152000a084c6190c7a17542d68f308133208468e408b86be3f92016c63d0ed5000e0168099021205b4001808b1cae063c447408b800607f40b68037015607d4795808327063abc04582110c764dea108c5371e4a36fc798862107ae16c41138f7b0f3e1e342ad8d250afa3a141a2818904d507d632293e881170894001c16d000608049768f2b111e06147428edd006e13f4a1880ab1d5e020c9f4820f1b7e18644ee87230e6e022c0658f2481174bb47958551251a086c78d8f310a6a3dec8f483d50959000e0b682111e4a3b7401b80030156020c278400382da08447928e571dba00dc0dd81f5013e3abc18b8f2b0c5a000c2da808b068a0c1c78d83090662153c3ef837f1d0a0d6c2f2437f841e0dfa1adcc351872015c1ad84f086ff14dc2ae8e190f121e2c38e871502de00047b5435b82a215b47cc85d928d2196498e408ba33e3c6c1a3830680073cac29b8edd1e4a3cc4329808b068a4aec3c4878b0e4a1c5473c80031ed50c5e0fa8eaf037649b478d83171e6218dc045834524da0c1c78d431784760d14183c4110f6108ee8f687130e3a1c945b590451d0a36fc0c693268423395c76e803709fa08449b98eaf04763cc431c85ea842313f41fe85c9012e06ec0fa8eaf04763cc431c9213086e36fc1a283610422020478d91ed115e1ec438984d7091e1c943bb81a90e9e16cc1d2423b84763cac29b8307068a0d8495d8f1b0f161c548f64307842608ec7958623085e467c1ea8f1b1ef650ec8f6423b8c864d720b6c16d03fa08ec020888f112215440c18f2b248e3cc41838f250c423cc47428041286202ac7579137010616c46df83d71a490c1e0fe864727d202aa11dce57060e3cac29b823b1e4a33640b681fd186a30e418b83730086153c3ef91270b6e17b218bc34d09fa022c2f4874b0c763c6c798855b0afa1e2c39e841110ad0c1e4fc816c847705b4112c64726f505b68f5816c843718e48a7416d99b23b741478cd91dba395c27e816d1e56086c1a2822516be444a112c5370e361e0c063835a8437395c29b8cd91dba10dc31c8f310bd23c6c5a392bb0f161c540ac8171818e06ec71788211b7d05b672b8edd0a8a190c0b681bb092905b69188f1b0a8613f43218437068a0ff42e48097252e22bc3d8871309ae123c3928777018e1d3c6df83a5062e0dfc7988e7923be3aba084c099005a08ec10d93db1cae3cbc01b93831d5e072429e84fd02da3c942198f2b0c4e08941a281091332192c9638e8523d204369c48dbe821305b4792803727063abc0e48345021a3c6c0c481091d0a1e243c5855d0e3a1c543b6800102e108967958f251e5e00dc9c18eaf0b5e277c045823f0c964c9c96383071b7d05b601b93831d5e072429e85af044a3cac0b6834506c23c6c4c881591e621c6c3c181a482db0894795803727063abc21b86411e62156c0b6932700ea36fc02b8d191d0905b601b93831d5e062411f8e85015634640b642258c924d7210dc099047600b41128f2f1dba13f410d8f250c5600dca188eaf0ff616bc1c9834507323cac32a853306d626640c28e8487333c9476e8f2f24da064c78d899907321944364896c872713f410d8f25011619542c88193082a263a10dcedd006e3cbc9468f1b0a7650c475787fb04360d141b6839b1e5636fc31482b123d21ca4742878d0afa1564740421b806e50c47578edd1e5e10dc21783d5112a36fc10d82b11e56193439486050dc63a041c9421b8c32064c97687650c7a07bc02b8f31226e086a3b2c03725d11cbe9ef84f1819636fa045c411011510ce9368f1b073210543d8423b8132089411d8cd91e5e224479581f900824e0c0558eaf010616bc6df843309e23a1410f91c50eca3c6a278c1f9008202ac009818302c6145c0bf44338dfe060c183d0291d0908ee04c8225005a010411d81bb26e61fea11dcedd19b213f411d828f1dba3364183834509e20e6e7978f2b0a663b743148041010602ac0f78eaf0b5e0dac742895f1e62193495d855b042610cc3c483d523b50dae107855d0afa1e0c5b943079dba) (q (ReplayFast.packedGroup 6 0xc0758eaf1e621bfc0ca818b19b23a1489b90db2592358c38f83c50e2a056478d40eb800200cc3228e57009603762dd909480af110c06e80eb254e3842025c0331e620004001838f037607f40f58d631d5e05ec2d8814d0dda1bac38b87250352411489b8dbf20863cac29b9290806700040018f2f006606ec02580571d5e07249b240578376493c0dd8f2f186a30e472b81e100ae358a025c03303763cc4797800100060e3c66c810d00963abc0e78d6311223cac299861b021222447958fc90772060c7928e85069a47f2025ccd91e5e000c1c781491e5614cc084804b1ac605b40a5824c82db0ed415f414b800230d461c850e809730d461c804a829341e4000410d9cae3cbc01981c91d5e07846b181bb000630e461a804b237a043441b404b810e012a086c087077a0b1a084ccd9034a3c6a025c3c3058d00ce7988f2f0b5a0004001838f00963cac2ad861b225e1e4c3cb87250ee23f3c084814919b2043474280331d5e44dc82290f70bfa36fc03f83d500a648946b14033831e4fb40f285550aae3ccc78d803328d63842086c03b031e3f7c7579045021905260848f3100060e3c89787990dde1e5c7e7878d0f261c740008c351872215c78d814b1d0a2abc0a492b71e4a44dc1158dbf07520ed40f2821b1e29052e0008003071e060c7ef8fc91d5e07e46b1807f00520272084cf3100060e3c89787990dde1e5c38b87930e4a1c740008e57222633640848eaf208a36fc0a68d6302962dac742414d805e408a0a5c18900a64894a4793268213000c1c7912f0f2e1c5c72b911319b21e343c9871d0c3616b40848e851c324adc0ac83451b7e3c6c02991428213395c8898cd90002000c1c7818920b202ec7e38d62817707a44fb404b9e5e012c9fd80011122358c7988003071e00a40a5819103ca3f82025cf2f1e620004001838f1cae012c66c81091ac600bc05d814b9d5e01fc04e86eb0e4a41149718dbf208644da05dc00300023cc4797804b19b204246b18195017636fc062814c8177065402980bb291e01da084c1951cae14f41c781091d5e052c6df90450e561b945bb814d9e4a0db403b414b8a7a014c9938765068a0d9c7928f1b16ee00d439f8314821330d461c81e900af021c026c4ed058d012e72b853d1e62012c6b18057009a3a1202bc001252e1c4c38e92c9256e08ac6df805f1e2901361ce8000809714f4798800100963abc0268e85226e013c2af902f02dd01368218dbf208a1ca438b860c809714f40008003071e30d461c81e900963a1494b87130e361c7437292b716ee40dc6df8f251e2a46f499083bd0579012e00081e903161bfa000cedd009a3c940a68f2b0296015c025810900060f8c76e862d071e0f144478f1b030a14d41a38e85042a1574757857d0d921e243c5871d0e7a05bc0008314829b05c40a5c04b16c2395c76e814d1e560134792804b00060e3c0a5414d9cae012c02b814d0376226a0a6cedd000604240258057009a3c940b68eaf07c60534742838f078a00dc78d81590f621c4c1a2879110dd05b60268f2500963b748ef83e2829b15843fa40578096042402b81bb25062d8202bc04d1e4a3b74798862500960424001805702e23cac0a68eaf0b620f8c1e2888f1e3606141a3853506d63a120a6c05700961bc40844057809a3c940258edd00060e3c72b80571e56052e0688d63078a02664098f1a80af395c0268f251dba3cc4025810900060e3c0688d63078a477c78d8eaf0f620d1411d404d8096000c1df8d631dba4f84025804d0376000c1df80991db90136025804d021200ec00183bf1ac60edc78d80311dba0e3c0a58f31005a3cac29a80571d5e01fc04e87430dda0d1437188551d0a277443740578212052c798804b00060efc6b180571db9052e025804d00060efc6b183b71e3600c41dd83ab1dba0e3c61a8c3902963abc0f88211057a4c849f0414b80fe3f9c04e404d8096000c1df92651ac60edc78d803102123b741c788850e321bbc458404b9dba012c79283e300963c9479781f51e5614cc76e8629009a0424001838f02962154742855d04d6032c0b98dbf1d5e07bc88b414b800605340dd84ed029505367978f310b5a012c0fa8f251dba3cac3148109009a000c1c7816d225e1e4c3b8814d1d0a3e1c2028784829b00ec0c2938880973cbc0fa8f2b0a663b74314804d0212000c1c7820f1ac6076c0258f3110aa3a142ae81731d5e015e89d93e080973cbc0018109009a07d41078d63029a3b740ed8f2b0c520e3c2d6855b225e1e4c38e87250ee2015c742821713ba2dac7c3816f1b7e3abc1ea804b0175015e01d8057030a01d20a6c1091dba199c0a6420f9e5e3cac1c783bd041e0894135c1bb0ae21fea112c5331dba18a41c788551d0a15740b98eaf042b07bc2b8420f9e5e3cac76e8f31041e3a1410a81bb0295085689787930e3a39fa107c03b00ae061403841f5809a05c63f18108805b0db4016404d9dba0134792817107c505ce2d7820f239e2dca0b8cedd009a3c94397810882db13c4792404d9e5e3b7472b81d500060e3c0b68d63041a00bc0268e8502e23cac31488a31f8e1c642d685af0dde3cc4757809d00f63ef2026c02f1dba075429e810900060e3c3b687130e361c943729289009905c69a48108809b030c5c0804d1d5d05b67978edd1cae075429e81090006) (ReplayFast.packedGroup 6 0x6d20bec63d02f901f603e817e8633122ca52417b82f63b5218bc34b0afe215a18acea524ba356a183c345086d05f62b0817c860b01547fd42bf893e12947f142b1897a4032147c4bd229109ae25f9170849b01842d142298a96400a111c27b1e45087e1118f19069a333a10ec21d043d088e1a3834919a5086e10d8f26843b088c6c9821d1b39088e11482231ced087e6dc8e7d043e3a82108c2111e3d08ee7508e4b03923c42115cb590ced08966de8cf703c2361210dce4f03923a9a10bcd850392367210ac43b2189084675281c91c99083e2e09134828f139c0a386d10d8507d608e8f9b010906ce509892a834b126c5a141a1873e1d0a0bfd3f51a8105ee0648da682e71a5424641718a4615a44bf416f837606ca0b6c845141a06e20b5c2bd10c10566092812d12c6283c32c8002810b04b4042414d914a1dfa042c0850005052e2b0854b0b4d00160028cd1019632020a4d14d0341051e02080a9023a4ed2084c06b169d03ae7db829681bb02a4979409da3ce11dc92c40578172015c803409988fe132436a408fa2be0d7c7ed407d80fa319c0618c8080f713e404683e900f6411c226848c80fb031c0668cf680f713e41f382bd13b101d607c806b12a5015e02d80b8809f1c1c27f404b9862308c2228bcc806b0d142184033868a0cb2002c0d3018e36ea001c12d023a134a000c0010066001400181fb0c76154480d402b838e0532001ce57000a00cc0008003071e00ac66c804b1e4a013c75780351ac600bc0e3814d0dda1c5c7b581590a6e3c6c795819506ce1eba01ad2c71d0a395c0fe93df1b7e015c795855d006a2a2c7dd40578c760422027c00500024a4c8ef889280970014019800100060e3c61a8c39076e0efc1dd8f1b1ac600b475781c7029a480c0ac402d8b6a18ec0f5879d22ba1abc04785e68057395c00080050006019c02b8e85005a3c940258eaf0056033c6b1402b80560e3c1e28f1b0a860d2418a873b0e3a03240278dbe80970014000929323be012a016c0671cae0014001838f076e0efc78d8d630a8600b475781c7029a480c94b402d800a000c1df8d6300024a4c01640579cae019c01980050b6a000431d80030ada379c307838100ae4a540c0905d04f609e41308f331c221e6c7824057800a00cc00183bf213a012e6b1802d90a636fa002c005000600040198f2f005a3cac0258d630a660e3c02b8cd9258e063c01d8e850aba01ec79283cd0c4e155c7e493ed03763abc2d78d190baa36fc3cb80530f1a01d41a2857c80f74b1c742818f0c8201ec6df807d1d5e16bc0e78d1880fb0794123407b87d6434202bc003000200cc797802d1e56012c6b182bf005a3cac001800100663cbc0258d63049a42d401940059cae000c00080331e5e00b4795804b1ac600bc0f0838f1fba1c4c38c871d0dde0274002807d1b7e42d479280cf19b24b1c86e8e848097012c72b81f900ae493c66c40578096395c0fc838f00ae3a1404c807b1e4902660288eaf071e0ee478d8951043e42d46df407b955e1e2c39e88571f3a3c6a02bc183253a36fc0649369048d012e0288eaf0b5e0e3c0e4804b19b24b1c742855d00a23abc0e485af0a6634646df8053244a0fac79286270baa1e5c3c6857a809714cc1c791130e321c6c3a086e510ae175478d862707723c92016c003000200cc0258e8500ae358c2b0863f1e5e01ec72b854b0322417c06e8eaf01323364016836707990266001838f005202643768fca81bb07942e08d3681330d147e78283019e3c6c1af8f2480f7000c000803300963a1402b8d630ac218fc797838f03c200bc7ee87190dde053404e8eaf00fa3e9c6df83eb215e3c941e680cf24f6336202bcf2f1122395c0288eaf039214f42b0863f00ae36fc3c887130c1a056466c8f1b032a0d9c2d2405780a23abc4488e5700ae33640ca8a9280af4a5c389871d009f013c02f8f15043a05aa028c5c10175012e0198561000218fc0018c351872062c96f817f0026018c03085a30a96023c82e8615048e02a410540338002000c1c78f310066012c2b78cd900a23cac02b8e8500f6358c0608dbf252644dc4a88f1b076e0afa03dc55b19b20e3c1df83c51e4a3c6c5a386210a6a15e442b4057800200cc025856f19b207ec0c1888f1ac6033c06e8f2480a3000401993d3009700cc79880010006395c03d80991e56012c74280511b7e4a4c75781c71ac60efc1e280351e4a3c6c3a08621068e1e3c70c40519cae0264795804b1d0a051c0198f310002000c1c78051256e1c7c39e80351ac605ec0178853018a3c941db8f1b060a0c6402b86e0806b14dc1c783bf078a3c9478d80351099012e79880991e56156c72b853700f600cc001838f00963abc0e38d63077e0f147928f1b0c4200d41a392508097395c025803300024a4c6df91df1ac6214c0c480dd018a3c9206ec647048d026603d8e57009600cc798800100060e3c32280991d0a03ac7579137038e358c1df83c51e4a3c6c06e8cd90213065412340dd8a8600d4027834915524ac204cd0431b7e026475781c71ac60efc79280c913d2336204cc64501b901ee72b803300060e3c0848f2b0a6e01ec75780991ac604360a69203252102661c783bf078a0264792407b9cae042402580331cae3cac29b8003071e477c7f68d6300f600bc303809c8213395c02580330002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc27086a50652427c39a8ed926b6199418793c30d7a1edc3e087bf017e1d443d483df0b9a47746bd8e21074233b4258806b019a030408090ed027217c448a914112310f7e48e813b15b10ca627085590af217342ea42f588e217aca23940e83930bd418e9111084a03b40e4857e85eb0c742738961094604ac09380ed059e072416f82f5213e1cd476c88ab278e19ac7f2800d04b608fca0f8c95194209b466642f589c213c42ac85d50b920bd44dc944d15390bd6a0f8077092211b417a86870651072618e9111084a139c4b084a30256049c08f80ed09ee0b6c238809b177e10cc24a89b91a7a0f7c9eb88ab278e348c004800b037a072405c94330c8e35ea1efca9907be2a72254cc8d18e508fe2cd823f251d124603b8cdf289a20ba236cce318e60e7c676444d8136510a219d41f23a10f5e1cf8ee485a703b418e83d71256138c7ed84a3024e04ac84f87351db219ac9e182d3278e3f9400680ed161e01ac6398ca1192a09b46668fcd20260b6c65881c708e10b4e0768b231fb610842168127213e199407682cf163e245c58d82d30162113421943d9922e285c58743d7859e03b4221857c863b050c07683d9167a2b6c354831d07ae2c5c035846d0932049c48f873522360b9c187870b0e221d243e692a5069d11b61ec831d162e01ac07683d716422cc4249831101de17bc3b187670b561ba41a7846d221d0c76273896127f22ce418e8b2a87bf0c44035847101360f7c883917319c50f7e035831118e643f46b543dd893201ac20690cc87b303b45908b3d05b611c404d80ed164211c42e982cf0ba204ac0938d7b22b6427a18ecadb167a0f7c48f40ed828603b215ac1a303cf1d744e340ed89ca18f425181270256444420e855d1f120e3c18e806b056a1a0c1ec80f90c8627b45928639260616c435186af12ca0edc64a8c7315aa33b42e580ed198608dc52640ed81da06ec16781e703ee32c46508fcb00fe09b4375900f23990f6648c864111c90ad67c4855d0c7a444420e84e50946049c18e806b023e0ff427b82cf07b20ad4299843b0c724c0c84f830f076e4e547cd83dd165a2b744f88ae50b450f7607c806b09320f7456a813b0b5a3dfa1eec9f1016217cc5728aa0856b139408f812b0c3213dc16782db08e2173c257863927ae124415a87fe87b3126448c89210ab20cd42f99303213e0c3c332834f0e8a0f643a3431da2220ff448a8b1101620c7458c868303461edc2d98ad1170a1c343ab88231626427c33287f709520f742fb8a488b67245458880b10c320b6c05e8a49049208dc6da431d81620c742f9844d05ce1e8c56886bb0b6518f62ae8f890d7e01ac20b86c90d8e18f433990b719de0e4c8c382fb1bb91b262728f89083a0e047ed8ce702560f2c01e87b28d8f157416786c70a6618e4093938b213d1b1e16782db08e212bc2728639024e1ac477f46bf9f122c5a31ec4e50c72049c3558efe8c7313dc7ed849b023e049c5ac83a9260515767c4855d0c722c5448e863d165227c459c85750d2b128c8b4464392aa27c231cc12708563f6c2ae940910da3e2431c8b1700d6190c59546399232245448d84050c71199e06180d11b9d190e058840519ce373c1c991868abb15744368b3b0aba444420e886d1f120b3c3218b1515b2247459482a904c60c8a321c4e50aba128c08f9111083a02d44368f8909ee0b3c43b8b15123a2ca42bc89f1087621442ba90f90d3d157659c842b1fb62cf416785d087b31d4c83f855d07b1190611b85f725c118f692c84771f5210747ed84e507023e249a0812b22d918e60778e1a8c1b01ac20b8ce68c0f450c88c45fd80b23ea22ead3f30a6a1afc3db87c102761ce44e38ad68af315e459d442f89be10ba2acc55912411746a268b308b670b6c23845a3970a2d742d145af89ee16ba2d8d02720c2169403945af884e4ef22d6c46b2419169602a80591f55168e205906a8b23454c3d1457d96465134495453d8826105c58745338a6614d2257c53d12422cb459980b10816265483e84af0f6d14f62be840b0a7915fe9f98b2312422b7459684e1021e11922aec4a920cd14ce9f9855d09e21b2c3e5870f0a66246488d8ad48a6714cc48d8b8515ad15f635285cf0aba1aec3d187a50ea6422483f86c7108611ac25484df07b22c922bdd1a120d115e6a268b2e8abb17cc29e455ba82e295a2acd44d123514f6a268b2489af135c552443585ce10d2248c43b092114d62998b3289e313c4299d3f320f913c648d82e715ad135e97288f6895b105c03582491975125615a8f0e891f17cc20586ba8917148429186b4889b102c8a9443783760b7a09bc4130ba204da051c38501464c3a21ac2e511c910ce3db8bda885f138449543e98196034462d43e7819e33d21f1c06b19090f5e58b840d164108b6113822d19450f561ea8dcd019e34021eac0c9018235c21d2c3a51a66032467943a58182033c6cf4269801a00fc134421f843e0e92073c09f1f32049407343c38a2e14842f643bb86d64c7a1dac4fb0da205aa1d2cf1d19a20d2c78b439d89da4faa1cdc30b061a4d521ccd29316aa16ec0a9908f11423f0a1c9c01323510dfe27690d286db021c8594021801e008407a436b8a9a36b21adc1e11ac509360c3854b00c7018c978417b8cae4d42002c00502f632d2031c56725a2018c126417f8376) (ReplayFast.packedGroup 6 0x41fc3ba80bf092e10643348a450d2e29a2334c0f9015e4d7c09c8af109661c1a21cd05d009d0b5e21d82dd0ab20bbc27d811523461abc16b93a7141a50ac21c81af01e6040428b89f28c7b1aa44894533a5de4d5ca68404f8286013a258cf832155103e11b85f5081d013e31e84b1009e14ca225c66901de112a299cac90d4a240451782e9015e534438887cd20d214ca20ac4eb082a50b2299c5bf048202bc17494d10e221f343858749107220f441f883b29aa4f243658ab908c211ac33f867d0bf22afc2998ab1155610341a84415812e5054980404f89b618f425882dd009e1a9424b85030eea1de48448749214a1c542df93fd05c20a4c365867b08de11ac33f867d211a1c644708a27064e105403590ab14520d3c074830f06224c145164719892e140c3bc87490eea217c2fc87d70faa23e420a835180d60d44420834e8e2b136c24b85030d4a1c5447087c31446001c4038a288e2b106426d84970a061dec3d48779214a1dd48448a65046e17d409f80db21da44b447a88fd11f611bc27680a9141a441407490ab11f104fe20c86a5210a255a027c63d120e28d4057804f0e2a16fa027c0f905ba4ff41708327027e013c55a471581f202bc26d84191ee61eac3ba8a97017e001c09c8817156914264d293710a12265a389d0ab14b51c1e2e68a788d13136c84b892b100e2e0a31ec2dd096241c434484b10d0641c427d870709d6127c7ca9065266a1a7c3328497287a1dd405f8a8711ea288c41880af0c7a471a383c4b120e2125ca1e87750eee02fc2c089c7145a23fc9af8a8e895350cc25480c7019a340a258cac70962241424b943d159e1dd229ac0a90e2649d2258cac70e0e12c424b943d0eea02fc29a890485db4bbc176813e8e27178413545358a6a2a52383d033158e136c28187770b02271c56046f185d24eba377c6271dad1b968548f710b291b8e2c489a08dc345bc34f46c998b231042228bd88d8f09d4711425386160c241b7411982320de408b80250592094c89846c19fe616b2152cb87128e2c1453f82e32845084e132821305491afea33815d02b64aba35ed07521551aee34284a521210bb652080af12190b5e16b82ed0d5e1752354d20112851a5e2e685008d132a44331c2d1000115e620885788c833acc783463d85c2534231cc4a1265112be7c4842b0bc2139484541198232006c25745f7938e29d22f7d42d1356011410145eb933a29822f4c85f22cd175600f80130016006c2d644b189d60bb48d189eb264a03c425845d19f6e3e4489845cb849e20422d9c259215116c64f98f68840f1a1c10345ada8ce40f2192c49701f20c9484b45998792477c1e5457f83b63b522bec94b1506217c5c64579883224ba2aec2d727f9156e478894f01b624e2299c4230a65156612093588a6b4d7c5194533a11a166457544f38bea44b206dc0b301b513c611b896889df186c77544b188f21a2491144af835a1dca204c4152211036e20485fb01b5081e1038298892b478c3b9449188024efa232c6190ab50f7e23f83de87b7076c1ed41a589c60692047c08f1fc903f607e947088b70f142f4443389f24d821fdc23315cd0f7e239869687b7344c5da429585de0a521ecc1cf0fb10f5e2619192867b14b4331431d89c63bfa16fc0571db90b6e3f8918485a717ec97042b59776270a136d2532366496c8d8425d9a5a3a5492542498ada194a11fc4db210103b626d80ec840f10ec24f8e40820313b487240ed9e06489a02bc14300ad01ee05988ea80af03b412e807b047e0f5c888805702020b3c217820701f209b42e68249056a2c4c56b810f1f02293a15ac9c70cd227b43b0806b0f7a116c568424989ce0404095811f0d06128c07684f705b60924238426d94e6220c5974207885e2474a20826d123501ee12e80ed2222015c11f84310946040496b84e70256049c341843b1f2a4c0c84f93c709de0c247f2866b001e0b7c8c79165184e4c7c26686ad067a0fec03d805f040d08fe273810104ba049c076911107fa4fe4251823f056a1a0c981835f0d3d0ad6341842f056a02d434180f90d2a167c4c280b106fa44cc35186af08be51dc23242b596360ad4495423f859e03b4080825d0946444402b8127123a245ca2084e104da246c981835f047d09b64e386690ec223dc3de905d063a1b0211fc1010d2a09720e4c4a30d3d015e273810104ba049c88883fd09461a0c07684f72812258405a81c908763e54981909f278e3f94335800b001e0034a0280571f0a259411f82fb1156507c63b8c7504da31fa0e4c4a328120b4c34180f907b2190c03581c887b32c4c15a8b1085a70f5c169891484bb0974273810101da13dc21d8fdb0936047c09392330a46149c34486ab0daa134c1f290a1001613cca36425d820203b4167825d216e2cc459c8b2109ba271c2e6876115461ef482e86c10d4e2b6a12ec4e7020203b44b08aa32812417458b8b2b123e09741eb42d380d60b4a1ebc3d912550ca66a883d71df10c7635389088203050c0804249849208e430c809b27822eb47fb8e5485eb3104629839f177d09760358335016209741ed8ad685a7126497389191236518c83d89c6839327b4592410185a6072418e84a309ce04ac093811f222203b427b82cf05ea0b6c0808b3b0a6a17342bf87351db24d6c21093c3155a2c62080c4a307fa)) (q (ReplayFast.packedGroup 6 0x1eb484485810e0644b44e3846f08c224f40838851063619ac0338b45226104fe276894507fa105c2058923126a08bc81c948f218e153436f867681ef0bbc02782a500ea209407b813f129a1a94477849709b6140c3bb85810eea422439882dd138e24fc103890f05ca0b4454386cb0427084c8d7420786420dec11e88c2827f013c412849709b6140c3bb907f0b021d3c2bc8687027e1a9410388e90b9a271c28086b911d6238c332849f082a4c6434e80f3227e22d2103c6a5092e136c281877b0f521ddc2c0877521120b7453285f5081e1b2c48582e1138e24ac45e8321047a0d3a09fc49709b6140c3bb85810e9e15e449985cd138e14044a18913082a0dec11e88c681ef0bbc1528075092e136c2818779214a1ddc83f85810eea42241c78825037604fc477894d0fd61fbc35280db138e24dc49f80f7121e0b9450882d1150e1b2c33f867d0a2a210a07bc851093e10ec3f684ed022a283421980e9045e03dc8558924827f125c26d85030eea422416e813f040e08dc17682e105ae08f445b42eda35e0b44768891285af0b741814207892e136c28187770b02271c3bc88e311d62a1c24f86651fa614e422b80e9061e1024473413f892e136c2818779214a1ddc2c0804f104a0b741758115141a03a4a01823d027e01dc45d81071746271c07b8207117d0aa61758eb50d0e08dc2fa86310b92082410681af035a01147db82991ed22db4070824f13e6304c07a851726cd0a9603a804f128e252c152894f11e229944889403047a2312152c04f00ea252c4a384191ee61ddc2c0877b0f520a9448882a91262173424b85008553013c03a894b128e3dcc3bb85810ef61ea4152891109da02a44a3894b1ee61de48528749092e1064280877d150e17244a0866508ae249c5f294b72216254a152d42b11e217c411b89c721da250416b8930827f0baca01823d0b963ad425286bb1ea244c209ec0f913fd042627580a5024a51b206ac0a5281501d606a80f9027e013c16e8295021209048e493fd28060b8417687090e161c44399858120fe42943e6813d0d4a43bc36584610be20a948e480f9138e01d424f89b913261fe40004075885e2d2c57e80750fed0a9612082dd01522afc2f080bd0c9a08343f184a8827b03e45838b530d4e043c42d410985ba013c14a80f9027e04f465282ed0e121c2c388873320fe42943e682a50d4a1b2c154906902122c0c5b282d10a650aa65208a7d05a20aa48d782650955042635286cb0be243bc23080f907c241a45818b6f021e27f4a478108854b2a045c48b07046e079e16891ae827b0b7402780d5052a209409f82a5027a079c190837b047a25c442f87a30a110dee17582dd069d0c8624f84eb05d63ad408a82dd06424c047e9942d0b96154c052809f22623edc29085b0869f13ac23441e78d4a079c5338a7d14ea173422541e781f227ec42f87110eba1f3483489c716f504f6152804f05d63ad408a82dd01aa0a544128687027e06ec1c78a0d027a08f42e581e708862144079906525fe44c422a86bb00ee264c6508acd19c5079e7ec91f3016e25c405782e91b8504f650680a91d6a0454343813d01d23f648f980b7069e29f45bd885f03cd0d3e07c86f10bee1d743b380bf0ea61ba442e871314dd0a9609f82dd009e0a542be823d135104f642880f101e604f47f9933d0b5a06b41c280950d661ac41bc80bd22c205d4117911d033d04f605484ed0b9621cc2f740d581f204fc27a8a7f015e10e458286a7021e0b8c9af870b0e1a1c443a486f50f9a0a945c5911f07c204f4365846108d6119c5b88b870be22afc5b384e1096a0dec9438b5100d610341a7839701a90a9609f8439160a013c16e855905a20a9221cc13f14fe03e421c8b8b0d4a447c4fd885f07c2118438886fb0eba1edc5b887cd20d22e1c55f8b6709c2271c5be91c300ce01ac4d3924116a114ce15484e104ca1fda0b4c16901ee0a5a234c12501e203cc2e8413f827e0bbc26d804f05ba425c3ba87770b0211a419385330d4a1f0c42f8a3b138e298451f85cd12ce127c4dc8a428a67136c84b8775017e2bcc2ae93fd05c214ca2aec4db212e1ddc83f855d148e4f44542455d89b6425c3ba80bf01f202bc9af8139102e2c2a234c4db212e1ddc2c08775009e1a1c16e82eb000e157475a88250bd61a9442f8669138e298453b85c908d225ca334c4db212e1dd442f86a5000e41dc33484db05d63ad400390970d0e0b7453085c90b9a11a44b6466989b6425c403892a8bd70bac2ae800709b6425c3bb85810e9e1a1c16e85eb14d62a144e384110b9a29ec530841512ee1a8c07980f10d8117ae26d82eb1d6a157400390970eee16043ba80bf01f21a1c16e80af027212cc2f589c714c22e0c2e489ad08d308f423445eb89b6425c3ba80bf01f202bc09c84b305d6157400387810df21ddc2c082dd08324e9404b89c70d1213aca1680f301e2174411e85ea8ba3127c75a8687247a2d8c8048ff3004a1afc0d6939f041111a67f98321024a504c99e4321893e13ac75a8115260250b47e98aff0642029404f866b0ba104fe17784db08d204fc120857da806013a09fc69709b6425c3ba82ef009e15f409f823d280619a209fc975027e26ba34bc32705df013c16e829585de0c0c11e82948cd3136c84b8775017e19a4584935f150519a626d90970eee) (ReplayFast.packedGroup 6 0x1a3c5124023809e09b40034019824620a40918825016a2fdc3e984a324b206d418480192832008c96b88650fba21a403580af0b9a32220dac02310f5058e1a38cdc8033128c05a8011003201c403984210b3e094a091c023028903fe0ef8e3e8047013c00380110a52008c00f851d003203fc09192f90602058c7df85e71fd20d3a0b1c301009e02d427c830900220c34294852d087a147435a82430006058c13a85ed0bce13b450f412381fe41c412180ff009e41c40918b0d09da091c05a830906161c8431d94a882470b64027830900220c34294851d0486058c13a85ed0bce13b432383ca81ff013c0088529003e08c407f80ab036a013c00380110a3a3fa45ff40ff81fe41c411740ff846213b455d804f000e02d427c80110046007c28e801925f20ad407f81231fd2389215ac4ed061a08c400c801f157602d427c843d061602dc15a916b00050ad62768231157604ac1814231809e02d4294830b003e147400c85ed0bce469c05b82308487090c41242758a52007c0da8156841332ac1048006847b0dec3fd8e9b039a3be2118c0b5112e107c1cd422f816a2094109c41f1059082e1df943682af082c0ab800681db384c13a8f1281b728dc96d8908800f001c10989e50462125ca1e8775017e001c46e935f1381001e10984710462036c26d8007092e50f43bb907f094e127c07689e70fee1994a0640ed81b608c4167822f0cca03b4404880b14be2712117c49f210d084e11884fd01b60b640a2413996b247ca06dc471094e13ac21d8007045e036c46f80f904260bac08a823100f2282c51084ff0eea02fc37f81e72732298425986a302720b2c9758fb2845f084c06d82f128564e9c2e084a7087613ac427421381b611c4109822f0f9e1f442538a5f11b908be1178231092e036c2388213287a1dd405f935f13821f4c4028a5f094d08be25380db08e2202c404821314be2792109c00711be279c11882b51461036e11884fd028a036c11884971196271403c89cb21e626c206dc00713ae41c44ea40078462001c24b84a709d650f43bc88dd093e08f406d8665213241b40748127061e42a420486ff11a2115c81d90390d0216f206dc0070462125c352823f04260c9c46d88c90462001c24b943d0ef242943ba908909b6129c06d84f311aa11bc11787f900d62342193c4a7000e08c424b8213150e233408a84db0f9e1f4495088d501b62322109c231000e125c352823f059e2a1c466943d0eee41fc26d86b9094e237424f84fd028a234c208932304261a1c17581e70d3e0c0c32486ce8427232c003c2310d8a001c1098397064e08c426d87c3212e1dd442f89b304621a9437f8665092e08fc16784db212e29843ba84a709d6127c11e8115026a09cc12f840f23ca3922207c85f094e079c20785cd137d0e5e11886c5064e129c2758213093e426498c80470dfe44fc34c4213846201e450485e91381001e3528231094e13ac092800721323f5424f8212800f08c4092841509b61f0c352800713ca01e484b89db15fe0e5c53085cd2392278a003c23108e2049420a8007161a2c0408e81250256129c275844f0aa6010c57f93730156006c217866b08661aec7d04433823a04ac12c82eb05961aec1bc442fa446461432d8fa0882b1a9425384eb046214fc9808213940201ac109440f90be26da1cbd09304633ddc23888d9072e28741188a1a872f129c406880f13a2297c50d423193a2129c118847105a227841758397081e19b416789bd05d23852207c0f903ce28642bd89bc872f08c423882d113c20bac24f84eb047a09cc13b936f1cb508c6238823105b20002118c9e10d4a446c38887cd0dfe079c50c8957137905a605785f520d21f243e5872d0e1e08c40b489fa857f08cc15f82d686f71fec0df81d91d890d3e702834f1cde0734718434f838a077c76243218816101458a42ef82a64762176cac31df63d843168f5885bb0b747738eef0c3a3bc216ec2dd0c4e188477a42dd89de3ba216bcf4f0c4a18ac7ae42bf8c4618b47aa42a997da30645e042a5839a360214ac29519e2078c6c5429583be077467f429387060f3a120c1cf1d3508f67ce90168427125c26d832504ea09f411f4207880212442f987a30c5d068633587e0827f1a1496640f78a76068203ad44f29a1013e0a1813f009e01d407b82dd27fa0bac331890c83cf127c4dc413f809e0b7407b824100ea04fc9fe82e105d6472426d9359092e140c3ba8777211241fc0f3859b1372464424f86650c7a1a9436591cb0d71079e26d84970a061de485288bb0002231c149846f0ff104fe03a804f027e24c416e80f704824d644a786a511e2125c27f87750e6242240f382e105d61b2c48882d104262a1a0f3c0f704820b5a09fc0f709b6013c16e80a9048217841068209157e13b49ac80750ab64ff417585c507a20afc4dc8ffc81ef01d402780f7027e251449685cd05ba0a544a486a50826138447682370bea18c446b87a4827f03dc03a813f047a230209fc075009e03dc4a288ed046e0b7409f82e105d6079c486413f809e01d407b894505ba0a9414a894911da17d411b80a90fd21a1c460813f05da045450680e905521e8c3d690890e0644b423790ab124640e42cf820685db243465282d11da5081e25282dd128a0a544a485f501521fa43f38115141a03a415487a30f4a))) (q (q (ReplayFast.packedGroup 6 0x3f1223dc1bb1f8111c60dd8fa488df176c00342018402001a0fdc1fb000d056e0ad800688d306ec7f441f783ee001a0f7c1ef000d07e60fc800683fb07f400340a98152001a052c0a5000d07c60f8800683db07b400341e583ca001a0f5c1eb000d07a60f48006835f06bc003409f813e001a122c1bb048906c60dd81b088cf1784003445f837617b20dbc1bb036d0836106800688bb178c003415d82ba001a22bc5df000d080e1018006889f06ec2f342c783760b1a0d6c1ad000d10f6207869c837b2fec21e81bf037a2f8a21ecc01038a2f7a21cc43d08723bba21ec1bf03b23afa21cc1cd1d2510d678f8e4d03aa3b5206ac04f01aa001a219c5c105c903560f08de88023004406a42ef80220bba217c0110b5d039e00880e6877700441dd41478022051a1bfc01106fd108e008924281d70044075441f80224c7a20dc0111c8d10560089124882300449b3440f8022428a204c0110bfd0fee00885d887b7004496743d78022471a1d3c01112b50e8e008845e873700444434397802222ca1c8c011290d0dee00889f286f3004499e435b80223eda1acc01122c10cb600886c2822f004408b4329802246d2193c011231d0c9600887b4861b0044847430b8022426a184c0111fad0c0e0088f9885d700441bc42e780223e82172c0110a6100960088024859f147ca2a42b5856a39940e28ebe856b077c0e68e2c84eb013c927426d837e325a0b4c1691a41069e1e1841a82330464372859521523db4358848501c203d408a8b59034e04948de815682331b942ca90a901c23db435880f509d6121408a8b5908f648dc0278119075214340a2422384da088c726426d84e609dc7304119802200742ca90a91eda146c29186e5034e1ac424280e101ea04545ac85a102ae0adc08c805500c20834027847b246e0cb4444826d21c2108c393426d8022069c2ca90a91eda146c37286b1090a038407a811516b216840ab888908f648dc196801d0a460adc08c8055041a13ac027826d09120ddc7c7863f06b205143618aa2834f004400e86e50b2a42a40708f6d0d6203d4275826d090a04545ac847b246e149c291851b09121204382918d04ea17b49bb81a70b42080c15b8889023242e421180550c6e0dda0d3c647034d09d6293851b009e17b2136c011090a120402d81171f5e0092133c43527fe24820f9c2d903e5094e5fd8c1703822efa11fd249174d08c67478390845f15b46f3421d802243242f3852b0b6a4c7a0d9c1b31cae348c0f18e6e836706cc1ad8f2e8367077c0ee8d7a82cf013c0b341ab835606cc13183db1bd906ce7468d2e835734240e181cf04c634fa0a6c0fb04c608fa097c52727224c1433b411f846209f41318f0a81f73b346ab81c11d39006600c83a701f6013c16c81271c4209f41318f671f823c3207dc30105fa00641d3804f000e0b640958127025e047c1179387241e1a3c35580fb22ae3a640a6936b035606cc684411f85fa0064027800705b2047c73d822e823f013c003830102560b6410e811f025e049c17e80191f3a0e9c12981c303b62f045df8d3d1a223f140d984d327164daa129c3291dbe24c41738b688487098c6ab423f9a1237d2118ce1f04ca381a0e9cd171d9a074c6ab422f8b9e16fa00cc12b0031078690a8d0482d305a40f08ef703a605a2099c13317c22eaa00cc3a7003106ce02780ef036508762e985cf15dd084e68b82631bd108165ef8b79175105a66bc81d51a9d04e62238e3d02620fea081c3d720ad007609c87db0272007426d887d029e05440b480e9212e0c943bc80670e9242943fe819d0aea166c2cf88770206218a0b4c497029e0554102844710660b3c3328eb505c22fe411f40218d5e51d200ec13910e20074273816904261a0c88883fd045e08740b48057027208c4010421d89462584212821c8463219c27380570a56054c0a7851f10ee17942e68157012e0494400873527f20c3c43583a303461d32117c4a3084e107410ec8630c8621aa109c0570a5e053c28f81550ce242a20b4c1390fb5007609c8213045e08c41218057029e055400e8b490272015ca3a887d043a008426684e709ee054c0a7851f08aa05a487a8159048f191c0ab41698fb6015ca33823302aa21dc40c82f9159605a210ec057029e055485440218a5e147c010401d80ae0bdc40c87db02a6053c00e815102aa005c05b80af043a361c1338db6848704e44404231827222040a98155045e015c17082c50272211c17288188427084c117c13910e1084e0a9814f00ae139c0af81b5024a38ec297852b0a3e19dc50783c508b63f6c21685e4804319dc0108e3a840b053c0aa8b48836b054c0a793b723f6001a0afc2051c4a001a09cc13902be013c0038153029e055412e81311699057e1808139809e001c16a814f02aa395c1308f04816b3f144cf8139036102ae28b9238804712f490d401f82c2057c020820880330c0401140118032004436d88a909b64c5424e888d061213ac9f2845d01d21fcc03583248023006443f804f0022001c294851d0bce14b400c866f003e00642e788ac803f429c7b34011809e006428e80b5002214a400f81b50846084c05585ed045e22620dac2130462013c00380110a52007c28e80ab0bda006418488a7036a2262118c019111908be18486088427084c05a41b5813635a2091c2e10dae) (ReplayFast.packedGroup 6 0x2c5ca048b2b080a42b423c842b00ae247c2f580b1034636ec37980d903ae2b122f5d409017914d6032802489d702a423384eb10363f8c106453380ae165439a86728a273ff48e0869689d702a423383cc814742b4250849b08f210ac02b84eb0a6602a42fb8467014614d42668383079a011c1538fe318060cbc0ab864b0a2e185c28986d689d742b424d84a108e6050c272842b00ae13dc12284eb245e17ac02691fa89d7050c122842b09d6223c06e865489d7015c0a1824509d638ba124c567049119c632b86708bd7125c34b45cb8586516a2bec57d17be2f9c0ec8be28afb15f40e881df181d15f661581d5180114b65f88bf30d6e2fba277c4c9098e1afc6258c2889d713dc043842b09ca14c42cc8043009a05fc28c886d08760cbc0a184a723be2c744c5431799b233bc35b8cec85fb14c42778a2a8487034c67382fd0485042624d8108856714c4163847d0bd5090e1f38c7c843302940ad820c836f06dc77440d38432034a0c0c2430566060464c42b383aa076464d4243997e32740e88cd4836f077c71b41ab930210344c1418183be32d20a6c5cb03e104be6b781d91a8d045e1fc83f708ee285207dc19504950176041805d0049009e08b82cc802312cc2aa852f0ab617948df803b025e06dc4b18027056626d432c80fb030205346498b9100221b3a0c0cdff03020b3c30c859b071e13aa0a6c4b3025e0acca0389b50a4e14bc00585e5029a14b4121414d856626d4a03812f0bca12cc0a6838f035505360db855b0b36186407d812f237e12cc0a68e17062e38720a6c1b70ab6166c30c80fb056626d432c80270aaa258c8df85e50966053418b8bd11a1607040088df0829b03ec15989b50cb2009c2aa89630bca12cc3608bd5002103ee15989b50a4e501c097852f00161794131814d0a5a05fc07d414d8966156c8df812f036e0acca0389b504c605342be85e50db606ae16780cd03551b6e2ad81b70b3646fc159940704c605342f286de8afb3b347648181059e18642cd838f062e3b2a0a6c2b3280e14bc01d814d19650ace8b181b6829b009c2aa8963025e14bc01d85e5280e26d46648b9718ca19640e08ca900230acc00884d2804f06dc2ad852f0076009c00591bf0bca12cc2aa84bb0d6a15f40a68181059e166c1c783ab0db6098c36f8ce71966331c6628c6524c2070466584ef19511b7e131838f0c321b7c76583171d911b7e30c838f019a355418b8d528db7156c297803b036e12cc8df814d0302166c25d857d059e0eac1c786190016179432984ef09d61b0436783171be2070468546cf991e070462e46c19be6070468644eb9bfa324418b8dfa85fb079c8f78ce6829b12ec2aa84b3237e1ad409785e50a6205320dbc5e509664de417e8aa3036e13ac36181c11bee098c74f42fda37e12cc339930326f20bf49cb424382fe05320d5c2431a1d04be0d5852f001604ba0d5c5c90bca12cc2aa81ab0966196c8df86c08d8735641318d108d8326d498293508d7f312462384d289ab302c60684d287d334f40e18d7a836f14bc00591bf0966155416c81b6825f46fc2598555025e05fa008c4b3237e0604297803b001200442ad42fd80ae0bf40a241e7a3de0fa20c0c6bf0ed2182426a8068802312dc276857900220b3c1e1930d00d2079c0c044338ac210ca35fd3910a590ffe1ff8f468d770f941c646078a620f3a256c23909ca0d141c0841d095a17f62fe860700e517f602985fc8d4f185436645118aaa1b821f3c0cb018a318a10cc0c90d4d034e10c80d307cd06a69658c3a805f013c2c8402b805e01fc01586ed0dd61c5c3928f6b0a2206a235ac65b141d09be7a28e5d04de3c1a359c2d90ba5042e08582968b23015c0a2448f8816164424746a9a37e0f420dbc12f036d1a9e8f782190182351a351c54b0aba153410446438aa2113a16ec5510c850b5e69d8ef7039e353a15fc2dd057e18a416b4215881e085234bc16107991a268df83c88ceb356468882711af919a608a83908cc7127c9ad41bb837640fa05ac1bb0169190e0dd901a859f06ec8ac421d837608720d3c1bb059d007e0dd801e820706ec0d340118376040a003c011000d0bbe17780068213042400345358a6a001a2f7c5ef000d12be25780068bab1754003404f809e001a1e1c1bb078518f60dd89f4892b06ec24a463183764322256c1bb0959039e07380068147028c003462f837630b21b6c1bb06d918260dd904c809b06ec026416d82da001a301c1bb27ad17fe0dd8fec8bef4c3c00345eda65a001a0ccc1bb033117ae0dd917c8bd306ec83745e783761f92203c1bb080d17960dd922a8bc706ec7b745e1837645722efc1bb2451176e0dd92708bb306ec84a45d383764bd22e8c1bb0c05172e0dd93b88b7b06eca0e43fb87f6001a2d8c1bb28d516be0dd8fe08b5b06ec85e4581837620822bec1bb22ad15e60dd915a8ae306ec8d2455d837641e22adc1bb1ffd15660dd86748a9b06ec8dc453f8376229229dc1bb133d14ce55f80068a6306ec8de452f837647da296c1bb21f514a650680068a3b50b4003451583763eca284c1bb2499140e0dd879c8a0306ec9b944fd83764bb227ad275000d13ce0dd911689df06ec7de44eb837639b20b0c1bb02c1136e0dd922c896b06ec99044b3837647e2255c1bb220d129e0dd8570892f06ec7e444858376)) (q (ReplayFast.packedGroup 6 0x1ab41ac946527cd07de25186830d3e028c8b290631bc507be05184bd15c245920e3c0f9096253420b3c4a325ee1a0c93c89628217128c341927901460872082c5cb01ef17042da815e81af02a41e840a3803a071a04fd083268e3e3a025c053004900c638885f117e900a601483010052132c264843f088211fc24082ff00620b2c1648fdf05320962018c4b9099600a4027816700622fec09a8509056900c60188125013d00c613a8029809607e48d5804b025600a421d804b03f222440208097006208cc00c8fe3029e131c23f84b908e604946af80a3039a2fec7ef808729960a941e480ad07fa035ca2b86f500ba1a7c3bd90330a0a2df2051c04b024a00c45ce810517ad012e00c843b1fc600c4014843b098e12e41e882f5125500c602584cb097200c49d9404b83fe130c5ec827d18b100a6014804b098610ec00c8fe30d91027e5ec81051741012e01480318a1207ea014c43b08824e6c014809f087600647f180a303f200c42a6804b0a32073405d8bfa814737bc014c09f005210ec00c8fe3087e110423f848103ee04ac80982ad04b22fec14c81cf03062edc5d2855b088a2ef204fc029087600647f18329280e30f2018c5e503f100a6629843b00323f8c25a802903063f7c5fd80a3056a03dca32809f0062308c12f8c1c8063060ca328fdf17f600c41cf82810542306a07bcfdf17f6060c6f780a383ee16c4a1c81cf0dbd00a60518127052e12d41898e51013e079421d80191fc62fec07b807f03de14b4141810b157a00a425c84cb03ca2fec00c834b06920a042778c25185e064432482288627028c25a852f0966027c0f182a184ca30c214bc0a3098e12e421d80191fc612d41e8818f0b6240540c7829728ca10ec00c8fe303ca2fec07b831306220a84140809e8543519421d80191fc61f8c1ec428180fe3f2c375872505020a8435b8c20852f519421d80191fc6042a051c4b9096a132c05184b5098e12e421d80191fc60f4414b81f71bdd0a5e23f8481052e15742b880ef087600647f18bcf17a62e3c1cf834b154d15c60778ba48a5f306c0f18bb0896b053c26584c9008212d49ed812b059a0b247ef808700be0a9225ac125096a2fec0fc8041087600647f185710a5e30f22b8c1f9025607342e344b583f201040a78fdf010e1e5425a85190ae20a922e3c1f9008210ec00c8fe30a5e012a15ac2b51856073c5d940198032171c8df802e8b8f00648df8019009210ec8af84cb088203d427a428397322e7a07bc283184603dc5d942838d6e30fc1418bbc87b311fc239869d18462ecc1cf899a856b07340e58bb8850700c41cf83d9050507be04f839f021730fc35b8c22813f2ecc35b8bbc8033027c0f78329003200ec2e3852f12f21ba43728ba504fa2ef200cc47308fa0dd4194809f056a132c23f8481097204d42e385af0bbe16742cf80191546042c42446e997ae09f462846e583b62f2c13e8c148dbf2e945de82711761171e25c809f09960ca40178134865310ec220939a83df10ec220939b08fa11cc0f7837506e219242ae8191009e092a07bc07f01ed07be04f84cb0972028e80a8134813f11f4239809f112207e48d58374813f0ad404f80a3009d027e8f58041029e1324263843f08fa11cc36f837506e22b7c2a58329030e15340f785c7216a027c15246df856a11cc3f180a3029e0104220847f013e00949c993c51315028ea65812b01450ad60a7844108e61b9436f8041238215342a5939305691b7e37286df0852131c23e84b908e60f444bc803b06ea157444f82528dcb132c01784f5008a132c3dc84f48dbf131c23e84b908e60f241e5837106de13f410046db83221a7a367c6cf1a710a5669a82951ab91b3e6a681bf1ac11b065f58bed09a51a2676a81dd1c6d09b62ca80e12151036606c81d104da32622d0c12b0b410aee4bc868885730aec15c902c856b0284012423b8476085c8fa82b48d5336946d086211b3d185e29885fd0d5114d628c854c854b120423e84410a6908ee30b823a842f4cdc10b81df0549084610886c1039a077c71546c19d76071472f42a5854a4cda35fcd6f03963aea34bc6971a6a078c75f4697839a072c6ba453b8366174c1a742b5a33624ec05988f284370ad410d4247848e13aa14ac1bf1a9106c60e68d7a812314c429d80910361089614a8224801b006c00682aa8bd717ac71746178c2e07340e28e588c2f38a40ef8eb08bfb17fc00588268bef16bc0b0864c8bd708f48f592b2874f38bc2a692b2838f1a0c27384a321ea0e9c34f40a3837a47ac051410981520422015c1c7005504360e3810c887b007421e4269808209a22e5d26f02bd079e1fe81e687cf03241f344338cc2172a0f6c153086506ee0dd81ec89d747ec10144af82aa196c1724147829e051a215c01d0f75040695f810083eb04b40fa40e7814a039a1ffc31107fd08364d1820c87c3222416042d385f2437a06cd2bd1931028e5fd80a3037e073460740a39802070c615405d9f12036421582d30702139402b8fdb0a1a027423b8fa9268202241f783e109e645b402e80a3095e1c847f1834e895f18ec31b819e85a70e0427285fc81b303644368f8907c2050c58b8b3d1656295411a82d287c310ac7ed80d9095e206c05141a38d4a03e41f040d988563f6c272896100ae036427580a281b313944b0886d0286) (q (ReplayFast.packedGroup 6 0xfe7f2915f007e40720b7c0111e5d051e008814724a905860089264828f00440fb81d103ae346a09cc0111c5d04ae008843f037a054c2dd82e4824f00741724121802208f208fc011010602d404384710a62059c00180f780223152048c4bf0996045404840b580220d3a041c011036500be0178ec503c634f2017c1cb036100462c8811f012e00bc2c8804f01060c04008408381060c042c84083823e025c2c8804f016a03dc284808302423b1a041c591009e09f4041411f825604e46be8127023d04e609581390b2200be180802e827316440278147025612cc23d86c282630d2c760412183823bf2041d23b0106380c0e081c32422047a041c147016a09f413d82651bee38c42f18e9e809700dc041804a805f02d412e802e823f09f468840f7816a03dc77c82411aa101f603e8f611ebe187c77940e59f9a509a06ac58d14724cfa05ac02f028e08142c881f30d66047c16c8485016a1a640b08131027102d605a801105b2121435987c704ae17a432d80e501aa14fca2d822b04f22f8411f40b580220b6435981d317d2048405a411f8d66047c16c939102dd047e093811f03c2097a0b0c407023d051e16c8590828713b430b407d95ca3be430d86291df5015e76a92c11db500fe23c917a803f017425180a30286015c00f803f00fa297400684250c8e09142d6811d13720be40a387730475051e2e98087092901f601f8143003e015c40f9111017a191c17d8224807f007c02b9265054a007c02b8199007e01f42ca865b169101f61528199008600dc0a3801f0286015c03e8161283e060203ec2a500fa110c02e84a30b7601a422f82690d0e49e2152c07d0886007c02e805709d6057c1678069055901f600f805d003a015c03e82cf07860a942a782e50b7613ac198927708b50a9602e807d059e007c2518057054a13ac156806909c649a2156c12500ae1652006c05d00190a9603e85bb054909a602b8269033101f600f805702be08340cc803f008601f20ccc05d0a0101f600f81610e6a01f20b0c05702be128c2cd89b9033101f602b820d02be01741b68181028e20ba00fc4a30286015c30185db055e16bc0b091c1055a193400f84f300f90abe30184a3055d01f616a807c855f166c370855523210ab6122855d0a220a12152c05d06d6117a150c67309461b8214bc5bb089d0a5618a86bf03c60734699428583221a62141c0c11b9d058e0b18ce71e6a0d2c79d416382c6336c1a68f3682c70d240b14281810e013213fcc110afa013213ac58f09b109c60eb8c6e84db07640f18c6284c73a440e68ed484c308a421c81d9039a189c7484229845218ac37742299e3a18a476a41bb852a47fc94d413389da166208fc011023e06ec00881331a0d087601d8978839f32b40e78c6a842735bc6b6861b1ae104ce13e813283770abc0dd4169822a13b420d413182d207849e5866104f604c20f0c1e104fa08a46ef41339a760b5c09990e683b7076c7fe41e1850a07820edc59f1fc5047e08f867503b608720e9c1d324e5035e27680d681ef08cc8d982130466076c0eb81c11e5e3b140088f6704c2011444580f684c3076c0eb8f2f046600447b381c11d8a11a428d8a0304ca3c32109c3e91af607646b180111afa084c234851b140609946ac4213808a222c33a42078d4a173410341d38426075413081d284bf04ac0b442299a0a076c6f2421d843a09f41318ece843b38041328df8826707040ed8132840b0c0421b41339d8609f40938df4826304c41028132842b0074335866d042a0d04172420f85c21b74512420b8a82150c7a4420384ce036a0ffc3bf0ed106de21a81b703b2074472f41f78d12351a0f7c3211652105c58841df89ce52ca096c0410c7902160968ff7205a02120becb0f08062c420b8c687039105ae13685b282cf30d45f581df18a5051e21694d6827f07745df40f79e1a09c471040a3828603dc97b801d01461a0c251805709f6139c888813f24b2059c9fc8f570d3e0cb44b1805f02fa182c1f286d1076a417c0018156827f4bdc051813f028e05ac0a380a3015505ae9898676828f04fc97b91650d561ab433b8517028d04fe27384a301ee007405186831f2a04fc0b5841e827f1a0c2738057094603dc97b801d014613ec12586db027e0c946f18fa7023a055a0b5c6e30495051e00e80a30c223d5c20f410b832a1a7a07bc4e702164bdc00e84a300ae14340b58147041a057c04381ef01ee05c40fb86bb076a240c08240f781ee057c106868309f63e5433583270b96240c8a383ad057907de0f7810b00ae051c0af84a3014649647d341ef8216015c0a3815f041a021c34188a122ca1ab40dc417da2ca133400e80a30d06128c7ab869f07b6107c2b2827e828f128c34181470d3d056605e84a8828f4bdc2aa816b09461434085801d0146015c27d83d702fa16242cf841f03de08249188159028e10c20acc3e502b107be10783e5076905f697b8555003a128c286810b01461a0c02b8eab0ab617b4291841f1f3e083c0be8f9282d74bdc34a854712c5042e05184a302ce042c10592d682cf128c051925925ad042e02b810b03ee080c0b384a303de1434341801d01461a7c19680bd02d610c41d583b50776162403b84a882d7007419684a30d061a7c27d8f89074622240b5916483ef128c34192f7003a015c34f81f70d56) (ReplayFast.packedGroup 6 0x3ce41a48f3c829300041018cde811325f42578b4c801b000404484cf099a1094273850d08ee448c239911100ba00348418fdb285205f4a0484f703ba0c940a483d7073e17840f586530c0a0fec1278aa28293000402e842528120034841817d1fb650a488881dd05f2052433987e08293022426684cf00ba1094a04800d210605f47ed942903ba0c94273850d08ee448c23984f7029217841fd81eb0c0a092495a414980020be41928269050e052430292b4829305f4a14821f05aa0fea06cc00104d20abc12782f881131094273850d08ee448c239805d001a420c7ed942902fa502493f83f307ea18ec044814901b2154433481dd80020bdc101816281b313dc17f80d9024a000c22083fa829313cc95484570cd1051620d83f6809719cc19e400d828a109402e8fdb001a05244e9813f0401003628f8457001a012c7c9813e828b109402e81dd08ae3f6c4e98145072601dc40d865305fe1854a2481de828b077422b8425029e15bc329860507f60004212803b00ba3f6c4e99111227a051415087e1154501ce039913d067e0fe20eec42500ba077415e856f0586194a15ec1dd00ba0af4161c5b508bd0af621282bc83bb10942a881dd057b045c329929303e507762a881dc854f16ec0bf85810016006c71341dd8c76070a0a4c4251fb601744e9813f03fa10947ed805d13a6052403b41458002502417b8203084a3b7c6e180cb1e7904fe02e84aa8177000402e8144812346fc106402f8176047409f80bb098a0244017413f81760f142eb91bf098a132c26884bf0bc207ca05dd1bf01760774259813e83bb02ec1e085d70a9e0edc0ee84b3237e0af40e182c307320b1c20782eb026a011c261810b054d0e6628181f2858702ec259854f237e070c31d82c3073207ca161c0bb09660edc8df81f3086650fc71942bd8c8a12d215acdb5018a3bb205dd1bf01750aa63688408817712cc0ab8531025212cc0ab820d055202ea0eec0010966125c0ee83b7048a08320eec49709660b0c041813f827e2f045f681dd057904fe1d7808307821c14360813f05690b0e24b84b303e612cc158854f092e054c2ff850300160bac35882c309c60ac42a7849722fe38ca271c4c31cea2d3426cc4550ced130e2528fb8854f39d481582a6896b070c15844b3a37e0f1408f44b1887600647f144958002507a1ecc3d902bd036606c848586e605f2240c38108f745e40be4471a6623cb42b3854b05c911a60008a54888b15dc086417d8862000423d80a3163211c45878469088a245407c817d149202c44fd85fb27dd11a60008b17000211a458c8471161e245440f8b150b9a14f48cc8a4888f7000458b4469800211a2238c00108d2000448a805d162a03e458c857b149111a60518b1688b70004a2b4447800252b2222c001162111063308659088d03661a78301069a036410f44398002261419188b8886f09dc36340ed84ee03b221ad2071ca50b7e12b82df019a08f216cc11505b110c60008144883f0b540d943e58002028c0a243bd8002460c1f284d6813313ec04c86d51fee0c32179c01d0026002c8f982e683ab000417941b19f4e055a07fc1c3077a03fc0ea81b081ff03fc9dd43bd845603fc77c40bb8a62020c0b380bb077a4042163c15303e508fe0b7823f0c360b1a20dc08d2489072e0e58e9680af021c29a817e8023004402b421f8022087a1cec01107390986008826084530044114427f802209fa123c011048d098e0088262880f004436741bb802206ea0b5c01102d5036600880d887d300442be41678022059a14ac0110529077e00881de87cb00447f542198022086218bc011062d001600880048437004410d421180220842169c01105a5009e0088026874f00441d343db802213d21ecc0110d4506de00881b687af00448d640218022008208cc011023103b600880ec8447004411141b5802206d21e8c0111c150f0e0089024877700449d343b5802217ba1d6c0110ba90dfe008837e87470044536416d802205b21cfc011242d0db600892b2854700441514209802208221a7c01110050d060088e34865b0044a3a420d80220832194c01127cd0c9e0089466864b004497d42178022085a190c0111e110c560088bdc8627004498d430980223042180c0111c710bfe00884ea85eb00448ea42e780220c2216cc01105cd0b5e0088f20859f004476d42cd8022335a165c0111e510b260088d60858f004479841578022055a0afc01102bd0b160088c24857b004461c42b5802230d209ac01102690abe00882ca855b004478e42a580223b5213ec01118cd09ee0088cf684d30044166426580220b1212fc011190109760088da684af00446b1424180223c9211fc0111e5508f60088cd8847700446df422b80223b720eac1d502dd089600885ea809f004429d40018022013c16a800083af09b465f412f83ae0044097857f1ab504be0f1812e83af05bc77481d71add0766262809081ff076407f402f802200bc7214205995e3ae20fbc01109d60efc0af41f38022495a0f0c1132989074e1a0848d00c215ca0e8c011294e13d20e1c01116c107060088b6108cd06f60de81c1069232c40df8cc283833b940df8eb6837b3bb40df8ebc836700440004105802208340af8105010e1b320d8c0111cad0666008839300ee206c0c784ab058e055a0c0c345054d))))) (q (q (q (ReplayFast.packedGroup 6 0x217c15343478776099c1788f6c866f167c0be42c5885a05f20d8cde30361087e213817c819b3594a648dc2818f087c16280c7019a33e2162cc690186320a114c22902dd07be2628134837f13ec346848c823338cc08c90ba803313f423e801917f6371c1fa817d066e06fc0f782c4866f132c2648c05180e0d1c26a4313898e12c41e441bd837a06ca17ec37302fa0c4c19b82fd19750cde1a3834d19710c4e1b9817d1dce32f41a48ee283af075c0d94133805e14c4099427187724012136cf5f19da0d2c7a542138182084a0ebc1d704da09c20e7cd6718da35b41b981ce84c7098c1894317884205f2128c68b0076006c12880ea862b126435e8448841f083c06d43098bfa07c2101c20319bd04ae0af85b70b72148428c812b062a134a133c11504d1058e0b1848481b7099c06d42fd9dc20d2c773427b893e41041bc411fa3be047a10dc0c9019e09ea028c16f06820144108862704350b3e1ba817c8577130415d42a5885205f214acffd0419087e65b8d43018236a210cc1d509de03aa10bc2170c5618741674217854a187c16b41dd86e6087c0be41cf869605f20d7c30902be0fa428a4145841a4e8417f413fa10605f2036c06d02f904b60fd83cc81130cdc0be4077805e119a039c4a102f900fe5ab817c806306bc0d6837a801b4ccc05e40038006001686b817c80070d140018005001a5024212881f00ee0e4c234818705420bf407c82e9103608644fd80730d4a00c2001c005000600340af8157027e20aa002c81f000a05f440e800d00d619cc18b4005800a2074001800d084a017419b84a128324ca489580430419001640f84e7103a00140068425028a14c49fc864b0ca2206c24a9285062d00162128fdb000600340ab842500ba00148b98043066e18e2002d419001a00fc0028316807f000c006815f02ae109402e84951036084431780c9279e085a002c425222219ca001c4e7029e0034a04842500ba13dc0018005025a073c0fc864f0c02212c1f893cf27be016c841803f02fa077408a839102ba02220e7c00500061094a04805d1fb64fe48af83ef268205f489e81dd01ea077a096c00500060034212805d025a14bc122818f210610940068003000a0174096852f048a063c01484f702fa3f94287821f052a1a5c1a3834d039e3382297c64f09e60822000c001258513c600084f08a5b00044c3420f8002083a0f7c00103dd12b600084ac81f7000407d451f8002262a169c00105a506a600081a884cf000413341238002048a06dc00101b5135e00084d68a230004552446580021192284c0012799141e000944085f7000417d45058002511a281c001144914060008dc089eb000428344ef80021b4a275c0011595138e00090b6897f00049f944bd800221da25ac00110e912ce0008878848b0004122424b8002092a255c0011645125e0008b1a8913000448b447380022c82238c0011535117e0008b1e88af0004595444180022c9220dc001165110560008b2c8813000452643fb800226121fbc00115a90fce000891887a3000459343c180022cca1dac00115ad0e9e0008b30873f00044c44399800222e21c4c00113190e1e0008ada867b00044bd432580022a2217cc00115a50bde00082f6858f000451b42c38002292a15ec001149d0ace0008a50854f000452942a18002247a14cc00112390a1e00088f68493000448d41ab800224220d2c00111c9067e00089208333000417c418780022cf20b2c0011545052e0008b388293000459a411780022cba084c0011675040e0008b3681db000456e40d980022b6206ac001153d0016001800d084a001432a406180aa01840cf40898002109402e84950356339a002c005084a01744b0808901aa03b40f2881b034a045406c851c81db03542128005011201744b08fe5005213dc2f3811503be145406cc83504d1035621280890052017427b8041285e07e2044c4cd01a9001602e800512c23f940148003001a109427b896102fa502402e819903b90016001800d084a1952001c42521ea053ca04805d09ee152c4b080890006040c26384cd099e0e1c0768585032606441728243008250bc08494cb01b2049400084250322064c121940905ee0012076c54b0b4e052c2b283f8800b00042a5814f281210940c980050ce603b426b8415000e0a62081c42501ab474c1fa4003884a035402e884b0c02152c0a780030cd24aa2001c4f700ba00342a580d50c02181431f814f05ca10fc4258209024a000c33083d081ab0354046800d084a13dc15981e50ca1035608189610a96109487a800d041206442d3927f099e0352081c425001a224432840d59d4604d2044c18708e100360008425001a0224a0482f701aa3f6c33982f90fc2045c00e85450c8a040c2c283a707f5040e0008425001a18dc044940905ee03547ed8673022e45042a2864500ba169c081927f097605240b283b48293168417f4117803a18dc15382b703e238ca06ac00101121094006863728120be417b8fdb21ea12ec25e84bf07e60c9424486870946160c2cd84f7003e03543f083fa8113139c212800d0c6e450408b85450a1a11dc891814900a601dc88e8585032602220a4c00d0c6e1094286847707e60e242678fdb022e02dc0a491df1fb204d20a4c00d0c6e1094286847707e613341eb914102fa502403581488407) (ReplayFast.packedGroup 6 0x18841138ebe82a333ac3138ce881a7062c11682cd04e6327a042c09f08160ff420b8375019600ac2098419010a03240318cc117262e5430e8621197e32f48ef80d3044e329a042c09f08160ff420b8375019600ac2098419018a36cc12e8bc5178618746d891df0a8a366c06985f5044236440a88567049a360c0e287b11b560f14255830b0109034e5318a6f09ce04742de80a8819708dc20440c58056027c06286250c3a18846d780dd1ba10316015809f1ba618b43138db301ba375a031c02b0196018c0628efb013e0ff49ed80dd0682034c31382731ccd034e1398e6a818b03ec0658efa80c7032c01583fd013e105c1ba84130832102c30e862100c6477c06280dd01a6063419b933b14e1037622d81fc81a7477c7498227081103168ef83750496223c06283011d26089c068c0a914c5031644791df06ea4b4c99d8a63038602a2031c37500c6092c15f8299018a4b4c13a40c594c629bc09284e7023a008c06e81af03a1018e1ba8063057e063419b827514e1018e22d8189032a07a4744822f1d7d00ae1fe809f082e102c20980d303ce00ac06580c501a2187431080631aea03ec6a5406386ea086c1258d49175a2ebc2a280630a4a102210dc25f1a920a6419d81931a8a0bfc10d8d1484bf116c0c481eb032a34ac69a822f8abe4aaa068c0c501960b246a6824b031e09cc68f402b87fa027c06981e7082600ac68080d11b66092c22d818f032a36346e986270a6e375c08681eb0d5100ae04f861d1bb2027c310862507fa105c06981e7082600ac1258db4805700ac6d7829903260cec6d582ff1b06086e14b87b08057027c22d8189031e07ac0ca86a91b1233f40158d9681a7027c1fe821b019e032406983d508b6187467f81fb04e633c20f3c09f04be09f430e81e7018a0f9c637845b03f609cc62f41e7813e188430e81e7082631f462d8c89190e092c22d81eb03f6062c1178c7718f200ae110802a84fb31c40628c8a84bf09f4062825e845f31840628c7a840b206c6f1822f20a9058e2428163082e0b8410241ff85a203b208fc11f08620e1c8888285003e07fc2f280b4850b0e1c218801f070e091414284312222047c0ff80b4870f04941c38431024a047c2f2839f0af202d2155c03722aa004c155439f80ba39cc2ac80b4870f10dc0d9437f865e0dde08b817c82ff186422d411f810e05fc28c854d023d0cf603e864d013d0b86170829f06730eec07643258caa027a17cc34d013d0b1ea1580ec857f0afc327809e84cb099407641ef896e07ba0d5c687208203f2083c33906ed03b619e8431081a0c941f7809f076a041c17c842101da102c20b81ab07ed03b62068421076a041c17c838701460c941f780ed073e06ae10f80a9003a0e1c25180a309ce13dc3438381266602241e5845d1f5205f417b831f0636258c820837f05e60ee2076c1ab070e028c07683ef013e01ac1634421820e0be40d58387094615d419b89f124b20fda206c325070e128c051868707de027c34e833700d6105c07681ab058f2acc16343ef820e02ec1c383ef15190ed61c38325076a0fbe9c78430876b10c404f8387064a041c05184a305f212fc2e7840d07ee12b420e833701120d8c827830f063619941da849307dd10361c380a301da123c05881aa86a70c4433283ee820f0e1c21085750b360cdc04f806b081a17342188107070e028c25f84e109321bf4380907f0b561ae41a98665061e0c4498b83b4820f10842ba8387066e166c04f8431014603b425184e7081a01ac08387490f4e18cc163410789320d4c231830f0622041c46783b4884310c42708387064a1a1c9c780a30946027c07684bf0d3a173433286b90f6e06ac42f82c688370c5c145403f858a00fa208c4ed07f301cc10f850c87e304ec036836082970e040a543ef89be43521f4c03d06550ef602e809e877300941ad93a8873f027c06d82f70c263d0c57d85f30bea28f212cc57504b10e4e233809e872312e4265813486f702a40194377822e0d8a1bac08907f109ee21d827a86e70424145c08902f90966187848484530a2c32f8258829702241fa409f8862027c051814a80630adc018405180a208a21b8c2e1077909fe2ff827e86df120c99c4085823a02120ecc1d90a290d9e6e28484820b417408242618b9209821a2d41102dd0c4e82e86a6857712dc15d41238246036a138c4b90625082e021827083c302840f041a98a6e082a000c00103510cbe1a2832e86570d141954365868a16a20bec37702f90d8e1b7817c86c30dc40be435f86be05f21aec36102f90c6e18d817c863f0c7c0be435786c605f21aac35702f90d461aa817c869b16740be406f80de05f21a4c58b02f90cee2cb817c8673161c0be42a78b2605f214cc36702f9068e1ae817c83430d940be413d893a05f209dc33b02f9045e19c817c821312940be409f82120a6404f89c706921d7204fc09f073d03669a184610279027e08486a508620a6407c8117097a027c06c8509021e4bbc09d93430e121bec0a5867b08c211ac2df8733027a216c033817d085e167c22f90832836106a04fc5bf022a052c08486a508620a6407c8117097a0684153885f05d2447c0d189fb0e8a1184235867f0cfa106c38887cd0d9617c42fc834d08be0d44210859f013d0d4625a84b302fa13d41a8434d89ee10742ee84108693)) (q (ReplayFast.packedGroup 6 0x9540ea80a080ab012c00d915f0aae0124019813d1ffa082402a813b00b6027c218808d0486022c18b807d21b20184032408d8036457c2ab8049006604f43ef80bd062e143202dc34d02fa0b1421840558412012c00d915f0aae01243ef814f05ce02e41bc404b8036457c2ab8049006604f43ef8ffd0962053c0c78193030a4a34036835504120afc17385c10d420de4078816b087a024c0d6808d1f6a45441fa81670c260594368829080373ff40248557029e02a400d80130176027c025852900b6063c0c9806d00b20154218832f1f56427c0bd840f08de01f430a820880b702a402d80c703f60edc12140c78aae012402583db015210c405a805b099e14a405d801b002a3ff4094821f065e3f4c7e680c7002602a41948529029e048c0b682090306086406640c7a6664e44051818d0db6031a0c6c09f06321a4c0c1815f8c2601f202dc04b015207bc00d855700921f7c258805b086202d482083f9065e3f4c32b9351042a11bc006404b80363f64228855700921f7c218850d086205ac08d801b1fb2114405d809f0aae01243ef8ffd0962053c1db83a9083a134c025818f0326169403e865d0319012e00a80130152053c0ac81e50322060c006831900961abc7c2810781da0864050404b802a184c0e982eb01da454417b80a0803702a42ab80490fbe3ff40a782e700360cbc1bc804b1036119c104808d02bd012e024801b00964554306809e8097012400d9155029e012405485570fbe0b9c00d832f06f20edc0258106818f036c17b80c6820f053c02480a90aae1f7c173801b065e0de410480b9811a12a2025c0a903ca078400684308037006c10f84308037012405485570fbe053c173831b01be0c0c0d7801b03f6012c179831b0486041c05c81db06e5041e18d81068097027c7fe85570962053c0c981a106aa05ac382848d0cba0634176401b809202a42ab87df029e0b9c18d80df035e03d41798ffd096204a400d90c7056213041c1804b030a0d541288165081e0684246404b81ea06dc19b804b02c906de04f931315d200ac673821302a106be7fe881b08ce0a941a68654820f19cc27181068037006c1e78383024d06367cd856905c9062602e824a82f313441bb817d057e0c2c044836e82ef0bc4076417585b203b20b7c2c5013d05ae27b843082cf054c154848b23c1028605082a282c74db46b240a1814209920afd1550951056e0a781a702ad055600882ad0c460b5a083cd7d19de033c7ad40f785a206ca050c0a10c81037629b810c813305540a9832701da0a8c04c80a1853e0a7474f409982aa054c19380ed0c820a8a028ce63088a3af2011c0510636008c04f84171eb609dc1204051804603cc274843b0036148c00e83cb220243ac83684c107020de423c813d00a2026495a80a1013e184c36b80dd06120e5415b8e3281bb0d1c07693cb082e0c82050c01b08ce18ec26d82248133148c0bb8179201605aa028c4e9004641b409e85390886006c2908517071e159c2b0802d0132027c22780510fc6105c9838e628133158423381c10b0a17da028c02d013e105c910402d8c8a027c2278365082e07ec0f581951d0e339c75e8d731eb2436c731402381e613a421d801b0a46148428b801d246a114c22a86850796041c88090eb0982133c1bc8305042a03741ad80230ac202641b881990405008e22a9101003a03cc29084e90796130400d8523246a0de410a835b01ba10ec3428453060a09ec1c090eb03a6090c0ee802d0c76099c04f81d502c6184a00dc5230a2e006c33b84e9004609ac1e684550269008e2918517003619dc8c2849f0142162405d80a90a9a008c2b5811f057d008e054809f0046116c0ad402386360d8a00dc02300360f3405d809f0a2e02a42a682d500a1008e00d83cd0046028405d809f0a2e0d2427680a90792153420b84c709820764108401b81ee006c2b285230142007429083590ac60d2405d809f0a2e13b40ad8195083e02a41358157025204d42e281ad098e1304023832f06f2114482080fd02c9056e10680a9082e06da07bc01b0a46028400e852106b20d2428b91bf04e2056c19780a904d604a40b283db09820e14228835b23e1006e00d91bf0142056c054826b07b6059c07b856d02be114441a93b102c9057ea1b843081ef006c0508271237e02a4276826b079e13041c283db003a0afc0c192b501ee057a0b3c5210a2e130c21e40f78a42145c00e840f0d22059205ac07309360cba00dc0a102de13b405d85230a2e00744be81891eda4f2c348905d016a02a41e790c70036131c2608613256a057a05ac08302ce03dc05a83b1058105be291817502d5028605d80a1049605ba0c5c04706ca0d5c8f8831b01bd057e02385170ae6074c0c540a18152144c050824504fe057a0c5c11706f20cba00dc3cd0026006c1c28d27085506262918517169a1364719416f852a0f320a8cdcd1b92186c6e540e3817a031a06ec01d01c60d6c81840d3842e05ba068c40106fa0e843e2874f06661e94a3c817c8193000c04f40c58c32092a042c50d0c1a01ca031c07314b900ae1fe809f082e102c209837500560214125845b01ba07a40fc80d100c603140c580c91b1a09e40928d7e819318746d182211b31018e04f840b08260ff420b83750056021422d80d103f207a406e824b0192018c06981510c3a) (q (ReplayFast.packedGroup 6 0xec1d58029043e455402c8e0f031e13dc2768115072e19c4348805a807700a4218821f22aa13dc020800303a2035c2638049081e19c491b8fd88017002c2858430801700a401d8431083a017404f821f0116015c27b80410092103c1868613001603a40418b751b69020e11b80cb06460692005c3db0a520ca4005820f02c500ee02080390076020a047c09f0326227c6ea86291bb1022e02990cf22a9018603580610812168c0d24061816602bc1f940298862107405e802900c209cc045408382da07da014c4310082000c01481d10a5207ec07682d105bd00a6218850b083a087c02e84f70082000c04181fb01ae0a3c1c18029011e02b4a328698815b053c0ae840f0db5023e21880830082000c0fd828f09da46040f2811b008a053c0c4815d0306023c41a8ff1262d023e1348106805300a40c883650a9601140a7840f0d36519416d8359095e19ac06f8fd9011d020e218841d02b1015e5df8bc90186305a020c04108b6191c02b811f0105015e020845b005e0a943248647005246ac0d9826d039a078c02b80ad016e0d2c62182811ad502de6398ba3050102b662782811aed015e75b8131196101060568057015a01041b680ad0082050a056c0ad077e0582056c1f7041a021c0564057816e015c0a140b792f20482056c27f03ed00c601880ea814308243038080813b004c096409181564c4c2b081ed1bc602441e640998396101a04ac147113e2bd2049c4b9098e0f2a040c081079902460098156811f103c2c48359066e45d41a18172811b02441e64089863e1212040c013041901fe60f85610da20264185400d8006003405694b1009744445ba400d813e104420b80a9000600347ed809d065e02f4025400d8a9e1524006815080cb13b4054846f0525012e01e83e280930c148aa403f87aa0e9401f8abd010201fc67d403f9b2a030469440158ca60052013c49b0861002634c869f0ebe103a003c54f08760cc40134003800610c4162809f062e0d7c1ae80bd007e001c21d8c5300123134105861b0156315a003c03f000e10c42738003062e0b1410f84f706be0d441ae81a30026012c02481d509de041424680650495012621880130006068c1ae835106be13dc10f82c5062e139c003803f0096028c08a91470d5e055c87884d3024a146429392330091012e05e861303320bdc19e8289228e092c0ce875902ae03f414680e6807f001c0018431062e02f427382c5043e13dc1ae804b0a9e00fc0058ff8800f000c2188317017a139c162821f09ee0d7c1a8835d0346001c2a7804b01120334046850301b61a3c902408d822a4eb2044c331023a4d6a025c43b06620022003c09f000e11fc2648c53189a1b5c30d861318ad001e04c80bd09ce027c03e804b0156023400380891b85023608a83a2800f048c281830b037e001c0ff808b847a08ec06082568097012c7c5937f0a0501f604f861308ca02f47b28ddb0b9a01f2044c089015e02c42044089834a122442c83f280fb24a405780b114c50196146819c80c3363c65080c11a45016e08c897c80ab16d457b404b9e7e3d0c30d8f408093133c25d90c1041604d201fc54f1d15009e21d90c10721002e26881150a01000e001843080132efc5d080c11791000e00984e70006153c1db802700660024005803d008e1474194939d016e091c01f92810a021b6201fc32902460bdc066400389ce000c2a98181004e147400181810aa6009c273813502220ca41c8801302ae13dc430820f0a020604072402780860dea001c4e70026000c013815705e600fc28e804701ea0384719403f89ee17140dc80490b8608c401f404982a6185418981b903aa14642114027808602a419540038026000c1d48026807f036c17b826e804f126c7e984f702362d64054815709363f4c07880271f0a38ca013c4331c65000e24d8fd3024a004c24d8fd3008e00cc28d800321c203c4013825b1c65009e0ab843b09ce13dc0d68e33013e0b0435d823f04ee3d8a001c49b1fa6011c21d84e709ee004c02e80030066146c0928e3307860f84123401182aa0044316862505950056176809e802701242ab87df003600cc009803f0861004e2188015013e004c0fc82010aae012400d803322be1f7c01380a300960c5c0af404b827a1432013c01b22be155c0248033027a1f7c013928d0a19009e27b8015002607e4100801b22be155c0248033027a1f7c258814f004e0afc0bc817d011207d2013c4b10aae01243ef801b22be00cc009820103f2027c00a831709ee01f409281f522fe4d2a00ac01b011e10c2009c431002607ec00d814f0092155c3ef915f00663ff425884f7002a00fc27b813d26ee4a047fc84d1022a0c0c08d820f027601b418e817d03560c5c0ea80e2802b155c024803322be1f7c7fe84b1227e0d349c68ff902364daa009c4311ffa01540c8804b0036457c2ab8049006604f4009841b0179004e00d80490aae1f7c0a78ffd22be00cc025805503ca06440c1801500b6004c17386a1022613dc09e8095265e0e2c21e802703fe2dd411d4027822602541c584cd265e006c02485570fbe053c00982e70d42457c00a8033027a12c41d680270452018408b81270fc20592030c2890869005600a80f105cd016e27b813d004a04ec0be8317017a03f418c805b022a147416986af0daa0e345ac405b81da) (ReplayFast.packedGroup 6 0x96008800100120d9c0e780c119cd006e0088009003600f4018401b8012000400d801900220f34091856b0082105c010804b1b9d006e00c80ab09ca002400d4021803202f200ec01901560044006801302c2000400480b506fd0066272800900220e041e5800d2666117400c803d003702d428640198032105c004921880330004004807305150046054800d85aa00340bf802f000200240ee800d048a063c0048133023e07ca006c009001a0004192800d005e0004004801105fa087407f4011802208d403c81a48023003411a83bd056500360048001002208e400682611df10036008800900020afc253800c802300348ef8139001a002411c8001078a0bf401b83b3078e045c09682bb00324142006c2390002002400d8095001a0bfc0dd81310c420264008400d8012006c276800c80370024046400d8b7614c40784001883e009400d840b083200a41e880a9004e00840048065001a00b4012801b082e031407a815700020cec1a484ed070212041e5807f00b60c7c1ab801d1bd60c340809041060500c601c839c805b009400d841708161064014800902960f4200dc0270042006a014c02709da009400483f9222205540ca8084804f13b40128009004e10c41fc8417005208e47764029801213b4286847707f2105c88880a9010215140ac85610cf2022c9104027804a002401380a925fa0ad40048666804f08e416a822a804b00340128027004a002403b814d0726440409d84fd06da06f417c888e804f13b400480a100b202a42538120804b002402b8021009e02a40ab80b90251003600680ba804300244488191048a0272006c00d004a158400484ed0152019400b809100b60e0401080da801b003420b8009090202f40154025801a00240128027005205fc16a84a701a500a60128027082e00241e6831b24f605fc11c800903ae090c06784f31a9618746a64025804a056c0148545021a044c0bf825317fa054a014c1570aba0822012c025023e0f62012c11f0a8a045c089808301fa0ecc1e383c5082e002400b80a702ea049c09584750576054427e847d06c10036004800d047205fc6048c07004a0d3c131814f0a9604340898152804b00340bf8009004e009409740278a8a051a012c087001a08e4004817f180e3024026400d8152003200dc009048200241398e62801b03b400681eb003600b427680170012009c071803b0052017c824802507960e0401f40258a8a11bc20781eb00520ebc23a80250cb61a6a012c46f0049009e237805d003a00961ac80c4801b03b400d854500120bfc01290eb00ba07b40068430804b03b40da8017001200947768d730186373a012c4ed001202f41c0895d07da432a00dc4ed01ae005c004814f03e207ec00d80450796024c8759101098200ec01487e301c2090c01282292082009c41a402d89da005c0768009005a0f2c8758381006207ac825803b00be00fe00480fb012200fc6734031805a00c4278815501bd00c617f8009005a43ac07184ed2202035c0768545019a05642b18567032e00e40188164819b002488080cd06f204f41f840df80120e3c71b87b11dc103363398009044500b627680d701da11bc2a283af02ba007401680cd01bd0576023800902b2008c19740cd802e13b40048349053203346048bc71735037e2a2800909e2407c6048c0702b900b6062801709da03b42a28195005a081406f8c1e805b412c1d7801709da11bc2a28009005a0d2462280cc81db002404080fb09da431c05e8d730506339a020c07306c5002602080a90011023e30c808e806300c407641618c3206c2048c6190121025630c8094801b1864006407d8c3201f20afc6191fdd027e30c8306806b186401a40198c320062002c005013d056e30c815a82bb18640c5402b8c3200aa0acc61924d5055630c836480471864011407780ee027a07dc61901f504ce099809e82a705a407641458c32051205dc0bb013d00be017809e82a30ae4076404f8536013a0a6c1c1013d051e30c8296803f007c04f40ab8c3202aa0a1c1df01d904ee14d814c80030a6c00041358c32198a098c61905b904b630c8642824f0f5c07641238c32378a08ec6190ed1008601080ec8233186498941178c32069a08ac2ef01d9040630c81008227186431841118536135a086c6190c11041e30c8504820b18649ad40fd8c32176207ac29b13b103c630c85d081d718647fc40e7a71e027a072c6192271038e19680ec81bf0e6c07640dba9ba03b206bc51d01d903361cb80ec819718649cf40c78c32205205cc29b0b8902de30c937681670bd407640ada0ba03b2041c2eb01d9017635880ec80b7186430740598ca2027a02bc645013d00ee15780ec805309a40764017822a03b2007c24f01d9002e0c981950419002602080030862087c014800b001e0024237838301ad003e218821f083a00a4707805d013e010422e815d015608340ca823f001e09cc738400f801e186c1398e6e801f09cc734400b802e003c8aa40098862142c0148431043e383c0058195031e13b40208003007600e481380090a6500ee218821f0052383c0058195031e13dc0208003071e455401d81eb00ae042c02485a5087e2fec3378beb177e06a40864057801608cc218821f083a00a4045805d013e0c3402b80ed01b613bc0308dc280af10c4207847f0016)))) (q (q (ReplayFast.packedGroup 5 0x5c225824900be33b2010c01300ae000c671401f80261a94270802502120df4030805b0aea1d343db83a10d720c3c332910d059d00760388012802300440214013803e007401080f9002600b64fd8f7d0059011608782e30089007621880a30039015602a836b004501c60a48071054213fc3ba80bf26be11a2038c165015a061c15084ff0eea217c2344057804a0174014844d023e3be2015c0bd05f6015c0158dcc80d30f0412482bd00d6010a01cd237262e01dc09e4033809a00cc034403789ee0c1403880a50072050a003c54f006e00bc23d4005811e0012000c001000d01f6002800100f901ee068800480f30014000815e80ef000404f8004806b0014000803480cb02140024063800a00040a24061840e001202fc005000204d202ec001023a001202dc4910009016609b800480af119400240518002141c002404f800a0004083404d800a0004082404ba3320012023c005000203aa022c1410009010e5598004808300040728004807f26ec002403d800a0004065403b8dce001201bc0c7000900ce00080b7000900c68768004805f001400092ac805b41a4002402ba53e0012014c2390009009e2f98004804b17340024023800240840024021800212aa00fc0010911007600084728037104c0024019846e001200ac6350009004e00082c2802310c4002841707fa018a002c43100260054058801101920014202806b19ce022c6e7401580021224000801308060044064800500d63f6c673808b07d2373c1ff807a8027139c00890f50192115a008c00102de03240088489092e27c4239857502e211c2008c16f019200441f980f90026110426e831101de0c52009c0c900220fcc22b80a3082a128c0b7801f0812000c05782e9260603a40e3401182de00448c590ff034900460b7875b0e221be4009806b170a0042009c013033e028c15040138eaa1d240b783350192004c143849900d60f74a318249061e126c98180e90542039c21c40138eb61be4388806b22360046191919d01d2025c0a1400d8002010c19580330aa6427a004c2ab000302ec0098019017a00ac008800d000200241c7801506d235cc7a9809d03d6398c06e8ebc803300240098481082e0044006800100120e3c00a83691ae63d4c04e81eb00a1004e2188011001a002400c80210036009c0148417004a004c00e81610046006494f80270042006c0148417004a00740518119063900a6013801b00020024242831b0039009e00d80010012022400d8021003200440068417004a004c0238161001a008400d8417004a004c000856d004e08cc0cd84f0804f105c0088021001200640a180611b9d) (ReplayFast.packedGroup 4 0x128c36280251c1e002c01a8d7b00223be419e8209041a030c1f580048023004c1e98e0f00164514004801b0216063c342868109d601a40ab86991e8219b408881148013004c02e804f013600246bd4007a2220082000c01f000201b40378021066e00e427384f706d6008c1ef852b0606011a000c039007a172401084a3003e019c27384f70d8a000418b835d1f5a010c00383f300221022003c0130d4a138400f80670036009c7ba8f4d0a5a1bec3db839909261ae407c90b08003004c00d86c5007200840038001054e00bc02085b908f600aa003c0130036001c01540018042128c01c800100ba007c1b18487006e0e6400f806701b1000623e800106c500a60148ef90026047c02c40398042444418b86c500f90086009801b004200b6012801280430a840258468803f004c273801f00d60144032802d004a0084285800319da0c441d38039272201e2028c0130946007c035801b09ce13dc362850d005a000c6718311004a33b40348043a60a046c026402d80ba013c676401f808603e401684690026014402b8003062e01cc00d801f00b60cdc1fd405b93de0b3a028c4e700c9010e009801b00a20a8435284a30086016c02f83f3027e0cdc1cc405f80261384013807b04b2018202dc317003e0fca021c05109ce13dc035823d05a2)) (q (ReplayFast.packedGroup 3 0x147c3d6833b0dee04fc033803e8013004c057801900364d7c171870d001201d2006c01300d6139c00d8001030e0594347800509f2009400883a70876126c006811b01e601340248ce4801b126c15084e708b200340a18015808a11a2008ca170541002603387a9027e15d400a400780ba00a2002c013004a115c01d8468800310c400980210946007c00d84e709ee1b1400084991c1e001c01a8009000600142e4804300221a941b5802300c6065434c835300d1008e0c986e0802302948aa833f00a60152002c013000e007c000800900060084251801b0d8a00140929303005a0f4c03440058026007c00080070042) (q (ReplayFast.packedGroup 2 0x2c035846c801b465c0024009888e001400480a301a900260008510800f000400480070a2100260028687088e000400381c90205001e1f28005803a05940008187054200140038317002a02b2003c0130542006c000818702ca00140068469005a0064003800902ee0b1c05983390be2182c0078031022a) (ReplayFast.packedGroup 1 0x3dc20f8447002e00140008007001202b408184f709ce128c00680332222000c00980050a8e000401284e7068a1ad41c48125066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30876 : (runProg 6 (evenMask 217) (s30876,get4 s30876 0) p30876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h62 h64 h76 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u26 (R u12 Z1416 12) 26) 28)
  have u32 := (R u28 (R u26 (R u12 Z1425 12) 26) 28)
  have u20 := (R u28 (R u26 (R u12 Z1427 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1429 12) 26) 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4288 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R Z5478 u60 60),Z1140,Z1140⟩,⟨Z2052,Z6458,Z2052,Z2052⟩,⟨Z2816,Z7236,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z206 1),(R Z4586 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1325 26),(R Z5580 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2234 107),Z6739,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z7535,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5253 u27 27) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1665 80),Z5742,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R Z2457 u16 16),Z6898,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3436,Z7702,Z3436,Z3436⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5373 u20 20) u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5857 u60 60),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7069,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4394 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z5507 u60 60),Z1161,Z1161⟩,⟨Z2080,Z6526,Z2080,Z2080⟩,⟨Z2846,(R (R Z7289 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z282 78),(R Z4662 u60 60),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1471,(R (R Z5668 u27 27) u32 32),Z1471,Z1471⟩,⟨(R u107 Z2273 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7597,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5276 u32 32) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1771,(R (R Z5765 u32 32) u60 60),Z1771,Z1771⟩,⟨(R u113 Z2511 113),Z6944,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,Z7784,Z3501,Z3501⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5402 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1964,(R (R Z6026 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2675,Z7102,Z2675,Z2675⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4504 u27 27) u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1242,(R Z5537 u87 87),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6650 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,Z7435,Z2876,Z2876⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z5203 u20 20) u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1509,(R (R Z5695 u27 27) u60 60),Z1509,Z1509⟩,⟨(R u109 Z2319 109),Z6826,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u62 Z3183 62),(R (R Z7626 u64 64) u128 128),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z750,(R (R Z5300 u60 60) u79 79),Z750,Z750⟩,⟨(R u107 Z1830 107),Z5791,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),Z6973,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R (R Z7814 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨Z1098,(R (R Z5428 u60 60) u87 87),Z1098,Z1098⟩,⟨Z1986,(R (R Z6100 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7149,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4552,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5558 u87 87),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2213 43),Z6718,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z7477,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5223 u27 27) u79 79) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z5719,Z1572,Z1572⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6865,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3319,Z7667,Z3319,Z3319⟩⟩,⟨⟨(R Z931 u90 90),(R Z5323 u20 20),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1876,(R Z5825 u60 60),Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z7006,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3710,(R (R Z7847 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨Z1114,Z5459,Z1114,Z1114⟩,⟨Z2022,Z6304,Z2022,Z2022⟩,⟨Z2776,Z7191,Z2776,Z2776⟩,(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1145,(R Z5485 u60 60),Z1145,Z1145⟩,⟨(R u8 Z2058 8),Z6472,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2827,Z7246,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z227 65),Z4604,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1398,(R (R Z5653 u27 27) u32 32),Z1398,Z1398⟩,⟨(R u107 Z2239 107),Z6744,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),Z7557,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,(R (R Z5258 u32 32) u79 79),Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5747 u60 60),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2476 80),Z6905,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3462,(R (R Z7722 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1021,(R (R Z5378 u20 20) u32 32),Z1021,Z1021⟩,⟨(R u109 Z1931 109),Z5865,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2663,Z7077,Z2663,Z2663⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4408 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1165,(R (R Z5524 u27 27) u87 87),Z1165,Z1165⟩,⟨Z2087,Z6582,Z2087,Z2087⟩,⟨Z2853,Z7415,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z293 78),(R Z4700 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1489,(R Z5673 u27 27),Z1489,Z1489⟩,⟨(R u45 Z2299 45),Z6807,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),Z7601,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5285 u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1778,(R Z5770 u32 32),Z1778,Z1778⟩,⟨(R u113 Z2516 113),Z6953,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3521,Z7788,Z3521,Z3521⟩⟩,⟨⟨Z1065,(R Z5411 u20 20),Z1065,Z1065⟩,⟨Z1970,Z6042,Z1970,Z1970⟩,⟨Z2679,Z7110,Z2679,Z2679⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4516 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5542 u32 32) u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2177,Z6676,Z2177,Z2177⟩,⟨Z2885,(R (R Z7443 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z5208 u79 79) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1515,(R Z5701 u27 27),Z1515,Z1515⟩,⟨(R u109 Z2323 109),Z6835,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),Z7636,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5306 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z5801,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6977,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,Z7825,Z3654,Z3654⟩⟩,⟨⟨Z1102,(R Z5445 u27 27),Z1102,Z1102⟩,⟨Z1990,(R (R Z6166 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2734,Z7158,Z2734,Z2734⟩,Z3884⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4560 u32 32),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1313 26),(R (R Z5563 u60 60) u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2221 43),Z6723,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7482 u64 64) u128 128),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z459,(R (R Z5227 u79 79) u87 87),Z459,Z459⟩,⟨Z1592,Z5724,Z1592,Z1592⟩,⟨(R u109 Z2360 109),Z6875,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z7674,Z3339,Z3339⟩⟩,⟨⟨Z936,(R (R (R Z5330 u20 20) u32 32) u87 87),Z936,Z936⟩,⟨Z1880,(R Z5836 u60 60),Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z7018,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3719,(R (R Z7852 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z1124,(R Z5464 u32 32),Z1124,Z1124⟩,⟨Z2029,Z6336,Z2029,Z2029⟩,⟨Z2783,(R (R Z7201 u64 64) u128 128),Z2783,Z2783⟩,(R Z4236 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4374 u27 27) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1151,Z5494,Z1151,Z1151⟩,⟨(R u8 Z2064 8),Z6480,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2836 u87 87),(R (R Z7264 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4624,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1407 u92 92),(R Z5658 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z6752,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3045 107),Z7572,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5265 u60 60) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,(R Z5754 u32 32),Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,Z7772,Z3467,Z3467⟩⟩,⟨⟨Z1028,(R Z5384 u20 20),Z1028,Z1028⟩,⟨Z1944,Z5964,Z1944,Z1944⟩,⟨Z2667,Z7083,Z2667,Z2667⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4470 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,(R (R Z5528 u27 27) u87 87),Z1173,Z1173⟩,⟨(R Z2098 u72 72),Z6594,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2864 u64 64),(R (R Z7422 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4728 u60 60),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1498,(R Z5682 u27 27),Z1498,Z1498⟩,⟨(R u45 Z2310 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3150 109),Z7608,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z5289 u60 60) u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1782,(R (R Z5776 u32 32) u60 60),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6962,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(R (R Z7795 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z5419 u27 27) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1976,Z6058,Z1976,Z1976⟩,⟨(R u49 Z2694 49),Z7114,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4526,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1296,(R (R Z5546 u32 32) u87 87),Z1296,Z1296⟩,⟨Z2196,Z6694,Z2196,Z2196⟩,⟨(R Z2890 u128 128),Z7457,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z369 8),(R Z5213 u79 79),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5708 u32 32),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2327 109),Z6850,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3252,(R (R Z7642 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5313 u20 20) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R Z5808 u60 60),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩,⟨⟨Z1106,(R Z5449 u27 27),Z1106,Z1106⟩,⟨Z1994,Z6208,Z1994,Z1994⟩,⟨Z2750,Z7163,Z2750,Z2750⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4570 u32 32),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1317 26),(R (R Z5569 u60 60) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2225 43),Z6728,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7487 u64 64) u128 128),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5232 u60 60) u79 79) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1611,(R Z5729 u60 60),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6886,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3380,Z7679,Z3380,Z3380⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5335 u20 20) u87 87),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1885,(R Z5844 u60 60),Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7024,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3741⟩,⟨⟨Z1128,(R Z5468 u32 32),Z1128,Z1128⟩,⟨Z2041,Z6386,Z2041,Z2041⟩,⟨Z2787,Z7220,Z2787,Z2787⟩,(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4382 u32 32) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1157,Z5499,Z1157,Z1157⟩,⟨(R u8 Z2069 8),(R (R Z6492 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2840,Z7276,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z251 8),(R Z4640 u60 60),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1411 u92 92),(R (R Z5663 u27 27) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6781,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7576,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5270 u32 32) u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1756,(R Z5760 u32 32),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z6937,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z7777,Z3495,Z3495⟩⟩,⟨⟨(R Z1037 u92 92),(R Z5393 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1955,Z5994,Z1955,Z1955⟩,⟨Z2671,Z7091,Z2671,Z2671⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4493 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1217 8),(R Z5533 u87 87),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6600 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,Z7429,Z2869,Z2869⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R (R Z5198 u20 20) u32 32) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1504,(R Z5688 u27 27),Z1504,Z1504⟩,⟨(R u109 Z2314 109),Z6822,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7618,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5295 u60 60) u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5783 u32 32) u60 60),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),Z6968,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R (R Z7802 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R Z1094 u87 87),(R Z5424 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1982,Z6086,Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z7137,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4540,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1304 u90 90),(R Z5552 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2203,(R (R Z6710 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u113 Z2924 113),Z7464,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5217 u79 79),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u78 Z1548 78),(R Z5713 u32 32),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2331 45),(R (R Z6855 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3261 u128 128),Z7656,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5318 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1869,(R Z5815 u60 60),Z1869,Z1869⟩,⟨Z2575,(R (R Z6991 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3686,(R (R Z7841 u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨Z1110,Z5455,Z1110,Z1110⟩,⟨Z2017,(R (R Z6230 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2764,(R (R Z7169 u64 64) u128 128),Z2764,Z2764⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4575 u32 32),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5574 u60 60) u87 87),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2229 107),Z6734,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7508,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5249 u27 27) u79 79),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5735 u60 60),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6893,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3399,(R (R Z7684 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z982,(R (R Z5358 u20 20) u27 27),Z982,Z982⟩,⟨Z1889,(R Z5851 u60 60),Z1889,Z1889⟩,⟨(R Z2649 u60 60),Z7032,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3760⟩,⟨⟨Z1133,Z5474,Z1133,Z1133⟩,⟨Z2047,Z6416,Z2047,Z2047⟩,⟨Z2802,Z7227,Z2802,Z2802⟩,(R Z4256 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4296 u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1142,Z5480,Z1142,Z1142⟩,⟨(R u8 Z2053 8),Z6460,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2818,(R (R Z7237 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z221 65),(R Z4588 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1326 26),(R (R Z5581 u60 60) u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2235 107),Z6740,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3031 107),Z7536,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5254 u27 27) u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5743,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3437,Z7703,Z3437,Z3437⟩⟩,⟨⟨Z1016,(R (R Z5374 u20 20) u32 32),Z1016,Z1016⟩,⟨(R u109 Z1924 109),Z5859,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,Z7070,Z2659,Z2659⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4396 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1162,(R (R Z5521 u27 27) u87 87),Z1162,Z1162⟩,⟨Z2081,Z6574,Z2081,Z2081⟩,⟨Z2847,(R (R Z7292 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z283,(R Z4664 u60 60),Z283,Z283⟩,⟨Z1477,(R (R (R Z5669 u27 27) u32 32) u60 60),Z1477,Z1477⟩,⟨(R u107 Z2274 107),Z6793,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3105,Z7598,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z705 78),(R Z5280 u79 79),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1772,(R Z5767 u32 32),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,Z7785,Z3506,Z3506⟩⟩,⟨⟨Z1044,(R Z5407 u20 20),Z1044,Z1044⟩,⟨Z1966,(R (R Z6028 u64 64) u128 128),Z1966,Z1966⟩,⟨Z2676,Z7103,Z2676,Z2676⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4510 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1245,(R Z5538 u87 87),Z1245,Z1245⟩,⟨Z2155,(R (R Z6652 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2878,Z7440,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z5204 u20 20) u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1510,(R Z5697 u27 27),Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7628,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5302 u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1833,Z5792,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6974,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R (R Z7816 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨Z1099,(R Z5430 u87 87),Z1099,Z1099⟩,⟨Z1987,Z6122,Z1987,Z1987⟩,⟨(R u113 Z2725 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4554 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5559 u87 87),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2214 43),Z6719,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R (R Z7478 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5224 u79 79) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1586,Z5720,Z1586,Z1586⟩,⟨(R u109 Z2356 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,Z7668,Z3322,Z3322⟩⟩,⟨⟨Z932,(R (R Z5324 u20 20) u60 60),Z932,Z932⟩,⟨Z1877,Z5827,Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3712,(R (R Z7848 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨Z1115,Z5460,Z1115,Z1115⟩,⟨Z2023,Z6314,Z2023,Z2023⟩,⟨Z2779,Z7193,Z2779,Z2779⟩,(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,Z5487,Z1146,Z1146⟩,⟨(R u8 Z2059 8),Z6474,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2830,(R (R Z7247 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z231 65),Z4606,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1399,(R Z5654 u27 27),Z1399,Z1399⟩,⟨(R u107 Z2240 107),Z6745,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7561,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z5260 u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5749,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2479 80),Z6910,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3463,Z7728,Z3463,Z3463⟩⟩,⟨⟨Z1022,(R (R (R Z5379 u20 20) u32 32) u60 60),Z1022,Z1022⟩,⟨(R u109 Z1936 109),(R Z5867 u60 60),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2664,Z7078,Z2664,Z2664⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4412 u60 60) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,(R (R Z5525 u27 27) u87 87),Z1166,Z1166⟩,⟨Z2089,Z6586,Z2089,Z2089⟩,⟨Z2856,Z7417,Z2856,Z2856⟩⟩,⟨⟨(R Z296 u72 72),Z4708,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1490,(R Z5675 u27 27),Z1490,Z1490⟩,⟨(R u45 Z2300 45),Z6809,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),Z7602,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5286 u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1779,(R (R Z5771 u32 32) u60 60),Z1779,Z1779⟩,⟨(R u113 Z2517 113),Z6954,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,(R (R Z7790 u64 64) u128 128),Z3525,Z3525⟩⟩,⟨⟨Z1067,(R (R Z5412 u20 20) u60 60),Z1067,Z1067⟩,⟨Z1972,Z6044,Z1972,Z1972⟩,⟨Z2680,Z7111,Z2680,Z2680⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4518,Z88,Z88⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5543 u32 32) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2178,Z6682,Z2178,Z2178⟩,⟨(R Z2887 u128 128),Z7453,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z5210 u27 27) u79 79),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1516,(R (R Z5702 u27 27) u60 60),Z1516,Z1516⟩,⟨(R u109 Z2324 109),Z6836,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),Z7638,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5307 u60 60) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z5802,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6978,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,(R (R Z7829 u64 64) u128 128),Z3656,Z3656⟩⟩,⟨⟨Z1103,(R Z5446 u27 27),Z1103,Z1103⟩,⟨Z1991,Z6186,Z1991,Z1991⟩,⟨(R u62 Z2736 62),Z7159,(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4562 u32 32),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1314 26),(R Z5565 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2222 43),Z6724,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2975,Z7483,Z2975,Z2975⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z5229 u79 79) u87 87),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1599,Z5726,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6878,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5331 u20 20) u87 87),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1881,(R Z5840 u60 60),Z1881,Z1881⟩,⟨(R u113 Z2613 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩,⟨⟨Z1125,(R Z5465 u32 32),Z1125,Z1125⟩,⟨Z2032,(R (R Z6346 u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2784 u126 126),Z7206,(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z4237 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4376 u27 27) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1152,Z5495,Z1152,Z1152⟩,⟨(R u8 Z2065 8),Z6484,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2837 u87 87),Z7270,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4630,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1408 u92 92),(R Z5659 u27 27),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6760,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3080,Z7573,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5267 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1746,(R Z5755 u32 32),Z1746,Z1746⟩,⟨(R u49 Z2495 49),Z6933,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3488,Z7774,Z3488,Z3488⟩⟩,⟨⟨Z1031,(R Z5385 u20 20),Z1031,Z1031⟩,⟨Z1946,Z5982,Z1946,Z1946⟩,⟨Z2668,Z7086,Z2668,Z2668⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4474 u27 27) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1201,(R (R (R Z5529 u27 27) u60 60) u87 87),Z1201,Z1201⟩,⟨(R Z2099 u72 72),(R (R Z6597 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2865 u64 64),Z7423,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z5193 u20 20) u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1500,(R Z5683 u27 27),Z1500,Z1500⟩,⟨(R u45 Z2311 45),Z6818,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),(R (R Z7611 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 Z716 78),(R Z5291 u79 79),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1784,(R Z5778 u32 32),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6965,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R (R Z7796 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R Z1090 u87 87),(R Z5420 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1979,Z6066,Z1979,Z1979⟩,⟨(R u49 Z2700 49),Z7115,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4528,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1299,(R (R Z5547 u32 32) u87 87),Z1299,Z1299⟩,⟨Z2197,(R (R Z6698 u64 64) u128 128),Z2197,Z2197⟩,⟨(R Z2891 u128 128),Z7458,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z372 8),(R Z5214 u79 79),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u62 Z1528 62),(R Z5709 u32 32),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2328 109),Z6851,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3255,Z7652,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5315 u20 20) u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z5810,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6985,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3680,(R (R Z7836 u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨Z1107,(R Z5450 u27 27),Z1107,Z1107⟩,⟨Z1995,Z6214,Z1995,Z1995⟩,⟨(R u62 Z2754 62),Z7164,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R (R Z4200 u79 79) u87 87)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4572 u32 32),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5571 u87 87),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2226 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7488 u64 64) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z5234 u79 79) u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5731,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6888,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3392,(R (R Z7681 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z970,(R (R Z5336 u20 20) u87 87),Z970,Z970⟩,⟨Z1886,Z5846,Z1886,Z1886⟩,⟨Z2626,(R (R Z7026 u64 64) u128 128),Z2626,Z2626⟩,Z3756⟩,⟨⟨Z1130,(R Z5469 u32 32),Z1130,Z1130⟩,⟨Z2043,Z6394,Z2043,Z2043⟩,⟨Z2795,Z7222,Z2795,Z2795⟩,(R (R Z4244 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4384 u32 32) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z5500 u60 60),Z1158,Z1158⟩,⟨Z2076,Z6498,Z2076,Z2076⟩,⟨Z2841,(R (R Z7282 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z263 8),Z4648,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1466,(R (R Z5664 u27 27) u32 32),Z1466,Z1466⟩,⟨(R u107 Z2269 107),Z6784,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5271 u32 32) u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1768,(R Z5761 u32 32),Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z6940,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R (R Z7781 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z1038,(R (R Z5394 u20 20) u60 60),Z1038,Z1038⟩,⟨Z1956,Z6008,Z1956,Z1956⟩,⟨Z2672,Z7095,Z2672,Z2672⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4494 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1223 u20 20) u32 32),(R Z5534 u87 87),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,Z7430,Z2870,Z2870⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5199 u20 20) u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1505,(R (R Z5690 u27 27) u60 60),Z1505,Z1505⟩,⟨(R u109 Z2315 109),Z6823,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7619,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5297 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5785 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6969,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7803,Z3632,Z3632⟩⟩,⟨⟨Z1095,(R Z5425 u87 87),Z1095,Z1095⟩,⟨Z1983,Z6088,Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z7139,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4542 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1305 u90 90),(R Z5554 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7466,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5218 u79 79),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u78 Z1553 78),(R (R Z5714 u32 32) u60 60),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6856,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3262 u128 128),Z7657,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z921,(R Z5320 u20 20),Z921,Z921⟩,⟨Z1870,Z5818,Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z7003,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3688,(R (R Z7842 u64 64) u128 128),Z3688,Z3688⟩⟩,⟨⟨Z1111,Z5456,Z1111,Z1111⟩,⟨Z2018,(R (R Z6232 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2770,(R (R Z7171 u64 64) u128 128),Z2770,Z2770⟩,(R (R Z4214 u32 32) u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4576 u32 32),Z194,Z194⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5576 u87 87),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2230 107),Z6735,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,Z7509,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z5250 u27 27) u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1624 u79 79) u87 87),Z5737,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6895,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3432,(R (R Z7686 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5363 u20 20) u32 32),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1890,Z5853,Z1890,Z1890⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7033 u64 64) u128 128),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3761⟩,⟨⟨Z1134,Z5475,Z1134,Z1134⟩,⟨Z2048,(R (R Z6446 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2807,Z7231,Z2807,Z2807⟩,(R (R Z4268 u20 20) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4314 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1143,Z5483,Z1143,Z1143⟩,⟨(R u8 Z2056 8),Z6466,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,Z7239,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z225 65),Z4594,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1327 26),(R Z5583 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2237 107),Z6742,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3033 107),(R (R Z7538 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R (R Z5255 u27 27) u60 60) u79 79),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5744 u60 60),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6902,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3439,(R (R Z7704 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z1018,(R (R Z5375 u20 20) u32 32),Z1018,Z1018⟩,⟨(R u109 Z1925 109),(R Z5861 u60 60),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2661,Z7073,Z2661,Z2661⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4404 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,(R (R (R Z5522 u27 27) u32 32) u87 87),Z1163,Z1163⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨Z2850,Z7411,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z290 78),Z4672,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1487,(R (R Z5671 u27 27) u32 32),Z1487,Z1487⟩,⟨(R u107 Z2276 107),Z6797,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7599,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5281 u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1774,(R Z5768 u32 32),Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z6947,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3517,(R (R Z7786 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨Z1063,(R Z5408 u20 20),Z1063,Z1063⟩,⟨Z1967,Z6034,Z1967,Z1967⟩,⟨Z2677,Z7104,Z2677,Z2677⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4512 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5539 u60 60) u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2175,(R (R Z6672 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2879,Z7441,Z2879,Z2879⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z5205 u20 20) u60 60) u79 79),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1513,(R Z5698 u27 27),Z1513,Z1513⟩,⟨(R u109 Z2321 109),Z6832,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R (R Z7629 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z5303 u79 79),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1837,Z5798,Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6975,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3652,(R (R Z7817 u64 64) u128 128),Z3652,Z3652⟩⟩,⟨⟨Z1100,(R Z5443 u27 27),Z1100,Z1100⟩,⟨Z1988,Z6124,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z7152,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3881⟩⟩,⟨⟨⟨Z139,(R Z4556 u32 32),Z139,Z139⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5560 u87 87),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2216 43),Z6720,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,Z7479,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5225 u32 32) u79 79) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1587,Z5721,Z1587,Z1587⟩,⟨(R u109 Z2357 109),Z6870,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R (R Z7672 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z933 u90 90),(R Z5326 u20 20),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1878,Z5828,Z1878,Z1878⟩,⟨(R u113 Z2604 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3713,(R (R Z7850 u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨Z1122,(R Z5461 u60 60),Z1122,Z1122⟩,⟨Z2025,Z6316,Z2025,Z2025⟩,⟨(R Z2781 u126 126),Z7198,(R Z2781 u126 126),(R Z2781 u126 126)⟩,(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1147,Z5490,Z1147,Z1147⟩,⟨(R u8 Z2062 8),Z6476,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2834,Z7262,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z232 65),(R Z4612 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,(R Z5655 u27 27),Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),Z7567,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z5263 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5751 u60 60),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),Z6912,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3464,(R (R Z7729 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z1025,(R (R Z5381 u20 20) u32 32),Z1025,Z1025⟩,⟨Z1939,(R Z5870 u60 60),Z1939,Z1939⟩,⟨Z2665,Z7079,Z2665,Z2665⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4418 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R (R Z5526 u27 27) u87 87),Z1167,Z1167⟩,⟨Z2092,Z6588,Z2092,Z2092⟩,⟨Z2859,Z7418,Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4712 u60 60),Z300,Z300⟩,⟨Z1493,(R Z5676 u27 27),Z1493,Z1493⟩,⟨(R u45 Z2301 45),Z6811,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),Z7603,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5287 u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1780,(R Z5773 u32 32),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6959,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z7791,Z3540,Z3540⟩⟩,⟨⟨Z1076,(R Z5414 u20 20),Z1076,Z1076⟩,⟨Z1973,Z6054,Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z7112,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4520,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1292,(R (R Z5544 u32 32) u87 87),Z1292,Z1292⟩,⟨Z2193,(R (R Z6686 u64 64) u128 128),Z2193,Z2193⟩,⟨(R Z2888 u128 128),Z7455,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z365 8),(R Z5211 u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1517,(R Z5704 u27 27),Z1517,Z1517⟩,⟨(R u109 Z2325 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z7639,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5309 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,Z5806,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6979,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,(R (R Z7831 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z1104,(R Z5447 u27 27),Z1104,Z1104⟩,⟨Z1992,Z6198,Z1992,Z1992⟩,⟨(R u62 Z2748 62),Z7160,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3886⟩⟩,⟨⟨⟨Z177,(R Z4564 u32 32),Z177,Z177⟩,⟨(R u26 Z1315 26),(R Z5566 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2223 43),Z6725,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2986,Z7484,Z2986,Z2986⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5230 u79 79) u87 87),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1602,Z5727,Z1602,Z1602⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3375,(R (R Z7677 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5332 u20 20) u87 87),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1882,Z5842,Z1882,Z1882⟩,⟨(R u113 Z2614 113),Z7022,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩,⟨⟨Z1126,(R Z5466 u32 32),Z1126,Z1126⟩,⟨Z2035,(R (R Z6348 u64 64) u128 128),Z2035,Z2035⟩,⟨(R Z2785 u126 126),Z7215,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4238 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4378 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1154,(R Z5496 u60 60),Z1154,Z1154⟩,⟨(R u8 Z2067 8),Z6486,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2838 u87 87),(R (R Z7271 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z244,Z4632,Z244,Z244⟩,⟨(R Z1409 u92 92),(R (R Z5660 u27 27) u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2247 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3092,Z7574,Z3092,Z3092⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5268 u32 32) u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1754,(R Z5757 u32 32),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6934,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (R Z7775 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1034,(R Z5389 u20 20),Z1034,Z1034⟩,⟨Z1949,Z5984,Z1949,Z1949⟩,⟨Z2669,Z7089,Z2669,Z2669⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4477 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1204 8),(R (R Z5531 u27 27) u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2100 u72 72),(R (R Z6598 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2866 u64 64),Z7425,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z320,(R (R (R Z5194 u20 20) u79 79) u87 87),Z320,Z320⟩,⟨Z1501,(R Z5686 u27 27),Z1501,Z1501⟩,⟨(R u45 Z2312 45),Z6820,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),Z7612,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u78 Z722 78),(R Z5293 u79 79),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u43 Z1789 43),(R (R Z5780 u32 32) u60 60),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6966,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7797,Z3595,Z3595⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5422 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1980,Z6068,Z1980,Z1980⟩,⟨(R u113 Z2708 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4536,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1301 u90 90),(R (R (R Z5548 u32 32) u60 60) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2201,(R (R Z6700 u64 64) u128 128),Z2201,Z2201⟩,⟨(R Z2892 u128 128),Z7459,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5215 u79 79),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5710 u32 32),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨Z2329,Z6852,Z2329,Z2329⟩,⟨(R Z3258 u128 128),Z7654,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5316 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,(R Z5811 u60 60),Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6987,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3683,Z7837,Z3683,Z3683⟩⟩,⟨⟨Z1108,(R (R Z5451 u27 27) u60 60),Z1108,Z1108⟩,⟨Z1996,Z6216,Z1996,Z1996⟩,⟨Z2757,(R (R Z7166 u64 64) u128 128),Z2757,Z2757⟩,(R (R Z4205 u27 27) u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4573 u32 32),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5572 u87 87),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2227 107),Z6731,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2996 u90 90),Z7489,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5247 u27 27) u79 79),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1621 u79 79),Z5732,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6889,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3395,Z7682,Z3395,Z3395⟩⟩,⟨⟨Z971,(R (R (R Z5337 u20 20) u60 60) u87 87),Z971,Z971⟩,⟨Z1887,(R Z5847 u60 60),Z1887,Z1887⟩,⟨Z2628,Z7027,Z2628,Z2628⟩,Z3758⟩,⟨⟨Z1131,(R (R Z5470 u32 32) u60 60),Z1131,Z1131⟩,⟨Z2044,Z6404,Z2044,Z2044⟩,⟨Z2796,Z7223,Z2796,Z2796⟩,(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4388 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1159,Z5502,Z1159,Z1159⟩,⟨Z2077,Z6506,Z2077,Z2077⟩,⟨Z2843,Z7283,Z2843,Z2843⟩⟩,⟨⟨(R Z272 u14 14),Z4652,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1467,(R (R Z5666 u27 27) u32 32),Z1467,Z1467⟩,⟨(R u107 Z2270 107),Z6789,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3102 u92 92),Z7584,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5273 u32 32) u79 79),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1769,(R Z5762 u32 32),Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z6942,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,Z7782,Z3498,Z3498⟩⟩,⟨⟨(R Z1039 u92 92),(R Z5396 u20 20),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1959,Z6014,Z1959,Z1959⟩,⟨Z2673,Z7098,Z2673,Z2673⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4495 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,(R Z5535 u87 87),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6638,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,Z7432,Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z5200 u20 20) u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1506,(R Z5692 u27 27),Z1506,Z1506⟩,⟨(R u109 Z2316 109),Z6824,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7622 u64 64) u128 128),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5298 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5787 u32 32) u60 60),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R (R Z7807 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z1096,(R Z5426 u87 87),Z1096,Z1096⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R u113 Z2718 113),Z7141,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4544 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,(R Z5555 u87 87),Z1306,Z1306⟩,⟨Z2206,Z6714,Z2206,Z2206⟩,⟨(R u113 Z2930 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z406,(R (R Z5219 u60 60) u79 79),Z406,Z406⟩,⟨(R u78 Z1559 78),(R Z5716 u32 32),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R (R Z7659 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z922,(R Z5321 u20 20),Z922,Z922⟩,⟨Z1874,Z5819,Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z7004,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,Z7843,Z3707,Z3707⟩⟩,⟨⟨Z1112,Z5457,Z1112,Z1112⟩,⟨Z2020,Z6300,Z2020,Z2020⟩,⟨Z2772,(R (R Z7172 u64 64) u128 128),Z2772,Z2772⟩,(R (R Z4216 u32 32) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4578 u32 32) u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5577 u87 87),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2232 107),Z6736,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3011 43),Z7531,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5251 u27 27) u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u80 Z1654 80),Z5738,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2435,Z6896,Z2435,Z2435⟩,⟨Z3433,(R (R Z7687 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R Z984 u87 87),(R Z5364 u20 20),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1892 45),(R Z5854 u60 60),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u20 20),(R (R Z7036 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3762⟩,⟨⟨Z1137,Z5476,Z1137,Z1137⟩,⟨Z2049,(R (R Z6448 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2810,Z7233,Z2810,Z2810⟩,(R (R Z4274 u20 20) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4316 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1144,Z5484,Z1144,Z1144⟩,⟨Z2057,Z6470,Z2057,Z2057⟩,⟨Z2821,Z7244,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z226 65),Z4596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1397,(R (R Z5585 u60 60) u87 87),Z1397,Z1397⟩,⟨(R u107 Z2238 107),Z6743,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),(R (R Z7556 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5257 u27 27) u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5746,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u80 Z2474 80),Z6904,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3460,(R (R Z7711 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1019,(R (R Z5376 u20 20) u32 32),Z1019,Z1019⟩,⟨(R u109 Z1930 109),(R Z5863 u60 60),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,Z7074,Z2662,Z2662⟩,Z3769⟩⟩,⟨⟨⟨Z35,(R Z4406 u87 87),Z35,Z35⟩,⟨Z1164,(R (R Z5523 u27 27) u87 87),Z1164,Z1164⟩,⟨Z2086,Z6580,Z2086,Z2086⟩,⟨Z2852,Z7414,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z291 78),(R Z4684 u60 60),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1488,(R Z5672 u27 27),Z1488,Z1488⟩,⟨(R Z2294 u76 76),Z6806,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7600,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5282 u60 60) u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1775,(R Z5769 u32 32),Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z6950,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,Z7787,Z3519,Z3519⟩⟩,⟨⟨Z1064,(R (R Z5409 u20 20) u60 60),Z1064,Z1064⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨Z2678,Z7109,Z2678,Z2678⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4514 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5541 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2176,Z6674,Z2176,Z2176⟩,⟨Z2882,Z7442,Z2882,Z2882⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z5207 u20 20) u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1514,(R (R Z5699 u27 27) u60 60),Z1514,Z1514⟩,⟨(R u109 Z2322 109),Z6834,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5304 u60 60) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R Z5799 u60 60),Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6976,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3653,(R (R Z7822 u64 64) u128 128),Z3653,Z3653⟩⟩,⟨⟨Z1101,(R (R Z5444 u27 27) u32 32),Z1101,Z1101⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨Z2731,(R (R Z7157 u64 64) u128 128),Z2731,Z2731⟩,Z3882⟩⟩,⟨⟨⟨Z141,(R Z4558 u32 32),Z141,Z141⟩,⟨(R u26 Z1312 26),(R Z5561 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2217 43),Z6722,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2956 26),Z7480,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z455,(R (R Z5226 u79 79) u87 87),Z455,Z455⟩,⟨Z1588,(R Z5722 u60 60),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3337,Z7673,Z3337,Z3337⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5329 u20 20) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1879,(R Z5829 u60 60),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z7016,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,(R (R Z7851 u64 64) u128 128),Z3715,Z3715⟩⟩,⟨⟨Z1123,Z5463,Z1123,Z1123⟩,⟨Z2026,Z6334,Z2026,Z2026⟩,⟨(R Z2782 u126 126),Z7200,(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4234 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1149,Z5493,Z1149,Z1149⟩,⟨Z2063,Z6478,Z2063,Z2063⟩,⟨(R Z2835 u87 87),Z7263,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,(R Z5657 u27 27),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z6751,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),Z7569,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z5264 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R Z5753 u32 32),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6913,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,(R (R Z7732 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z1027,(R Z5382 u20 20),Z1027,Z1027⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨Z2666,(R (R Z7081 u64 64) u128 128),Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4420 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1172,(R (R Z5527 u27 27) u87 87),Z1172,Z1172⟩,⟨(R Z2097 u72 72),Z6590,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2861 u64 64),Z7419,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z4720,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1497,(R Z5679 u27 27),Z1497,Z1497⟩,⟨(R u45 Z2309 45),Z6812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3147 109),(R (R Z7604 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5288 u79 79),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1781,(R Z5775 u32 32),Z1781,Z1781⟩,⟨(R u113 Z2519 113),Z6960,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3545,(R (R Z7793 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z1077,(R (R Z5416 u20 20) u60 60),Z1077,Z1077⟩,⟨Z1975,Z6056,Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z7113,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1293,(R (R Z5545 u32 32) u87 87),Z1293,Z1293⟩,⟨Z2195,(R (R Z6688 u64 64) u128 128),Z2195,Z2195⟩,⟨Z2889,Z7456,Z2889,Z2889⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z5212 u32 32) u79 79),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1519,(R (R Z5706 u27 27) u60 60),Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z6849,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3250,Z7641,Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5311 u60 60) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z5807,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z6980,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,Z7833,Z3672,Z3672⟩⟩,⟨⟨Z1105,(R Z5448 u27 27),Z1105,Z1105⟩,⟨Z1993,Z6206,Z1993,Z1993⟩,⟨(R u62 Z2749 62),(R (R Z7162 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨Z183,(R Z4568 u32 32),Z183,Z183⟩,⟨(R u26 Z1316 26),(R Z5567 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2224 43),Z6727,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2993 u126 126),(R (R Z7485 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5231 u79 79) u87 87),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1605,Z5728,Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6883 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3378,Z7678,Z3378,Z3378⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5333 u20 20) u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1884,Z5843,Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z7023,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3739⟩,⟨⟨Z1127,(R Z5467 u32 32),Z1127,Z1127⟩,⟨Z2038,Z6366,Z2038,Z2038⟩,⟨(R Z2786 u126 126),Z7218,(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R Z4239 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4380 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,Z5498,Z1155,Z1155⟩,⟨(R u8 Z2068 8),(R (R Z6490 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2839 u87 87),Z7274,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z247,Z4636,Z247,Z247⟩,⟨(R Z1410 u92 92),(R Z5662 u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6780,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3099 u128 128),Z7575,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5269 u32 32) u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,(R (R Z5758 u32 32) u60 60),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6935,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,Z7776,Z3491,Z3491⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5392 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1950,Z5988,Z1950,Z1950⟩,⟨Z2670,Z7090,Z2670,Z2670⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4488 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1211 8),(R (R Z5532 u32 32) u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2101 u72 72),(R (R Z6599 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2867,Z7428,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z5197 u20 20) u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1503,(R Z5687 u27 27),Z1503,Z1503⟩,⟨(R u109 Z2313 109),Z6821,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3176 62),(R (R Z7617 u64 64) u128 128),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z736,(R Z5294 u79 79),Z736,Z736⟩,⟨(R u107 Z1815 107),(R Z5782 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z6967,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,Z7798,Z3613,Z3613⟩⟩,⟨⟨Z1093,(R Z5423 u87 87),Z1093,Z1093⟩,⟨Z1981,Z6074,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z7120,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4538,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1302 u90 90),(R (R Z5550 u32 32) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2202,(R (R Z6706 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5216 u79 79),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1547,(R Z5711 u32 32),Z1547,Z1547⟩,⟨(R u45 Z2330 45),Z6853,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3260 u128 128),Z7655,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,(R (R Z5317 u20 20) u32 32),Z883,Z883⟩,⟨Z1867,Z5813,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6988,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3684,(R (R Z7839 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z1109,(R Z5453 u27 27),Z1109,Z1109⟩,⟨Z2006,Z6218,Z2006,Z2006⟩,⟨Z2763,Z7167,Z2763,Z2763⟩,(R (R Z4207 u27 27) u79 79)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4574 u32 32),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5573 u87 87),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2228 107),Z6733,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7492,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,(R (R (R Z5248 u27 27) u32 32) u79 79),Z512,Z512⟩,⟨(R (R Z1622 u79 79) u87 87),Z5734,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6892,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3397,Z7683,Z3397,Z3397⟩⟩,⟨⟨Z972,(R (R Z5339 u20 20) u87 87),Z972,Z972⟩,⟨Z1888,Z5849,Z1888,Z1888⟩,⟨Z2640,(R (R Z7030 u64 64) u128 128),Z2640,Z2640⟩,Z3759⟩,⟨⟨Z1132,Z5473,Z1132,Z1132⟩,⟨Z2046,Z6414,Z2046,Z2046⟩,⟨Z2797,(R (R Z7226 u64 64) u128 128),Z2797,Z2797⟩,(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4392 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,Z5505,Z1160,Z1160⟩,⟨Z2078,Z6520,Z2078,Z2078⟩,⟨Z2844,Z7288,Z2844,Z2844⟩⟩,⟨⟨(R u78 Z281 78),Z4656,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1468,(R (R Z5667 u27 27) u32 32),Z1468,Z1468⟩,⟨(R u107 Z2271 107),Z6790,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z5274 u32 32) u60 60) u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1770,(R Z5764 u32 32),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z6943,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,Z7783,Z3500,Z3500⟩⟩,⟨⟨(R Z1040 u92 92),(R Z5399 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨Z2674,Z7101,Z2674,Z2674⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4496 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1240,(R Z5536 u87 87),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6646,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R (R Z7433 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5202 u20 20) u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1507,(R Z5694 u27 27),Z1507,Z1507⟩,⟨(R u109 Z2317 109),Z6825,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7623,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z5299 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),Z5789,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),Z6971,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R (R Z7811 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z1097,(R Z5427 u87 87),Z1097,Z1097⟩,⟨Z1985,(R (R Z6098 u64 64) u128 128),Z1985,Z1985⟩,⟨(R u113 Z2719 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5556 u60 60) u87 87),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u43 Z2212 43),Z6716,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),Z7475,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5221 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5718,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6862 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3317,(R (R Z7666 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z930 u90 90),(R Z5322 u20 20),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1875,Z5823,Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z7005,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,(R (R Z7845 u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z1113,Z5458,Z1113,Z1113⟩,⟨Z2021,Z6302,Z2021,Z2021⟩,⟨Z2773,Z7190,Z2773,Z2773⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4580 u32 32) u60 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1324 26),(R (R Z5578 u60 60) u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2233 107),Z6737,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),Z7533,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5252 u27 27) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u80 Z1659 80),Z5739,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R Z2456 u64 64),Z6897,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3434,Z7701,Z3434,Z3434⟩⟩,⟨⟨(R Z985 u87 87),(R Z5372 u20 20),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1899 45),Z5856,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7050,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3763⟩,⟨⟨Z1139,Z5477,Z1139,Z1139⟩,⟨Z2050,Z6452,Z2050,Z2050⟩,⟨Z2815,Z7234,Z2815,Z2815⟩,(R Z4280 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30876 ok30876)
