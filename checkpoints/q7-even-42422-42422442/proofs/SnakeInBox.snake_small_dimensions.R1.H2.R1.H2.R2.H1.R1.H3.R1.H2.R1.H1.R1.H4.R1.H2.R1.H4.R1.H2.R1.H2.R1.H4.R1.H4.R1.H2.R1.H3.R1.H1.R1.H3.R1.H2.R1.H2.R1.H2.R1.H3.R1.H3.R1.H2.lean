import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s37780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 161630826807302) (lf 810731500105793560) (lf 161630826807302) (lf 161630826807302)) (node (lf 57729796874309) (lf 9371864833728054919240) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1153055654421626892) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 98964368424988) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 950357387842568212) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 882808892064038948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3422724115) (lf 116561319460892) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 1144001175226941470) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 140752455090226) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023667) (lf 1098981674983522352) (lf 2023667) (lf 2023667))) (node (node (lf 12416393353) (lf 123151745310784) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 7600959377255090946100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 7674638242969750470664) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 1098992670905106512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 127555698294948) (lf 927825091357048856) (lf 127555698294948) (lf 127555698294948)) (node (lf 128107668971721) (lf 1144026463994871884) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 9002947934765865107470) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819193999) (lf 139646432968732) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 950363985986175012) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 103365501861926) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 86869740380190) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 6862999537914772619308) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 129756533588076) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 1153052358302613552) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279038238836817932) (lf 954875284275494988) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564859) (lf 900822184887844922) (lf 1564859) (lf 1564859)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9002947964452679057476) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 954846692208443416) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 116011094310920) (lf 13893197963) (lf 13893197963)) (node (lf 1108016365787996358) (lf 7674674278363839266836) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 112161729912970) (lf 89620398440472) (lf 112161729912970) (lf 112161729912970)) (node (lf 1466419) (lf 1008922871206674460) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 950356289807319082) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260282928) (lf 140753326932006) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 954862087049461892) (lf 878304193998700596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974287270038) (lf 94566322012204) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973385241) (lf 140751447679056) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902398014) (lf 1044938479991849016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095695) (lf 116561319788628) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 9371873833230728282170) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 8707601870102859120652) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 1153052362060709992) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292645) (lf 837764092583575580) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1071933684510777356) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 103365099175972) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288457229) (lf 89620801110044) (lf 3288457229) (lf 3288457229)) (node (lf 133603213598867) (lf 8264952079822667284510) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 936845485086998576) (lf 1728707) (lf 1728707)) (node (lf 7852564565) (lf 9002947950159027896362) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237127) (lf 954870335869190202) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957909018) (lf 1144008871808827436) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761883) (lf 846754804398145544) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 1153055657374416952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 927825091356753944) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 112158508154944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 9002839847275296391180) (lf 1892581) (lf 1892581)) (lf 3227943)))) (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 1324114368157466630) (lf 7822230218754297856024) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874249) (lf 8265096218100487585864) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 846770197963816974) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 918836583665713180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929432590) (lf 1062965520469164052) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 1071960076413943844) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 13087244316) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 9371846796239801221150) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 1044951124375568440) (lf 729159) (lf 729159)) (node (lf 7986815033) (lf 8560172052492199690288) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269787) (lf 139648916504640) (lf 1269787) (lf 1269787)) (node (lf 103916332548268) (lf 918833288352202804) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321749) (lf 846777894142672904) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 1099005865044639848) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432214152) (lf 1143997876692058136) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8560262142083443769540) (lf 1008919574550937678) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 846766899831537684) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946263557) (lf 3441021) (lf 1946263557) (lf 1946263557)) (node (lf 104465417191566) (lf 1008916274136809500) (lf 104465417191566) (lf 104465417191566)) (node (lf 53331750412361) (lf 1062965521542905892) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 103366441500710) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840616371656237060) (lf 878304193461829676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023635) (lf 134153036005471) (lf 2023635) (lf 2023635)) (node (lf 16846315707) (lf 1153022671622438962) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164980977407000588) (lf 1144026463994478627) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 1008908577555349562) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 9002947931467330224136) (lf 1040479) (lf 1040479)) (node (lf 3195157) (lf 1153052359644790852) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 774706000279355420) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 936823495659749384) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 936852086518841364) (lf 7047258185) (lf 7047258185))) (node (node (lf 5301723143) (lf 878304192119652376) (lf 5301723143) (lf 5301723143)) (node (lf 11289920815357093109794) (lf 1144037459110920220) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 114912858317001) (lf 122608164356138) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679219) (lf 846774597889441834) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 918841538447507508) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 900814491796176940) (lf 1515577) (lf 1515577)) (node (lf 729161) (lf 1071986467847127148) (lf 729161) (lf 729161)) (node (lf 141304358985975) (lf 140750106329144) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15100797081) (lf 123158389555296) (lf 15100797081) (lf 15100797081)) (node (lf 1613893) (lf 1008908579434659898) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 846770197829599244) (lf 17248821465) (lf 17248821465)) (node (lf 3440927) (lf 1153055660998295662) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 103915460059301) (lf 927836086473162780) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 950340894765252622) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 8707628904894762926116) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219407) (lf 98959536447516) (lf 5436219407) (lf 5436219407)) (node (lf 31339638579221) (lf 7379535385880762466334) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 1098994319367241776) (lf 64327672045637) (lf 64327672045637)) (node (lf 134705544077493) (lf 1153055656434892842) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330428896601853558792) (lf 1144021520219095098) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105016045559963) (lf 7822257255745224917044) (lf 105016045559963) (lf 105016045559963)) (node (lf 614427) (lf 7674512142180183867400) (lf 614427) (lf 614427)) (node (lf 17249059040) (lf 1062953978281427006) (lf 17249059040) (lf 17249059040))) (node (node (lf 10773348927599370608674) (lf 6641539518842936737816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 113258019799104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 936852085981970444) (lf 1876131) (lf 1876131)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 7379535382582227583000) (lf 12416491657) (lf 12416491657)) (node (lf 99135754527527676485861384) (lf 1144024264971616328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564549) (lf 846777894545326094) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 102262903357468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532717199) (lf 116009482895396) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 878304192522305566) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447573) (lf 7822347315643144585246) (lf 103916265447573) (lf 103916265447573)) (node (lf 679959) (lf 140751649833016) (lf 679959) (lf 679959)) (node (lf 1693418338862694456) (lf 8781587024572645507120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3959660571) (lf 954873085252239432) (lf 3959660571) (lf 3959660571)) (node (lf 12685050028) (lf 927840487606960180) (lf 12685050028) (lf 12685050028)) (node (lf 6241820749) (lf 882808890184990728) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 140753327587436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380184383522) (lf 9371846792941266337816) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769480) (lf 9371954912317672259668) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 846770198366470164) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 130854635831438) (lf 954875276826345500) (lf 130854635831438) (lf 130854635831438)) (node (lf 6510223439) (lf 140752454975524) (lf 6510223439) (lf 6510223439)) (node (lf 7449944145) (lf 127555966140454) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 918828892922937388) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416606359) (lf 7822257251347178405932) (lf 12416606359) (lf 12416606359)) (node (lf 2023623) (lf 1062965523287736382) (lf 2023623) (lf 2023623)) (node (lf 1711436586065756268) (lf 1062952878098710578) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960982613777399830) (lf 954876376337989699) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 8265042167208377647162) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 846754804666581004) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 1153049061915164752) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 900806791724777500) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 950340894631034892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 140750106034196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113810124955787) (lf 918823944382414872) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550840499) (lf 774706001621647390) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322191048) (lf 1062965521945559082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16846315699) (lf 855787294702420010) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 98964368424995) (lf 10268893331) (lf 10268893331)) (node (lf 4362543129) (lf 9371864818334892130348) (lf 4362543129) (lf 4362543129)) (node (lf 14564368585) (lf 140753864646772) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953151) (lf 1153029269094957112) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1835166) (lf 139651063988348) (lf 1835166) (lf 1835166)) (node (lf 97926681115943859833552900) (lf 927851479636181056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 846773496364531724) (lf 876645) (lf 876645)) (lf 3178789))) (node (node (node (lf 1677795335) (lf 3490145) (lf 1677795335) (lf 1677795335)) (node (lf 130304812884139) (lf 1144008871808172060) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 950357387439915022) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1153018272636338212) (lf 1941613) (lf 1941613))) (node (node (lf 5436219401) (lf 107214866432028) (lf 5436219401) (lf 5436219401)) (node (lf 64324987412501) (lf 837756400431480862) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 116011094655026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 8560118009296671146032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573028832560971784) (lf 113260637044800) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001394393267) (lf 900818886352961588) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810635) (lf 7674584199774221926408) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 1044942878306795588) (lf 3195139) (lf 3195139))) (node (node (lf 12148121765) (lf 711652312329994264) (lf 12148121765) (lf 12148121765)) (node (lf 13893181639) (lf 1144030862041055296) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 1098981672567603212) (lf 1892515) (lf 1892515)) (lf 3326251)))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 15637881009) (lf 837753101896597528) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614601) (lf 8265096220299510841420) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 1062952875682791438) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 16040468651) (lf 113254932676636) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092566125297806) (lf 103365099544612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 1153049058962374692) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190542357) (lf 954849988058570782) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 954849990743326750) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 122609506680912) (lf 974871) (lf 974871)) (node (lf 8523849851) (lf 8781695110963702595632) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550660251) (lf 927853686511222860) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 9371900851529957670964) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 1071960074534895624) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 1153035866567475262) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 7822347312344609701912) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 116007603847176) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 846774596413046804) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 954876376337989660) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 14161510438) (lf 5436448841) (lf 5436448841)) (node (lf 7315726385) (lf 17181409318) (lf 7315726385) (lf 7315726385))) (node (node (lf 810731505810817156) (lf 1008913530458210348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259543) (lf 918828887084367916) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 1044951125986181200) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037532) (lf 1153055656971763762) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579287) (lf 1144027568137027662) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028280) (lf 918836586887086138) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 6272631652368769122316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 1153052360450097232) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 1008893184392282140) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 950367282910494732) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 1153049057888632852) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 1008913529116033048) (lf 13892706439) (lf 13892706439)) (node (lf 133603213615283) (lf 810734798640676894) (lf 133603213615283) (lf 133603213615283)) (node (lf 123159329751240) (lf 950360688256548912) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852679253) (lf 1062952877561839658) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546515) (lf 102265520652346) (lf 10671546515) (lf 10671546515)) (node (lf 1515673) (lf 954857687324721196) (lf 1515673) (lf 1515673)) (node (lf 14564270233) (lf 846753704886501384) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 1153035866164822072) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 319523) (lf 837753097467166744) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1144024264971190336) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 846774595876175884) (lf 942183) (lf 942183)) (lf 3309861))) (node (node (node (lf 10268778631) (lf 3195235) (lf 10268778631) (lf 10268778631)) (node (lf 130304007577765) (lf 918833285130780700) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 950349691261059092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 846777896021721124) (lf 8389501005) (lf 8389501005))) (node (node (lf 1225023082331226120) (lf 112163272884252) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 64324987297813) (lf 927828389891932190) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 1062965522482430002) (lf 134705007206597) (lf 134705007206597)) (node (lf 974963) (lf 936852088397889584) (lf 974963) (lf 974963))) (node (node (lf 10268876937) (lf 116553870237760) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 1008905279020466228) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 846770197561163784) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 140750643232836) (lf 3285391) (lf 3285391))) (node (node (lf 15369412773) (lf 7822194189957278826520) (lf 15369412773) (lf 15369412773)) (node (lf 13893165191) (lf 7600977402648716738632) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 9002947933666353479692) (lf 1990851) (lf 1990851)) (lf 3195187))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 90117) (lf 90117)) (node (lf 161635054706722) (lf 7379508360984463310872) (lf 161635054706722) (lf 161635054706722)) (node (lf 44535120437257) (lf 7822347338732888768584) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 846758103335731214) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884133) (lf 1144013269854748700) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 950360686377500692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 936852087592583204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 123156241842204) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 7822320294045380313118) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 116011094704184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 140750106263600) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877001) (lf 123158389325888) (lf 14563877001) (lf 14563877001)) (node (lf 9224227824150619963546) (lf 900818889842688052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 8560081958509419560968) (lf 2056347) (lf 2056347)) (node (lf 3449251) (lf 140751448539216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 127555161325704) (lf 954846689523925016) (lf 127555161325704) (lf 127555161325704)) (node (lf 119311039013001) (lf 8265096221399022469198) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1153049057485979662) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 16040583339) (lf 918844280247222300) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 950367284521107492) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 103365904564262) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 107212987924510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 810742495222071340) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023641) (lf 129757338894444) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 1153055656837546032) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 918836583665762362) (lf 12819325087) (lf 12819325087)) (node (lf 123160135106764) (lf 8560226073697495678984) (lf 123160135106764) (lf 123160135106764)) (node (lf 3490065) (lf 1153035866970128452) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 9371900836136794882072) (lf 15772115115) (lf 15772115115)) (node (lf 8634004080183119200394) (lf 122608164077576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 9002839851673342902292) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 107212584484888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 32439150206995) (lf 116556554731548) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510223433) (lf 950357389318963242) (lf 6510223433) (lf 6510223433)) (node (lf 1657385142991847472) (lf 846773498377797674) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 954862087250813060) (lf 98966985769012) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135252279705750) (lf 1144008871808335916) (lf 135252279705750) (lf 135252279705750)) (node (lf 6510288969) (lf 140752455336016) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544365527102) (lf 1062952878501363768) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031895) (lf 1144030862041055267) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 8265096210403906191418) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 1153011673955860492) (lf 17248821469) (lf 17248821469)) (node (lf 3522845) (lf 1153055660595642472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511147) (lf 94562295316508) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 1098994316951322636) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 140748494520356) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940877) (lf 107212987154460) (lf 5435940877) (lf 5435940877)) (node (lf 8929061900174174208146) (lf 810734802667208734) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990867) (lf 950373882396278832) (lf 1990867) (lf 1990867)) (node (lf 7852433461) (lf 1153035865225297962) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 837768491032854580) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 680011) (lf 7674485120582419595272) (lf 680011) (lf 680011)) (node (lf 2105598) (lf 882809993186279486) (lf 2105598) (lf 2105598))) (node (node (lf 1466531) (lf 954846689523630104) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1144026463994478656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1153022669072302092) (lf 1925349) (lf 1925349)) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 810731504132325400) (lf 12416589989) (lf 12416589989)) (node (lf 99135754527527676485877828) (lf 954873080487510088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 846773496498749454) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 927843783054671900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 1071972719723921428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307833036972) (lf 1098981674178215972) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12013756563) (lf 139648916504604) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 7822338308443889827870) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 1062965522885083192) (lf 974937) (lf 974937)) (node (lf 7852597305) (lf 1153029268558086192) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080612379) (lf 139651063988288) (lf 2080612379) (lf 2080612379)) (node (lf 103916332548268) (lf 9371864822732938641460) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321741) (lf 7674674271766769500168) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 140753059151976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 7600959361861928157208) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 9371954909019137376334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455))) (node (node (lf 3020005381) (lf 3473789) (lf 3020005381) (lf 3020005381)) (node (lf 130854635831466) (lf 109959484866588) (lf 130854635831466) (lf 130854635831466)) (node (lf 5436465225) (lf 1071972720797663268) (lf 5436465225) (lf 5436465225)) (node (lf 7449976937) (lf 104466221613094) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516071190675) (lf 94568939257900) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 810742499248603180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 17181409363) (lf 1728663) (lf 1728663)) (node (lf 16846250171) (lf 882808893003563058) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279072873654419468) (lf 1144026463994478659) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140200551866527) (lf 102262903406650) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 1153035862943596552) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 8707908152260916215888) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 810734797835190300) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 1004417075240370184) (lf 59928820162573) (lf 59928820162573)) (node (lf 860233) (lf 1044938477575929876) (lf 860233) (lf 860233))) (node (node (lf 5301854223) (lf 89620398735384) (lf 5301854223) (lf 5301854223)) (node (lf 11289920812058490978322) (lf 139646433460252) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085573325) (lf 950367284923760682) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577896691) (lf 846777896424374314) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910023) (lf 927848737702264884) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542169) (lf 9371846803936382615596) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 1099008065611399276) (lf 5973286937) (lf 5973286937)) (node (lf 141304358985967) (lf 7674701319752812838968) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1294488) (lf 1144037461594194016) (lf 1294488) (lf 1294488)) (node (lf 46734412161093) (lf 9371954898024021098554) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 8707628891700623392780) (lf 17248821457) (lf 17248821457)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 954857684640038940) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 950349690858405902) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 1153014974101405732) (lf 16846250155) (lf 16846250155))) (node (node (lf 3288440841) (lf 98966985670684) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864371) (lf 7527109338470707314718) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 140751649767472) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 846774598292095024) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573011789929414664) (lf 109962102112320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528627387) (lf 8264979113515059462196) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007643) (lf 9002677715489687502856) (lf 1007643) (lf 1007643)) (node (lf 2105568) (lf 1071961177536184382) (lf 2105568) (lf 2105568))) (node (node (lf 10773348923200854310916) (lf 6862900447727854010392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1144027563506122816) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1044938477039058956) (lf 1925351) (lf 1925351)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 7527109335172172431384) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 7822347340931912024140) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 882808890587643918) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 1144016568389681180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 950352990869733412) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735147) (lf 8707800041680603316260) (lf 8523735147) (lf 8523735147))) (node (node (lf 46732801122323) (lf 89620801388574) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859493557) (lf 8265069173412979130398) (lf 134702859493557) (lf 134702859493557)) (node (lf 778263) (lf 140752455139384) (lf 778263) (lf 778263)) (node (lf 1693418338057388088) (lf 9002947953457562779696) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 3959676955) (lf 1008916280780783688) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 9371873829932193398836) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 936852085713534984) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 1099009163579523182) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 7822338305145354944536) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443753096) (lf 1144030862041382996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 846773496901402644) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 130854635782286) (lf 1008918473160097820) (lf 130854635782286) (lf 130854635782286)) (node (lf 663631) (lf 116009885581350) (lf 663631) (lf 663631)) (node (lf 7449944113) (lf 129754989428774) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235077) (lf 918828887084392492) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577405107) (lf 837764097012875308) (lf 16577405107) (lf 16577405107)) (node (lf 1630359) (lf 950373883738456132) (lf 1630359) (lf 1630359)) (node (lf 1711436586065756252) (lf 1098981675117740082) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777399822) (lf 954876383787122766) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 900822188377571386) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 7674485122781442850828) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 8781713142954398154832) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 918821190502694940) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 950352989259120652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 8781587009179482718228) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 918841536568459288) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322191048) (lf 1071972721200316458) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056519836713138) (lf 882808892466692138) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 98966986260532) (lf 10671562903) (lf 10671562903)) (node (lf 1405158271937314840) (lf 7822347323339725979692) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564368537) (lf 140753864745076) (lf 14564368537) (lf 14564368537)) (node (lf 141304358887615) (lf 8560226100085774745656) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15033680024) (lf 711652306021744664) (lf 15033680024) (lf 15033680024)) (node (lf 117111747322053) (lf 954873077803057216) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 7674638245168773726220) (lf 942181) (lf 942181)) (lf 3195173))) (node (node (node (lf 1677795333) (lf 3514795) (lf 1677795333) (lf 1677795333)) (node (lf 130303739125901) (lf 837768490630152220) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 950360685974847502) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501035) (lf 846774597486788644) (lf 8389501035) (lf 8389501035))) (node (node (lf 1225005487863463944) (lf 10939269148) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 31339638464533) (lf 9371783745845017919518) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 950367285460631602) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 8707691961886615994416) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893333) (lf 113262784528448) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 918833285130879028) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056413) (lf 1153011673687425032) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 1062957276816310340) (lf 3219847) (lf 3219847))) (node (node (lf 11611185285) (lf 9371657641756916432920) (lf 11611185285) (lf 11611185285)) (node (lf 15503794375) (lf 123153624596544) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 140750105968652) (lf 1990891) (lf 1990891)) (lf 3440941)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 15637815433) (lf 9371783742546483036184) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 954875279510765644) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1071960074937548814) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 12819243151) (lf 116553870213148) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125265038) (lf 116011094540324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 8781713118765142343716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074117) (lf 954849988058832926) (lf 46730922074117) (lf 46730922074117)) (node (lf 103915996881045) (lf 9371900839435329765406) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038938879508502) (lf 127555966140499) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615731) (lf 1153049059767681072) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 954875276826345507) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 1008905280899776564) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369885) (lf 1098981672299167752) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 1153051259730493502) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 927825094444171288) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 950352988990685192) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 7674647256766074994708) (lf 15638257863) (lf 15638257863))) (node (node (lf 94567463469188) (lf 3506559) (lf 94567463469188) (lf 94567463469188)) (node (lf 401453) (lf 1008919572671741980) (lf 401453) (lf 401453)) (node (lf 6510223437) (lf 14966816806) (lf 6510223437) (lf 6510223437)) (node (lf 7315529777) (lf 1098992666072973350) (lf 7315529777) (lf 7315529777))) (node (node (lf 954846693886673028) (lf 94568939749420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454259) (lf 927836086473326636) (lf 16577454259) (lf 16577454259)) (node (lf 6510288981) (lf 1062965524495695952) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 855787295641944120) (lf 2089087) (lf 2089087))) (node (node (lf 10671579279) (lf 1008922871206674467) (lf 10671579279) (lf 10671579279)) (node (lf 175926223028272) (lf 9371864826031473524794) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 6493992581253686394892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 1153055658985029712) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 86869740339228) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 950373879980359692) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 1153051256911921172) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892837519) (lf 89620399226904) (lf 13892837519) (lf 13892837519)) (node (lf 12550824083) (lf 7379508364282998194206) (lf 12550824083) (lf 12550824083)) (node (lf 123159329734856) (lf 116011094638640) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389566565) (lf 1071960076816597034) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237139) (lf 107214866481210) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 9371900847131911159852) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627771322520) (lf 7231754255613330292744) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445881521099733975230) (lf 8707908139066776682552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 352291) (lf 83567178907672) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 927853678659469376) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 1153019370537369612) (lf 843843) (lf 843843)) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511117) (lf 927840484519739420) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 116008409153556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 7674674287159932289060) (lf 8389500973) (lf 8389500973))) (node (node (lf 1225023082331209736) (lf 113260637044764) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 11363716797751741530132) (lf 954849988058808350) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134705007206549) (lf 1071972721737187378) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040503) (lf 1044938479454978096) (lf 1040503) (lf 1040503))) (node (node (lf 12416393365) (lf 116561319460928) (lf 12416393365) (lf 12416393365)) (node (lf 138001260109995) (lf 98964368523316) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 7674611221371986198536) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 1044949475376562256) (lf 3293443) (lf 3293443))) (node (node (lf 15369281669) (lf 774702707113295896) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 7822338331533634011208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 1153035863212032012) (lf 1990819) (lf 1990819)) (lf 3227955))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 155653) (lf 155653)) (node (lf 1324114368157466630) (lf 7527082313574408159256) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933166948361) (lf 927851482723237960) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 846766899428884494) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490135177) (lf 3441009) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 102258876825628) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 116011094409236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233612) (lf 1044938478649671716) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10403094675) (lf 123158389325852) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 8265042151815214858270) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 122608164470840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089207) (lf 1153025970023153712) (lf 2089207) (lf 2089207))) (node (node (lf 119309428007049) (lf 10939760704) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 9371846808334429126708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 846774595607740424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 1062977068025610344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 127555698196616) (lf 1008889885857677336) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107132035209) (lf 954876379022393422) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 1153051256509267982) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946263563) (lf 3391869) (lf 1946263563) (lf 1946263563)) (node (lf 16040419471) (lf 927851479636181020) (lf 16040419471) (lf 16040419471)) (node (lf 5436465229) (lf 950373881590972452) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 140749299908646) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 1144021518340046878) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777815) (lf 130856045215854) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 846777896961245234) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468628) (lf 112161125793868) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17114325179) (lf 927843783054721082) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 8707800026287440527368) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 1153049061109858372) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1008889887736987672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 936823494854443016) (lf 1679437) (lf 1679437)) (node (lf 860263) (lf 1153022669609173012) (lf 860263) (lf 860263))) (node (node (lf 112161729912964) (lf 878288798956634136) (lf 112161729912964) (lf 112161729912964)) (node (lf 63225878437907) (lf 1144030862041055260) (lf 63225878437907) (lf 63225878437907)) (node (lf 663625) (lf 950360687853895722) (lf 663625) (lf 663625)) (node (lf 1657384043480219696) (lf 8707655929791062081578) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1237015) (lf 107214463828020) (lf 1237015) (lf 1237015)) (node (lf 135252682408086) (lf 7527172396562072010796) (lf 135252682408086) (lf 135252682408086)) (node (lf 794713) (lf 1071984268823871592) (lf 794713) (lf 794713)) (node (lf 14093884494345342271550) (lf 1071960077756121144) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 105014032031887) (lf 1144030862041055299) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 954865383906115642) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 103363488563212) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359007) (lf 1153052362329145452) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 97318390292621) (lf 900814488306286620) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 140751649472524) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 6494019616045590200356) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288457225) (lf 94568939094044) (lf 3288457225) (lf 3288457225)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 1044951123838697520) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 1153049059365027882) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 102262903357475) (lf 31337759301641) (lf 31337759301641)) (node (lf 105016045559987) (lf 7379535397975390371892) (lf 105016045559987) (lf 105016045559987)) (node (lf 679963) (lf 6789068426640514777096) (lf 679963) (lf 679963)) (node (lf 17249059040) (lf 936853188714823742) (lf 17249059040) (lf 17249059040))) (node (node (lf 1351717) (lf 83571205439512) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 954876376337989696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 855787292689154060) (lf 1990885) (lf 1990885)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 9371756720948718764056) (lf 11879620745) (lf 11879620745)) (node (lf 99135164195684672269221896) (lf 9371900862525073948744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 7674638246268285353998) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 954865381221548060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 140751649538068) (lf 131405666967751) (lf 131405666967751)) (node (lf 1067481769849749676) (lf 140750106165284) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 918821193724297246) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 1071972722139840568) (lf 729111) (lf 729111)) (node (lf 1693418338862825560) (lf 8560226095687728234544) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1946378259) (lf 918844288233209928) (lf 1946378259) (lf 1946378259)) (node (lf 12685099188) (lf 7822347327737772490804) (lf 12685099188) (lf 12685099188)) (node (lf 8389402717) (lf 9002839845076273135624) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 1071986466303623276) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 58827831861259) (lf 7822320290746845429784) (lf 58827831861259) (lf 58827831861259)) (node (lf 8560226109437932765320) (lf 1144027563506499662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1153011674492731412) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 3506557) (lf 3020136461) (lf 3020136461)) (node (lf 130853696258190) (lf 1144024264971190300) (lf 130853696258190) (lf 130853696258190)) (node (lf 5436465225) (lf 1098994318561935396) (lf 5436465225) (lf 5436465225)) (node (lf 7449976913) (lf 107764756545574) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235091) (lf 107213926957100) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 9371756731943835041836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827015) (lf 17181597884) (lf 1827015) (lf 1827015)) (node (lf 1144052310303654074) (lf 936852088532107314) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 1144016568389730362) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 1153051256106614792) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 8781695128555888640080) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 837756396002066460) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 1062965519663857672) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 1062952876085444628) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593097067773902854) (lf 107212584779800) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 92487031319405306755432466) (lf 6641602572536254922782) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573321) (lf 950373881993625642) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 7674674290458467172394) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563219) (lf 954870335466537012) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 7822338316140471222316) (lf 4362543157) (lf 4362543157)) (node (lf 729113) (lf 140753327775852) (lf 729113) (lf 729113)) (node (lf 141304358985919) (lf 1153025970560024632) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15033680024) (lf 1144037463741677664) (lf 15033680024) (lf 15033680024)) (node (lf 97926681079912863791333380) (lf 1144016568390221882) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 1153014972490792972) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490079))) (node (node (node (lf 891795199122014343) (lf 3440993) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 130303739125925) (lf 1008900880973791260) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 116008006500366) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 846773497975144484) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435924489) (lf 107214463729692) (lf 5435924489) (lf 5435924489)) (node (lf 29140480991253) (lf 7600896314765679738910) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 140752455073840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615604) (lf 846777896827027504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10330573028832560988180) (lf 109964249595968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399648939) (lf 837768495059386420) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608356753915930) (lf 846766899026231304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 140750240579646) (lf 3162371) (lf 3162371))) (node (node (lf 10773348927598900822020) (lf 711652308303462424) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302198343) (lf 1008922871206674496) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 1062952875548573708) (lf 1990887) (lf 1990887)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 7600896311467144855576) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 8265069198701746569292) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 936852086116188174) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 12819243179) (lf 109955995140124) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297862) (lf 950357388916310052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 9002947946860493013028) (lf 8523735143) (lf 8523735143))) (node (node (lf 15944596496389) (lf 107212987432990) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 927828392979054622) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 116011631607876) (lf 974919) (lf 974919)) (node (lf 1693417238545760312) (lf 1153035865627951152) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671579283) (lf 109964250021960) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 8265096207105371308084) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 1044938476770623496) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 140753461805166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 918817895189413912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663051) (lf 1144037459111149664) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 7674638249566820237332) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 112158508154908) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 116010422517798) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449747505) (lf 130854501072934) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136316053) (lf 918841537910636588) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819308695) (lf 9371783753541599313964) (lf 12819308695) (lf 12819308695)) (node (lf 2023575) (lf 1062965523690389572) (lf 2023575) (lf 2023575)) (node (lf 1711436586065690716) (lf 140750106279986) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777367054) (lf 1008919579315667022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 9371846811632964010042) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 846758103201513484) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 9003074071839315427408) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 927828389891653660) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 950360685840629772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 9002947938064399990804) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480967) (lf 927848735823216664) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 774706005648179230) (lf 16308936883) (lf 16308936883)) (node (lf 114912791199944) (lf 1098994318964588586) (lf 114912791199944) (lf 114912791199944)) (node (lf 2007157) (lf 936852087995236394) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 107214464319540) (lf 10268893319) (lf 10268893319)) (node (lf 1515701) (lf 927836089560449068) (lf 1515701) (lf 1515701)) (node (lf 15101272265) (lf 5239505895649074839560) (lf 15101272265) (lf 15101272265)) (node (lf 140204578889967) (lf 8707800052675719594040) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1835160) (lf 774702701744455704) (lf 1835160) (lf 1835160)) (node (lf 125907840344261) (lf 1008916274136809536) (lf 125907840344261) (lf 125907840344261)) (node (lf 827459) (lf 8707655913298387664908) (lf 827459) (lf 827459)) (lf 3227941))) (node (node (node (lf 4899151881) (lf 3539297) (lf 4899151881) (lf 4899151881)) (node (lf 103915728511141) (lf 98960341893148) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 116011094360078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930564993069) (lf 7674647265562168016932) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1225023080049508360) (lf 13086752796) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64325255864357) (lf 900806791725056030) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 950373882530496562) (lf 119311307415701) (lf 119311307415701)) (node (lf 134705476960436) (lf 9002839867066505691184) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 101715094462613) (lf 116553870213155) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393259) (lf 927840484519837748) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810587) (lf 103363220127752) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 1071964476071067716) (lf 3227907) (lf 3227907))) (node (node (lf 15369347237) (lf 774702703086764056) (lf 15369347237) (lf 15369347237)) (node (lf 13490512007) (lf 1144037459110920256) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1153025967607234572) (lf 1925315) (lf 1925315)) (lf 3506477)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 15637880969) (lf 900803493190172696) (lf 15637880969) (lf 15637880969)) (node (lf 114912455598217) (lf 9371900864724097204300) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1098981672701820942) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 16040583345) (lf 123151745286172) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092016033906830) (lf 103365099642916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 1153051257985663012) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 1008893186271871006) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777875) (lf 127557510332520) (lf 1777875) (lf 1777875)) (node (lf 8389615723) (lf 8781713125362212110384) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 954875282128011340) (lf 12550627467) (lf 12550627467)) (node (lf 1432179870104240158) (lf 9371954894725486215220) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15101305045) (lf 140750105935880) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 8560226106682844512324) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 9371873814539030609944) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 950357387037261832) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1153019371074240532) (lf 16577847527) (lf 16577847527))) (node (node (lf 112159649513604) (lf 3539327) (lf 112159649513604) (lf 112159649513604)) (node (lf 532529) (lf 113258019799068) (lf 532529) (lf 532529)) (node (lf 6510223437) (lf 130856044576806) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 140751447654438) (lf 7047094321) (lf 7047094321))) (node (node (lf 954862087250813074) (lf 107213927448620) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104465954128022) (lf 954857684640202796) (lf 104465954128022) (lf 104465954128022)) (node (lf 5973385289) (lf 1071972723750453328) (lf 5973385289) (lf 5973385289)) (node (lf 69827243663423) (lf 882808893406216248) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12819095707) (lf 1008922871206674499) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047669808) (lf 7822347331036307374138) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 846766899294666764) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 8781713156148537688168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 11068262641749675245580) (lf 1144001175226662940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 1062926485121818636) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1153052356423565332) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 107212585271320) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16308986035) (lf 7527082316872943042590) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 122608164405296) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 1098981674580869162) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546503) (lf 927848738104918074) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 1008900882853265452) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 7674476113383164837896) (lf 761931) (lf 761931)) (node (lf 9445881521099197104318) (lf 1153049060304551992) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 417827) (lf 900803493189877784) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 954875276826345536) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 846777894411108364) (lf 942187) (lf 942187)) (lf 3162407))) (node (node (node (lf 13490004103) (lf 3342691) (lf 13490004103) (lf 13490004103)) (node (lf 130304812916909) (lf 954862082686615580) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 950352989795991572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 1153022670682914852) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 113262784528412) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741415444) (lf 1008893184392560670) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704470204565) (lf 1098994319501459506) (lf 134704470204565) (lf 134704470204565)) (node (lf 974951) (lf 1062952877964492848) (lf 974951) (lf 974951))) (node (node (lf 14563877013) (lf 123151745286179) (lf 14563877013) (lf 14563877013)) (node (lf 7010609527555859234970) (lf 1144013269854847028) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 846773496096096264) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 1062963873886077008) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 9371720692151699734552) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 8265060189303468556360) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1153049057351761932) (lf 1597603) (lf 1597603)) (lf 3277107))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 1324114368157466630) (lf 7600869289869380583448) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 9371873840927309676616) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 103363622780942) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803497552822404) (lf 3457393) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884109) (lf 900822184887795740) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 122608164175892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233580) (lf 1062952877159186468) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013707411) (lf 10939760668) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460787) (lf 900806795214782494) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 950373882933149752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 7674728336952530599984) (lf 2023655) (lf 2023655))) (node (node (lf 7969822186296669536392) (lf 13087244352) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399665325) (lf 7822338320538517733428) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 7674647250169005228040) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1071984267280367720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 127555698294920) (lf 83571205734424) (lf 127555698294920) (lf 127555698294920)) (node (lf 128107668906121) (lf 9371900865823608832078) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1153055654555844622) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005387) (lf 3416479) (lf 3020005387) (lf 3020005387)) (node (lf 16040583311) (lf 954873077803057180) (lf 16040583311) (lf 16040583311)) (node (lf 5436465229) (lf 1044951123033391140) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 103366038798374) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371454885892) (lf 810742495423397932) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728711) (lf 134154580099188) (lf 1728711) (lf 1728711)) (node (lf 17114816699) (lf 7674674294856513683506) (lf 17114816699) (lf 17114816699))) (node (node (lf 1279072873654468620) (lf 112163273277516) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819325087) (lf 954865381221597242) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 8781587002582412951560) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 1153051260133146692) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1143997876692549656) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 950373879711924232) (lf 59928820162629) (lf 59928820162629)) (node (lf 860261) (lf 882808890990297108) (lf 860261) (lf 860261))) (node (node (lf 1171471) (lf 810731499300347928) (lf 1171471) (lf 1171471)) (node (lf 11289668610479358230546) (lf 123153624596508) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 794705) (lf 116011094589482) (lf 794705) (lf 794705)) (node (lf 1990771) (lf 1153018273038991402) (lf 1990771) (lf 1990771))) (node (node (lf 1677910035) (lf 900827139937992756) (lf 1677910035) (lf 1677910035)) (node (lf 135252682358934) (lf 7600959372857044434988) (lf 135252682358934) (lf 135252682358934)) (node (lf 6510288921) (lf 140753059340392) (lf 6510288921) (lf 6510288921)) (node (lf 115457101795695841518534718) (lf 1098981675520393272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 9371900854828492554298) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 6494019602851450667020) (lf 15101272273) (lf 15101272273)) (node (lf 3408159) (lf 1153055660864077932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 918828887084204060) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 140752454778892) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 846770199440212004) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435940873) (lf 107213926793244) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579237) (lf 837756396404949022) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1044957720908464176) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 1153051258388316202) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759285257) (lf 107214866972730) (lf 31337759285257) (lf 31337759285257)) (node (lf 105016045559979) (lf 7600896326860307644468) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007691) (lf 846758102933078024) (lf 1007691) (lf 1007691)) (node (lf 17249059040) (lf 1044939579771912254) (lf 17249059040) (lf 17249059040))) (node (node (lf 10773132750418740527108) (lf 1143997876691763224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 1008919572671742016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 882808890453426188) (lf 1876163) (lf 1876163)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3211583) (lf 1106053) (lf 1106053)) (node (lf 15637815461) (lf 837753097870065688) (lf 15637815461) (lf 15637815461)) (node (lf 99135754527527676485877768) (lf 9371954905720602493000) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 1153018271159943182) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 1008908577555300380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 140752454844436) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307430383788) (lf 7674728330355460833316) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1220629) (lf 878300893987373086) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 9371864810638310735902) (lf 103916265447589) (lf 103916265447589)) (node (lf 680007) (lf 1098994319904112696) (lf 680007) (lf 680007)) (node (lf 1693418338862825528) (lf 8707800048277673082928) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1946378251) (lf 927851487487967304) (lf 1946378251) (lf 1946378251)) (node (lf 12685099180) (lf 8265069185507607035956) (lf 12685099180) (lf 12685099180)) (node (lf 6510321693) (lf 855787292420718600) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 1099008064067895404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 10994520700901422022666) (lf 900803496679899160) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262138234951729288) (lf 1008922873085821012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 103364025434132) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167620109) (lf 3539325) (lf 5167620109) (lf 5167620109)) (node (lf 1071961176731369614) (lf 927853678659469340) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510223439) (lf 140751649669156) (lf 6510223439) (lf 6510223439)) (node (lf 7449976881) (lf 114361826410534) (lf 7449976881) (lf 7449976881))) (node (node (lf 117110136283283) (lf 918828887084204067) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308723) (lf 837764092986343468) (lf 12819308723) (lf 12819308723)) (node (lf 1826967) (lf 17181696188) (lf 1826967) (lf 1826967)) (node (lf 14020088513050675347548) (lf 1044938479589195826) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 954876376337989667) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089151) (lf 7822320309438543102010) (lf 2089151) (lf 2089151)) (node (lf 1827023) (lf 6493893502061884063756) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 9003056057440805912656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 86865713807388) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1071972718918615048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 1098981673104474132) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480971) (lf 900827138058944536) (lf 10671480971) (lf 10671480971)) (node (lf 11289920815357025861650) (lf 6862963501421172195358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 1044951123436044330) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 1153022671085568042) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 1008913530995081268) (lf 2080563207) (lf 2080563207)) (node (lf 3825639449) (lf 918828890305691692) (lf 3825639449) (lf 3825639449)) (node (lf 15101272277) (lf 140753461993582) (lf 15101272277) (lf 15101272277)) (node (lf 141304358953199) (lf 7674728341350577111096) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15033680024) (lf 139646433460259) (lf 15033680024) (lf 15033680024)) (node (lf 97926681115941660810297348) (lf 918844280247222336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 6789194529629104635916) (lf 843877) (lf 843877)) (lf 3522847))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 94566321848348) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 950352989393338382) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 8707655926492527198244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219405) (lf 102265520603164) (lf 5436219405) (lf 5436219405)) (node (lf 64324987412517) (lf 7822257243650597011486) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 950360688390766642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416484532) (lf 7674674293757002055728) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10330573028832560988168) (lf 112163272884288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399648923) (lf 9371783757939645825076) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 7231862342004387381256) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 936856487249707076) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 7822131139562495524888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912860231) (lf 116556554731584) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 1071960074803331084) (lf 1892547) (lf 1892547)) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 7822257240352062128152) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035271) (lf 927853681746493516) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 1044938477173276686) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 11879669903) (lf 112155286831132) (lf 11879669903) (lf 11879669903)) (node (lf 8191291231262545068174) (lf 950360687451242532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 1153035864822644772) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004497941) (lf 927848736225869854) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 8265096195010743402526) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 116012436914256) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 8707908134668730171440) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 1144024269602144328) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 954862085371232308) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 1062952875280138248) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 140753864458356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 12550774955) (lf 9371864807339775852568) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 950340894362599432) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 1153018271562596372) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 1144026463994478620) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 116010825220134) (lf 5436448841) (lf 5436448841)) (node (lf 7315726417) (lf 134153036005414) (lf 7315726417) (lf 7315726417))) (node (node (lf 117110136283269) (lf 954870334929666092) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454265) (lf 900814488306450476) (lf 16577454265) (lf 16577454265)) (node (lf 9076798002143725928598) (lf 140751649931332) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020088513050675347548) (lf 1153035865762168882) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572064459407374) (lf 113262784905294) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 7822338323837052616762) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1153002877862707212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 1153051260938453072) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 954849988058529820) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 116011094343692) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 1153035863748902932) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 954870333587488792) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816485367955) (lf 6862999530218191224862) (lf 102816485367955) (lf 102816485367955)) (node (lf 123159329751244) (lf 140751649718314) (lf 123159329751244) (lf 123159329751244)) (node (lf 8389566579) (lf 1044938479052324906) (lf 8389566579) (lf 8389566579))) (node (node (lf 1253527) (lf 1144021519816441908) (lf 1253527) (lf 1253527)) (node (lf 12416622745) (lf 8265096202707324796972) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 6493884492663606050824) (lf 15101272217) (lf 15101272217)) (node (lf 140204578824383) (lf 9002947957855609290808) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 303139) (lf 810731499300290584) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 109959484866624) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 1153018271025725452) (lf 876647) (lf 876647)) (lf 3260709))) (node (node (node (lf 9740205143286557491204) (lf 3162467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 900818886352863260) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1098994317085540366) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 1153019372147982372) (lf 8389501029) (lf 8389501029))) (node (node (lf 1225023082331226124) (lf 109964249595932) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 64325255864341) (lf 918821190502973470) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 1044951123972915250) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 882808892869345328) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 116559171977280) (lf 10268893321) (lf 10268893321)) (node (lf 138001528610987) (lf 954862082686713908) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 936823494652772360) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 1098986073835339844) (lf 3252619) (lf 3252619))) (node (node (lf 12148056197) (lf 7379472332187444281368) (lf 12148056197) (lf 12148056197)) (node (lf 15503843527) (lf 139646433460288) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 8707800028486463782924) (lf 1925283) (lf 1925283)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 101166882259080) (lf 918817891968090136) (lf 101166882259080) (lf 101166882259080)) (node (lf 128106595131529) (lf 9371954907919625748556) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 140750105985038) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 16040468623) (lf 8322023452) (lf 16040468623) (lf 16040468623)) (node (lf 1712209) (lf 122608164306980) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 1153055656032239652) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190509573) (lf 1008913529518686238) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460757) (lf 1144001175227432990) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827033) (lf 127558315638888) (lf 1827033) (lf 1827033)) (node (lf 8389615675) (lf 1153051258790969392) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 954875276826345539) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1432213955031851066) (lf 1144013269855338548) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15101305037) (lf 7674701293364533772296) (lf 15101305037) (lf 15101305037)) (node (lf 3440913) (lf 8707800059272789360708) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 8265096191712208519192) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 950360685572194312) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 846777894947979284) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 139651063988259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450157) (lf 1144027563506122780) (lf 1450157) (lf 1450157)) (node (lf 663629) (lf 134154579509286) (lf 663629) (lf 663629)) (node (lf 1657385143260479568) (lf 140753058463782) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7822230218758660702340) (lf 1144021519279570988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135252682408114) (lf 1008900880973955116) (lf 135252682408114) (lf 135252682408114)) (node (lf 729173) (lf 1098994321514725456) (lf 729173) (lf 729173)) (node (lf 14093884496544902529118) (lf 936852088934760504) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671546511) (lf 1008922877850550356) (lf 10671546511) (lf 10671546511)) (node (lf 175926222979120) (lf 927843786141843514) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 7231862344203410636812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473693) (lf 1153051262549065832) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 11068532859376786243596) (lf 810742494416699420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886871693) (lf 1062965519932293132) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 1153055654958497812) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739465) (lf 1144021517937393688) (lf 1006739465) (lf 1006739465)) (node (lf 16308920467) (lf 7822230222052832739358) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 950367285326413872) (lf 1745107) (lf 1745107)) (node (lf 8389566517) (lf 140750106214442) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302679) (lf 954865386523361338) (lf 1302679) (lf 1302679)) (node (lf 34638576115755) (lf 9371954890327439704108) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 6493893499862860808200) (lf 1007709) (lf 1007709)) (node (lf 9445881518900173848766) (lf 1153051259327840312) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1351843) (lf 918817891967795224) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1008918473160097856) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 7674674273965792755724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559))) (node (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 130304007577741) (lf 1008905279020367900) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 950356288330924052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 855787294299766820) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 116559171977244) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 86869740617758) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002018649834406084) (lf 140751649783858) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 1071960077219250224) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094446217) (lf 123156241842240) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 7527172400960118521908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 7231916385199915925512) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 1071971073140834384) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 6862999526919656341528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 918844283468480584) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1153051256375050252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875))))))
set_option maxRecDepth 524288 in
private def p37780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208c3fc83d1059e139c36386f0925f36846ae8da508f2113449750378426368c172903d1b02077c81b507d8eee1f8281dc1df03fe18a46d086231b4a40f46c08d5d08f2113481d487da112195c3f887818bbe1e0443e467585ca40f46c081df048e19d483e8d7a8ef3012c0ff4675848e084c6d18d770c5e0e7c6c382e503be19d46d3877903fe180431186290c4e36946d08da90caa0f0436485df20d621e23bcc2e50426368c6bb862f073e361c0fd804f1ad20bc40808da90dda080c36387e30ef20b3a33ac2e5048e35dc1cf8d8703be0a946b1805f04021f743ef876f0ee6208c3b887f910f219d40ff802b0096014c0278d5d1b4235a404583c10202003233ac2131b4635dc317839f1b0e180431186290c4e36946d08da907821b242ef82cf0dc619d400283d0a11f0b940ef82e905d635a48478da8a1230b940ef82e905d6364c6b48da904d2423e027862703fd41061e2806b092618fc1fd439f85ca40f46c081df208235a4027839f03fe187431189331b454236126908ba08635ea844c65704610e7e840839f20f6362a843c685101f197c3308584873f42046bd903d20f21fac3b9880f210a36046c983651b3e0ed41cf873b0ec636aa83cc247207a41e46c0508585ca0e346c9507b9af6091c81e907b1b01420e0b08344a08341046bd907f210309a46c9507f85ca077c83f85e30bca364c1b682e30042091283fc2e503be07fc008801320860b8c2f98244a0c70db4831507d849609346ae8da50096188c0ff50778506364a820d03d1b02410412390771b1641ee1098d771b4618bc10187df0ee61fac83cd04f0462357432b82851b4941de0fa82e505ee36a4838c6cf0dd9410617290511b160bdc8208da8a0a340f46c081df042635dc6d1862f04061f7c3b987eb209e357402581ff0c46369432b824d0461413e046824b045d4106172903d1b02077c31386cf03fe005c015804b00a635746d0808d049608bc3f487eb0ede1dcc3ef8d770782080c2e7862b0c6240d42ff8da7089a19746d2503d83be413c1058d8b20a235a482082e505d240f417b8d871af636a410781db0c4e35dc6d181ff0c5e004c025904b1aba0d74101907320db1f7c82ac8a10fd541068288d69209e077c6bb81d920aa36a4313906d1b3e364c18e81ff041e0044009804b1b463574317907104061f7c3b987eb0ff241cc6bd90752082361a83ac101058d41ce04682350ca6195c3438da4a0e30d748258d8706be35ec12286630cd236943558da6a0df198c34347798ef21ff2836d0551b5235dc0ec90511ad2413c6c9831d0716083c1ae83651b46361c3178101058e1fe4835c7730fbe080a834d05f0f25419e1e180530c520f92832c3c300a618a41f350638cc6091282ac20b1b16083c82a47ada0c207fa3bec1d904050496092877d0f5941861818d92a0bf227c3f4505d9b4618bc101505b84060b2482cc7df20af22843fc50558e16368a829c00905954146828831b1b254146027904f0416362c0ef81ff0c3a189c6d1870b1b5111fe292834488f311fc2b88478a09f09d46c9504d8ab210c23cbc8670f2d209e3ca888f104d412e36782e2a09307641045047861e364a592c88f0fa924c6307803b03dd24be592893105d20bb46c58d71207a07fc6c08213125e368a822c66d013e0912820c6cf06da0b8a81ed03d1ad241041058d8aa0870db46c9504185d20bdc6c98d871b520db481fc6270d9e0b8c00981fea07b013c0ff820b0bca189c6c58da905d6364c6c3836d020e0b8a81dc931206f07fc31189338d723692497cd770c860ad41138355164a18bc49789330056012c029804f1aba40cc6d08d690c0e40dc6bd82a520731acc6d35037811a40d43b787dd040540d63c98823016a04841e850339aba40c60708d628d171a2c2f1868ea05f076c02f8204a05b22cc3e2502b8c361942814c2b501f1409e367830b0de12fe626284bf09662fe2812c4b70c963eaa811ce8505f2392a103c05b040d4086113821f203f1874328501d813e161280dc6cf0c321baa80cc6fb0e260ef444a8897103120d64448834a02f192c56d50158b5a137c2a78536a02716b42658439092d3d6e04a826501753bc677886bd0d763d6a778cef10d6e3bca808c6670d51403e39587290bfd40367ed81c70867065c01442078c5e081a216c4330a4210b2805c3c309fa18941f450098ea21da2333c6670cca1612803c559030d40164359003914e214a800c59509de068c7ffc855112e1ef27fec7bb1ff7229c4354ff9886e11427fbc441093921362d885370e9216123c2c78510993fc62aa85ad099a3fbc7f885710ea617327fac35b026a061a289c5190a261d027f9c5af07e210e426484969fe316b426683f109353fbe1f885ad099a125a7f6c7270eb93fae2d684cf0b3e17327f4c5b10e0a1c9c3b082a507053f9e39386d105c53f963e288b30f5d3f8e2d581930e4206cc7f0c7410f9a21cc45d4fdf83220d827eec66d0b090dfe1b9824506ea16121b9c373013a09121bec37f0b060df27edc159032a071a7ecc6190ca13f5e1a683b89fab0af425f80af01ed3f4e35886ad1f093f461ad81869f9f169429d85890b753f362c584bd08a136fe6d38da50d5e36026b7c093012e16126adc1d703d500b601680370062356a016cdbf005a35ba7e5c04901793a6e30686151d35) (ReplayFast.packedGroup 6 0x9243b7c2a51af51a7e3f487dd046208bc2eb8007040919d60058d71048e09241228d7a8c6b002c6b881d7040635da1cfc08d001635c401b81d70fa20e7c11985d11ab50e7e6bb87eb0ee61f7c3e8800b1ae200dc1cf45dd8c1e356a1cfc00b1ae2075c6ad85cf04050dfe2a88536845b041c02884fd028107ee028900a80c319743434057833a066c014400b9b26002c81e80570426368c6c082831265002e02b800b06022c846bd81db20ee4142005cd7700ae084c6d1862f164235ec0ed8d87001641ac3f5400b9aee015c1098da30c5e2c846bd837f03f60184005835d1b260c3c1c4400b83b608c411785dd000e002c10290590599015e590903d1aee35ec0ed82270c3a015c1168d8704061f7c3b987eb0ff2364c0308b211af6076c1bf81fb03be425c6b481010596177436482331b52023418e87791ab901865908d7b00c24212116c057164235dc6bd81db06fe080c3ef87730fd608b46c98281050635746d2808d0cae08ca116d0611aee08b40fd903d1b022c846bd81db00ae080c3ee876f06fe1f7c3b987eb1046089c30e81df124e07fc155802b0096014c02786371aba36846b49021011a413c1fe823306ba174481f83cf09d636a2116c22d073d18ce0ed87dd0fd208142edc00704650e7e6c9830306ca0e2a116c057164235dc6bd81db045a080c5908d7b1b4e19640ed837f0fbe1dcc3f58061046508b65908d7b03b6176c83c8633045a0e7a319cb211af6076c33a85db80ae2c846bb8d7b0fd61dcc3ef902f20f50e7e5908d7b03b60dfc3fd40578bb62c846bd805700c302341cf40579aee18c46d385d7164235ec0ed837f04661fac3b987df0402017c6b182a71b3e35dc590903d1af6076c1bf85d704661fac3b987df0402018402f80570fd21dbc40187771b0e176c0f881f30c62369c31986350c56089c30e86431b161eb40fd8d8103be312462283b506a6153428d885d10be1e243c1879b1102212407a848901461afc338904700522dd416f869f0bfd176e31585db0bae173c81e82270c3a2c846bd81db06fe40cc015804b00a6013c6ae8da11ad202343bb82331b0e1fa43b7882320420ff41e784e709d6409c6d450338bb240f4113861d164235dc6bd81db03f6077c0ff8d930606425c6c38d690eee040400390328ff708cc047907a8f5b1eb48298b211aee35ec0ed821320b91eb681e87fb1b0e00440ef9037044e18743d650538ff6361c81b808900222c846bd81db06fe077c3ef87730fd608cc32b8da50c461eb23fdd03701122c846bd81db06fe07ec3fd87df0ee61fac3fc82330bba195c6c98da50c46425c6b4810105951fee0448777164242523bbcb211aee35ec0ed837f03f6175c2ec82330fd61fb43b987770fbe1fec8298200a12b35dc6bd81db040542165908d7b03b619d61bf82330cae19d2840c7ed20fa40ba81bcd9303e20224590903d1aee35ec0ed837f03f636046248c450506369432b82330fd21fac3b7877310061f7c81b82030402362c31886350c66017c0308da71ac6034c1538d9f076a0d4c2a6851b10be2dd43c18849091140ce165905904011db63b6800ca0630764318820296432c8481e8d81012a02648194b21a0622c840fb9081207a36046df82a5017640ca818cb2103f242048374b21a10240f40ef8b210c3a07fc0259031054a41bc6df50319aba40f48188d8096432c8481e8226a08f35746d283c31b4211e42268948a077066c1c0503983b20b22590d081207219a48238b2106ba084c6d1837f03be091400880952075416e3b8800c96432c8481cc2131b4640f481c8d809643416c6c3830106fe07ec152908520862c82846c6230d0d42166b1903d1b0209ac0708d5ca0b7416c1098da31aee07640fd903d1b02077c16490750d9235a46d4804f0642189c0ff826d1265416e6bb82131b4618bc3fc87730fbe1df21bfc1fb207a36040ef824706fe178c30e86230c4e368c6d28da904b209346ae8d7b012a09141ae908d1b0e07743648d770c5e416a1bfc37f1b251a3e0ec8203040218c402f8da7054a358a1bfc247207a360484b8d69210a00ac01a803d1aba36843478da5049a0dfc6bd468f88e21a3a1bfd03d03be311c6258095018611c41bf5085848e425c6b4903d1b02077c84a8da504b209346ae8d7b009602540ff80c30606361c18e8da9088a02540fd903d03be311c6259085213236841bfc46f08ba0dfc3348dbea12b091c84b8d6903f6077c84a8d5d009607fc18e83031b52361c347844508e236848429098a1370f0c1f4c47107d142661e0861109d60f4284bc1df009e0c6c0ff5095848e40f46c0824b20de35ea849c46d08b616123dbc89f0fed1e1e3c387b6a12301ac29b508f87860fa2842c1010d920774411876f0fee0b2a81fc1df207d41de1ae83888ceb41dc6d241fb8cea07ec1ae9084a0ff1dbc3f48232a0f70a9c6b150379af6084c6bb8da30c5e080c8368232925f227c3ee467583b635ec84081dd1b0e076c83f8d7a873f35741408d9283f70b941cf8d8703f6362c1759091211e36a46bd81f520f21fac3f687730eee1f7c3fd86ed1aee1b1c167c2cf001208020fdc1fb210241ec0fdc6750426368c6bb839f1b0e0b9481b802b0096014c0fd804f1ad20bc46d4892f20a235ea497c1011b42181c1e0862f125e198c346844504061f743ef876f0ee6)) (q (ReplayFast.packedGroup 6 0x22843e8877104120e24161836b1aba00dc04581eb0baa00321b5c1e1012a09bc122420983c2002c6b882550cea02546ae40058002367c0628d87001635c40eb836b1b520bbc30986c907160d7c6bd82970532358c6bb8da700be18c410487dd0fbe227c45087d10ff20b2c00281ec871735dc1cf8d7b018a361c1b58da90d92002c6b882ef03ae0b243fe887f0fc61fbc2e78d63053e369c32c86310715173e047805f0ede08d21cfc0c51b0e0dac6d486c9001635c417781d7052e0a646b18d771b4e017c31882c920b208221b5c00b1ae20dac2ed86010c1e36941cf826720dd0e7e1b585db001635c46bd8d77073e1fb44478634873f00046cf80c51b0e0d7c0058d7106d6176c3078da50b9e075c118824f1b260e7c6ae46358b9e075c3f0820286d700046cf80c51b0e002c6b881d70ca6175c6bb86351b4e0a6414f836b1af6358c6d2835f00be023c30f82090fbe22843f5822f0d1f091c34346358ca6196432a8d7b1b4a099c319c61f0d0d176e2ed80011b3e03146c3800b1ae2075c3198da705320a7c6bd8d771ac60d7c02f808f046a1fb444787e1040118ce3188d768bb7176c6d2836b0c66369a1b5c0011b3e03146c3800b1ae2075c14c829f1af635dc6b1868f00be0daa319c5db1b4a00046cf80c51b0e002c6b8863511421f4c3f587f90d1e35ec319835d1b26098c1c74633818a361c0058d7103ae1a7c1238d930c6641d46b4831f07211a7e0628d87001635c434f82e51b26098c1c8469f83ae0b1c00281ee8d1f075c1af8251211118d63ef800b1ae21dcc6bb463385ca0e422edcd930c3e0fa40008d9f018a361c0058d7103ae09f434385f30cc635ec1af839f1aba093c83987ed111e1f540f782e50dd90e7e13e861f0d0e197c331868b188e312c2398d6f1aee00046cf80c51b0e35ec1af800b1ae2075c05d80491ad20bb483a87fd10fe1f8c3f7838b8412001c11a436b8fda223c3f08208800300046bb43699b42081627e86f4800703146c3800b1ae20e241778da903ae07ac1f48dbe8003002c6b881d7071635ec1028da50c1e195c1288001111e1fb41198003000e07ac82382008003075c3ea87e103d6000410042059b260e2c6bd800b1ae2075c2ed835d040a09246c0829b053a358c6d3808f0cb218c48408234840b364c2ed836b06d20d741c58d7b018a361c0058d7103ae081434f82ed05de227c6b48da90fa20e7c1f481ea8bb7176c10282e5071908161c58d7b001635c41c482050fa2358c44f82a70c65176e123838e8717002c6b881e1052a0a8c6c08da70c621df43ee889f0fa20e2c12a82571aba364c6d283670eed0e2e1c482e51b260d9c6df827107150e260058d7103ae079c0f4802b007e00ec01b860f0c2636846b48d5d1b4a36a4238900a818b35dc31a9077018a0e243e8889f0fd21f740058d7103ae1a3c10182011af6175c2ed40c5818a36043bc8d928eef198c04a8273048918d631a908a8ee718c43bb46359b2603146c0800b1ae209241ae81d7188e312c1b8836f0c6a0e243e8889f0fd2413c8448d5d1b4a40f414380c08c6b03146c0800b1ae2092431a8d8b03ae311c62582e505e60bd46b48da90ee60e7c0f587d1113e1fa48279089046235746d28653207a0a1c622c61f0d190e7e0058d71188e312c83d43899b2641e482140c5871231148288d5d073e002c6b88c471896364c1b6837106de35ec1288da5207a03060608011018931161c4835d0c6a362c0058d7103ae311c6258c451af635dc34f889f0fa20b4482182f305ea35a46d48d930ee60dc41b781eb20f718543078da11b4a0144849900aa087002c6b881d703d2079c30987731b51311682183899aee364c83b839f188a1f7444f87d120f20e22622c00b1ae2075c10182010c62017c6225079801635c40eb8307060a36a46b48613007607b283bc6351b16002c6b882f305ea35a46d4830d83c60c32819c6250dd9174632c9062873f40cc1cf8d7a840b017c0eb85d1040a173c2eb81e920a6418a2e8c1d70fba1f7c44f88a10fa21fac0f485d120c50e7e6c98247001635c40eb827d04f636941cf8d5ca0d701a429b430d820e0c348255063811e08ca830c59d0a0540ce1318d928eef075c10146358c6a364a3b7c5d7041118d63b782d106ba18d43bb836d1af641848198da520c6357413d8390a0c7002c6b881d721121fb444787d5006e07aa830c76f05a241761238390a0a7417c3e8482b90ce20aa828c00b1ae2093c8455047925e1f4281ec45f08e6161281bc3f3086140ce13e8390988b369c14f8d628edf31143b78635001635c40eb8d93071209ec131827d1aba35ec6d2839f8cae023483f839e9893041c0248138988b1dbc12383891b252c862378584924f18e42ff485d84ca09123fdc3f500511eb604680b48f130f0427583ce8c6b36040058d7103ae18d444f87d11b260bfc3bc877703d600ac01d8d69020e1e0e0bd81388eef0bfc0058d710c2636a436787768ef3078c0058d71048e095412482571aba35ec6d2809520c51dde30086ec8ee7002c6b8802b007e00ec6d08d6909fa041c0a043e98c3e002c6b8802b007e00ec01b8da11ad235741e184fd07d118d66bb86351b011dbe17f8d928c67369c31886590c6518d63f487dd001635c40eb86350402175c318800700be369c6b1877304661dba3b9c00b1ae2) (q (ReplayFast.packedGroup 6 0x457609081a4a2b704843e6477b801a219c3bd4441874a110285bc5ab216d442616883a12211456630b85fea2af05240b6469f8b561a7a8aac19d087a161234fc6f70a321a7c1a051538df62d0c87ac5b121e91eee43588a70f76069a8a8c6f7229f055c29b514d8d1a1e728a5c895112e44aa896c599225944be897889890b321cc42c47a590421e928a4c11702d121164598844a28f18dc3545145808202ea8a1d1410d8505c63cf80f882d305c42868168a28335dc440513f8ad6157c0d2513d85e2069289dc16d22731ecc40c513789ba14fc09086e30b2a13c227fc4df09fd44d605784a701ed0dce26f8372a267207c1df51318b4a430c6c38fd6a25f1b0c443c889110d44b605781aa88830b44220512b90320efa863c541218d21c64388873103a0efa894c1190349176e2d585da88830d5c220450389be140a893c3e9224b1c4419fc33f114917561ca8149077217544995123988a205a890c59b022e414488fd07f02d944761d281991fd2445a88dc39b1fc316a47f05119a1c21c426aec5a91ab943e638c9114826f137408c90f8825f04dc0978028a22f16cc0af8199038d445636f90d8a227192c207511183224142887c0af034503162d880c4a21b10e42c240c5874a1dac062510b8b0211f233ac5451f9e1b8c33a510986ae0cf2860c5a50b1a1c6486050e38b26438a883c1210b2a1b8c3e651058f760cfe4538892867b0cf429a833ea2071f0443988aca1c71c6437d84dd0a7e1b7487151018e3e43fe36f8732a17342e43864fe19fc206c287ec5730aea0e0287dc4dd21f31b7427850f78872136a87ac3a5018943ce2cd854d0dba36fa878c6fb072e3572877c1b121db17541de50eb8b521bec1cb8721057a1d04874c5cf0775439e08781a4a1cb154c85450e389e2214c42c88a710e6224c45a88ad0e1a1cfc355872ea1c3400c44950df8e3e1ff286ec6e30e21436e37d87eea1b316942a2858d0f6920264538808a1af224c38850d58d3a4342869cd771121434637f87030bfd207e410881ea19f22e4425c88910953f367e690cd8ad2069a865c07502dd432615e83bea18f04640b650c58dbe1c42861c5450b1e16ea860c7411af616ea281c1350a0542fe2a4864b0e2535a68078d688b6f150c26085b6a17b138c2c24d6987420e041c182dd1ad142ee03a8000a17314542075051822e06923eac18b0e320e6c1c5c1a507161f526b1c58f1ac51f1640a881d116621cc3e2887120a206c2830c4df20c142de6b1814910ea06c43e7c8210f9d42d62c785471ac605b443687b3912e1eca859c6791f8d42c640a881d116621cc3e28871036215842dd45db8bb606c22e7c5cf116142be39287230bfd42b627187230da542ae2d8872707561d82854c4df0b42140a853cf3f05e63a0a852c4df0a0513fe1e984fea147185c34350a189be13fa84fc87310e1427632e8002a12b137c2d8875b0ebe15cc39287230c6e13fc30d85fea11706440d25085834a41fe34687b0a0f73f940b6507987260eea83bc7c5116641ce40a83baa0a314342dd5043875e1102805c69d0d4617fa7fdc3af0eb536fe08c87cd89ba1f326d3c2d106f9369638f87329b4716a46d147d58b521f526d1c5bb10d222cc3eac7c511621f523eec59b0fb9368643987c103491fa62a084dd0fd1367e1dc8d8790e221cc40e4d7b90d235de45988b09ae3037c0d14d69848617fa3eec3990fb91fe63fc87c09ac7151c2dd4d5d8e8222c44598c4b902a0ee2623c3f10861311645388a4926716ac1ca81930361215645487f709e11ff642c87f990e622b439947f7912e21523f7c5a90e320fa43a087eb914a229c45a47e989e205b43f0c853114e1ec23eec5a90e320fa445288a70f8e22d43eac1b10a321d023e6c4f110aa225c3de81a48f6b1ccc2dd87799ff622923bbc56b0e651dc636a87328edf21cc3e6469f872606c2346c8a70f7519d6388863590e221cc44d45db877217563e285cf91662052220c1570e0a0d021f4c7190e650e7e0d287c5071722cc3dc41eb807e07aa1b9c5a107a61402161c3510a9a05ba101c4411fdd031639380058e0a1d6a000c0c51b0e002c6b881d7188e312c0028d810002080c123824904ae09546bd8da51aba364c0f086630eee02541b98375207a0b0c6b4803b05da04041c581ed0fa2227c3fb82cd0d9231146d4438b9896311c0028d81001635c410182571b4a09246bd8d93048e0784331837304aa35743bb8375207a180434642c38092030a101c203058635da1c4c89b06d721cc3da4369812a02ea101c2031aed0b3e39d8762840703146c3800b1ae20bbc6d480051b02075c1678da30c1218bc10187dd113e1f440f583e912650b3e0628d87001635c41778da90c320bb46b482e50002075c37682050d8e368430a803f03d61f4444f87dd0fee0b3a163c23707210b0e0058d71018a361c00081d707121f4444f87dd0fee080400482c684131edc3e842058c4a0812001c6170d1100060008d9f018a361c1af8d7b03c20d740028d81001635c40eb8d770412358c1528da70c62080c3ee889f0fa20b0c6ae87771b4a183c12b80028587002c6b880c51b0e075c12a8037071207ac17282ed05de180430a8d6906d236a2104c0051b02002c6b88d77018a361c0008d9f1b260d7c6bd835d03ae031c02f82b1040219a43ee87df113e) (ReplayFast.packedGroup 6 0x137c800837309fe0f4c02480bb004210f46b7813908ea1c943748686a34b04643f4813706920d3c42d8b230f86057c1d88705233e46941a0521794c62d0459c80c10d1602bc33c8df6a42b008409c51ff8e0a41448ff52138c323f64908c5ed0dd547860ad91e0a41f1f244248fe8a41b145c385816ea417010405f8019010d482639092078df61d022e7c6d50b9d124633384910885481621e8476a1831bec860520387da1212900c04707c547fe82d8086a3fb1b7485cc64b217140361e484ec82c3058480651fb8292062c0d750058b121b747e7900509d947e681681aea3ef35ec2dd51f5a00621ac2dd51f3907e215a3c2c4830d7e1e1444551e5a3ca1d828f8c3ed222547be0ac8028a3db1bec8f5c7190e8147a62c0849ca3cf44fc39951e58d2212228f1c8a90e654786169810ca1af18941f246f588721252377c6f50bca1bba3f4c5410dba164c27887e92006146486b51df8c963d4a8eec3ed23b710dc24251d98ad212128ebc6091ab547562dc900509e1474e0ac810ca3a318245928d5aa39f0e4c0e351cd8ed63d228e5c77b10c5082610482caa3931c143ad51678c360f92863c7b310be15348b390c6a38f166c6d251c586ba0e3a8e0d1c10e1946fe3258410a373217c8dc91bf07921b5428351c380a618a40ff51c18a2a102a8dfc64b0e2946e6419885f0c96102c28a8712a36310dc241516d86120d0a8b5c6430451456e2c791b8a1870b4419e50b5889e159c39a50b180a20f92844c67108f541d61c9833ca0c7115c2c2505b8086011c280505182c2019c29b504f822e392281ac59d0b9940360ad8028a00316841e984ff08f211dc30f843b0d0d3fd61e090349fd3169c8d84fe3869645aa43ec1db10f936fe2ca915a8fab166c3ea45a58b4a42d2498c5a5216122ce2ca8dbe8f8b16943e248a78b664032450c4dd2001227e0c9916c912f166c828489587423fa2447c39b1fc507ae30a81ea91131694861485d83c2217243fc1d920c507760ee907490f7076c827487983b6422243bc1d7126121ce2a98ff490cf072452741b38b5606ca100c1d9040116fe2d285be8597077416542c983ba0b22166c1dd059908ce0ed8232845f076c117423183b608c211ac1db04690f361e083cc879f0f041e743d187820f420f4c1d703d107be0eb81ee890b169c24244f189ba13c2276c4dd09d916f62d285bc8e8316a43a041b78b5606da0d7c5ab035d06d62d581b48e8716a43a1473f8b521cfa3a3c5a90e8d122e2d3848a8913169c24444838b4e120a243c5a7090d07b60eb81ec83cf075c0f3456d90e615b23d1c8730f451f0643987c0906f21cc41b4775911e1dd23c6c88f0f192186450886090cb228482d4825914220923d4c8a10f511f4e45087d2907f222441f47a191121e8228dc8970a35217e44b88949003225c400477f914e1dfa41ec8a7107920b6459885e900f22cc4034813902620b23ccc8670f311e3e433878e900b21fc40247ab90fe1eaa2efc89f0bbd1db644f876c8bbf21dc2ef486390f6177a430c8790bbd15b6432856c90bf21842b6477f90c615b228dc85f0a3500363bf800c8eeb1dd4006511b8df61c840c9911aa37b18bc82445b78b4a16da8ddc6190dd906c62d581b0a373151c2dcc5a50b7113fe2a885a109fd1d162d48744a13300f484c45d183b61742813c627204d412e0f1904aa07f0c2c81f4fed8b623fb27fbc5af1fed3f9e0f18fe683ff077c0ff43e187860f821f3c3c307cd1b4e27186d2821b139408645cd8b5a1732283c4df0a0d140626f85008a0b137c2824443878e110a1f1c3c307c50f961e183e4892f16bc24b43fb878a0fea122c1e1048912662d78498892b16bc24a449b8b5e126a24ec5af09391d862d887608eb316c43ac475d8b621d72171c1e305c51d6e2d8875a8ebf16c43af51178746445a856c6ff215941160f090449fd715547f54fdb8b663f6a8dbc0a301f546d60af83ad038f16cc0e351b387e614da8d8c1af0ad212128d7c43908f546b68698710a35716bc1f88536a3530bdc17c8e78a34f0e8c0af8340a34b0b4459748558dca21528d1c157200d46862cd9194a33f166c845519d814611da8cdc8310f6205ac28b84c5081d463e372918ea33322b4420c8731081215626e859b10a9465e42c88aca32b062c0d251938e32166c39947b58b4a1ed28c8c157030d2156399812110a9358e2d28d62826f15342cd8136a31f166c8ad45bb8b4a16ea8c6c441165d22c638f90d8914b42140b448538df61c642d484dd0a7e1b743868891112622cc45388b110a6229439f84ed0e5e1a641e486710cf22cec59c918b887246262cf84cb08e9460e37d87190b361b7c8c151878df61c642cd91858a7e1b748c1c7111126460645388a50e6545fe449870ca2fb16ac0a481b0a2f7165408c908aa2f3130436145cf821e42921dbc5cf076d20ce44b8832904321d484587c390421f0a8bbc595023205a483f908aa1e316a439090f0a2eb22cc2d488b10e8145ce2c7872103220e6c6d1cda322e314342858fe088670654219516f8e0a16c434883af0ec13fee2d887051ff545b62a287210736368a002c5b307620012277c4dd09dd45ae08b913ba2760efa877c5ab21dd45a640a83bea2cf146438951658d1a205a8b1c3ed081d443e2cc910ea2c31b148afc895112e22123e6c5950f99)))) (q (q (ReplayFast.packedGroup 6 0x163c95b8888a59f0cf4184821ea55b4ab421445a5822e1692966c191034d4b2e38c839b238e1fac3a04143a2ea21a209ec143002604f2964c6dd0e214b1e36e8732a58b064487952c3905a1ee28fcc0cb23f1003605780a5079a204c00652c1809602ea95fc099005101c63c0807100194af62ef8822a5770e4c861508d8cc6423295ccffd1ac54ade435868d23294ad69248488a56715c42e652b185b217fa957c6cf0de14ab6023908ea5570f1c2c252a98dba4362931c6df24c54a9e31386eaa54b1b343678380a54716242dc52a18a6a071a94fd083067a0b6c014529d809607fa94dc6fb0e214a6603e808300514a5e326864f0bfd4a5632e85fe90c7218c41583cc87ab193c1ea8428a5270b44946c72707014956160833ca42f0dac0b751f38e321bec397870d0d561cfa8c6c15f068945be1218382a00b032c0d74f0b988a164c39949f58cf2299a3edc8130fb51a8678584eb1c6d1a6e350869b0bfd1d663ac875b0d220e4c4fa8488a00349fc4494b43831606c25a0c3fb0a6d2cee3778f96966f032c9014b2389da47cc22a4ad189da298e870870c93eb213c3e781b2925b1b940908e4e92571ee4816884510a740140d7452f90a62d044fa852f14c60724568818b12562d0c38c892d206a463424f84cb1fd62cec59b869901960fb4244884f10961f3c45c81af0a321cfa496c763125714bc429859d13ea155c4959035231a127c2658feb16762cdc496864b1646140409a8391167b4a447c54b238a92192c36a83ed13ea14bc0e48ad101962d041e4862524fa1f244248b3d250e45ba496c52f10a616745a089f50aae429409a8b2307221b7c7cb492b8a5e214c2ce89f50aae16b4495892d0b96485c92a9001166e1314325928d0a0204d41c88f7b252318647ec928f8bda1bb2946c52f125a24ac4fa85ad0aae214c2ce85cb242e400459b85490c96131492a86d516820f24312927d167a0e4437685ed1fb23dea800c4df010a0dcc1e99001026610ac21680bb07e6193c8578d6ea4ab14bc2ce8b4113ea155c85284ff026a2cdc5918391098a1b7c7c0518d968249545314b3d93ea298c454918c90a727d42978a63167a2d040e48ad10316214c087853f0dba1f32429c9f50a5e298c5a081c915a2062c59e853f231e2c8c36e859b251a01bc0428b37098a192c8fe885311522d0c8c6d1c723194a365a0928d13ea14bc2ab9190a51b27d42978a63167a0724568818b06b62c8c29f918ea5173ff42dd5289a13e16ea943c6cd0dd94a1604880baa3471c9c3b04b3f87e2125259cc08506b2468a297c9f50a5e2cfc5a08b39021e04d45318b230b1a151436f85bb10d649fe3468c4523cd2ce63b58b3f168216344fa852f0aa615142dd886d10be20cc93f8b370982192c9418b390d1619e426d8fb6a507168485485010daa0f248e0527f94c62cfc5a0858d0a8a16ec4358c45107a27d4297855306e62ce425d867924fe1b5439c52818ace114a93fc9f50aa60dcc59c8505079202bc22a527d90be20cc8e0527b915a427c2de5279886e20b21f1c04d07c547d68fa84f0a4ef071c93ac0cf01aa00a28a9c48901ca1b0a369c2dd0da52cbe2908533030d14be59f8b410a5e2cdc2608b3d0a7616242dc886d10be1dac32586dd11621c348a98b2ea3fb20cc42f91fca4e718a484752718646406c1965151909621ba802c517090914be59e8a6313ea02142ac8b3f0b1214ec5a085bb10d621b4801885f226e1b748028b2309e20f241ad810f200e14ac297853322a210bc321870ca2df49bc8b78b42a4df1a64936c489090e145c2b481aea4d735dc42287190d321cfc28a8488a4d31974344526787921b54850516fa2de1222932c5310939498e1a78710a4c30f24228525f8196223a88cd11909e1497624190cf0e7d496e04880bea4b30fb4065920f249f20cc207524d8b26047437284f0a41b057c38283b10681482e1e4810f0a0146962a586d50a0e0f24208920d0819466e28b816e9fd31c141d887609b5b114c41f87be93eb46940ea85c70b9617044fa8b41249a2cdc03a864b1fd22cec2658b390d1619e47df8dad0436482c9278f1f1bfe2cf4070905b1c4a425603180869fd327d49268b3700ea152c5a0864b234a07542e385cb093e0fb4207882f205a21146bb8fe915a2057c531919b167a495c5a18705212a405292bc719247f1bec91f5095966e192c495892d076649443af838f0c7e3e2c7ec90949fd305240658fe8a4ab2ce434580c1249719e49255253803604e2928c3b30e4e1d6a927c4e7079648047d3524da34a07542678b39168219e434585cb14c60304925c0af1bfd492642587caa48f123c3b052458e321cfa921c34f02da490628c8710a47f1a6439f523d86aa0d1291dc1590a6d48e6023804108f148de2b48450a46b0eb419e5233809202ea3f0c7e102d148c689b86e3223148be1d68344a45b1c0416a86d2a457159c39f52298ad61d02913c241070540d62a79034a44b22d462291c6a443153491052238e32166c36e87fd026d48861a79182a43f1c6490ec6fb0e7d47fe1bd8584a34b2d040ea85ad13ea298c0e592170b3e469459b8075098a00048cd8b3d09be153c81a91ff0ec5466e325854b023204dc801919aa43706640e352198086021a90bcb39097e485a8d2c55514c62d042d689f50b3e3fac3b191a5167a) (q (ReplayFast.packedGroup 6 0x30a871c541249907ae0eb81ea8b5316a487153f18a9e4fc297cc32125f150863908397240d507e160836304560a3c181828ca83b14fc42a4da38e320e646d153ff86c22034404876f116a4ffaa0dd077036550662db84c110de124644386c486ff137c1bf409b8b0a026c24851278df6449aa0bc157010a21ca20ac067082a0fea8c7c32d06461b3c3754855a31e15ac42a5415886e3f62a09cf431f1e0bd47435411a822253436e8954a8231b8c36f89c08ffb14ec3fe540f8cf219ec49a540d916a3114397518987860f1c8c4540b8a9e167485054098dba3f0aa03c3c30bf2179c2a98501214204d43765405a32e1cc27d6cfab1e1a1abc7d654038c96233aa00d37b1da94ffe0c993fd87364fee3a0914f8a3206c24ccc5b109c20f144c7c705229d12d64cc84a3096a263a4ccc999095226323ddc5890f764a8a9fcd15b1ffa44429fbc2670d11217604a885ca7eb0d449a253f3870e07c419253f18b3a140285bc3a10689337627e83e69167150445946658c6e19942ff473985763372398c7310abe1ce266ec67b0d8133262af856b216d327e66e8c9f1991426e02686212135081e0ec8206a7df411c0f653ed83c209142fa8028993f092464f53d5a7aa1fb2118c65904614fae36482cca7d30e5c57553e7860a0d02104c25504112d162268b44a7cb05ec0e753e38fda18c402f907d2091174e2e982caa7c31b2408082ca84131b24080861304114f7e32b8232a7bb0404104c20903dd4f6e0f88288a7b3411c9e353d78a862f4a9ead07d0ef94f4e02d93b885930d7c16453d1811e08ca676c5b10b5a1d9c6764c678b6216b43b38c66a79f016c82453cd8b6216b43b453cb8fa224bc3be53c98cb208ca9e3c05f27714f1602f8200a787017c82453c18fa24efe4978200a77716c42d693baa77b197435453bb8ece32c29dcc63120914ede34085fea76b024406e53b386aa08829d8c05f23794ebe0c5858f03454eb62de85bf0aba142424253ab8a8a16fa951c53b25454ea63dd85bca74f16b49d2c5b303a14e8e01b81e6a743414c119539f85e63a2a9cec0311ab54e6e01b8d5aa7331074833534d811a08ca7ecc3ed095212124cec9a1133a00a2793c0db222d38ae7158e411cf60bb47934e758bda3f6271dc041269938ae7158e3b05e639d2715c2e705d238aa9cbc65d0d093d6672b8e9705e63d629cac41f0c36011c1f34b238a7a2c8a9c9c5430b7d4e4650e84ff143d4a4e1c39292a2a31524325927c890712bc34c93910e7e142c28a85b922a2120a9c8c8b91176212c84f84830a1216e29c7c58f1b3e16ea9c6cdd11cda096c77e50398d9240e29c5c0470c36107c1f24f539eaa3bbc35c8f52818709ac02580c2a713192c47b50d38df6434a9c3c88710dd4e161fe8650a7073c0c74682551be54e0676b8e8504923bea9bfce851bd6095477d537d9ce63b241278dd8a6cb4d94746537b9d06093c6f45363a6f64d8c6e482511b794d8e1299362a6f737b4743824f1db14de61298f7ca6ef071c0e653758022008409d49938c96264a9b9c01d003e43429b8d371098212ec4c65371932612ac4da51d58a7647529b7c35f1dbd4db67b3835f1dad4dae3d28874a6d302bc07d5367899617329b2cdf3049e3b7a9b1c25b1ccd4d860d0816701f54d7e6b79232a6bb1ec434681a0a6b706446df535985de397a96dd2db0e254ae695c9110a23f151c88f53579ade4c9405d41ab809205020d0c1a10ac206aa9aac429043a10aa9a9c58b0b714d462c584bb0b714d3e026934d812202f27e6c86b107a1a342c78fcca697077c1115349809e014c28053478bd200542fd81390dda42922b1c7cb10961f242d580cb07da146c2b18484a68b15340b653438ace120a9a0c85f217d4cfe367933d8c3e1bb299dc54f0b3a4cd6850933521494ce637686250a014cde85290a1020e4cd60288138a66715cc2ba8382a6631c64869c71121a61cfa997c4d906e6135a996c49b093214cc995c581038d0dce2a88372a6531f6c0f653278bd61942992c049009a1402991d0d10ebd4b9e02592e6a64342bc86ac75b21aa1d7298fcf1501d637ea98ec57f08e947d62c491f4a3a71f6c1e64195832a474a2d2c1490b490036054800ca63721ac6b1511f822e163c88f9110a633123c26b5317808202f298ac437090d43368668452a46314fc91853138a7e441a988c23706f947be2bf875c82bb05748f7530d8cf24c32987c0af0b32069a986c71f0e694c2e2f98688a56b110c2c241b7a56a06da591c59107962c8a984c6df116115b62b688ac8ffb164c36e87fd09e14c1e7dd8f3705de3a5a982cb250f29437e2a085930dca437c92653038cfe1cd2980c6df0dba2e5297dd2fb26064c047615303849209546e45301849e374297dce6d25f6399a97fc24904ae3b6297ec2511df94bee1258dbca5f3013c97bc62703fd41ee0a4907b22f94bd62af85baa5e735ec2dc52f18842105c29b46398c7618e429b52ef892e0a9c24a52ed8c4e1bc2975c1db049207aa974cf971e6a0bbc7464143828616e2973c623050a07fa972c6e30b224462971c3cb09dd4b868cb83e8a5bf0cfc1f451ad8dbe1c648d68740a5bb1c4496dc6350b714b662a6885f0f661c4c28c816ca5af08dc1c1423f847e17fa96ac6e30dbe2902969c1910b36069a968c4c70b7946562c79194a56f) (ReplayFast.packedGroup 6 0x54161689504aaaf402ca7b55418e0a46861d78344a0ff455c83f91a0a8b305841a34cc98a8a0e6437d814928b2332443495411fc155562a2953aaaa7043c87dc59321f546b61a68399235955461e9842caa9f1c3c19f8730aa9b164c6d2554b86a241eaaa4c71f28d21ccaaa3c2bd0196506aaa2d42913fd4d1e0129346aa870f74a0555418ac216eaa9fc71721b154f62b3855d21fd54ee2c685baa5bb16342a292dcaa73206442f870ea84f0e94a135537823a1fa2a9ac81f10b554ce3828346945712cc2628a2aa8db1b7c1a683b91032217c920946d0ac2176a920c50d248154c638a952f857a44aaa96c48d0a6d54ae35394f6a067140481990a4a16b20f462290b529d61cc285ac597216954a688181a69257032c21b892b034d549e2cc95268e2b192c2a4885f0e2a145485f5527815e069ca92c68d2a47205c8645521988a4c32336c4b70cd936fe29f86e31b7d36b60578dad261d547e84293f4aa3b0f242164dbf831636fa8edc4a323b5546e3d2888caa230f2ca88466d8b220f2c325866caa1710dca8554c586b65312a88c53f0b2213b2a5dc15529754c06a889301173546ce38391b2aa331c14a8bc3a52345545631083e08cdb1524336551382ae0d640c353038b2e4c0aa88c2e526021b8c617440b8a9216441e584ed0e16102aa87c4370196542a568c53f15a153c61a690f0908712fc058884329e143b60c9839521da06ca8e0c555099a1732336c4ed10ae400c41a88932381110e33684429ff3129c7fc4511873247b2287c0cb086e165c2d58193072a1c7c0d9850f0f8e14443bf550d8dba526aa85c4a7090941862a79060aa1315541f884cd08551fee1e287faaa0f3114398550586aa0cf2a67c6df299d210e07b87a51085513e1aa944eaa07043c9f855018a9e4c94a6054ff816237faa7ec6fb28c54ab626683f10aaa4ab462354fb8c42185c21452678c962dc238ac85f10661c54933840aa9f315fca7bc705075e1d82a7ac64b0d8953ce1aa821ea8d751ac44954f1897e02c433e8452a9df0afc2975481857e5202a76c2bf2885492615f86432901143e2d584370196129c92481af0a1e1dfc3e354eb87921b54a0543898a9a01d4325816f07121c3aa74c705075e1d7aa73c2491d19539638c871f1759538e30b8650a9c30cb430f918ea9bf1dac3ad5457a05a35dca2b515f8e1e457c35f54dd886e2114416850f23612f2ea6e8ba907322f2aa6ec39507362fd2a6dc5e90bf61bb2947c5e1251d53661a885d4a9af39e479282ed1c7d53562f385f90dd952be2f094aea9a7179c2f78650a9a318e432854cf8dba2e6288cc53f223153361a2833d0e020b8a647ccb1191e0bb4680445585761152939c05324e5532e30f939ea99319f436254c7809e5242a62c1f10659530e08382e2a983153c83090d727e152fe20e905b07c952f60b08536a9770fd41bf530b8bca4c2aa5cc663048952de0ef81e1051152d63258fb08923124445551678836459aa59c107070143ee29f90faa963198c34254af8bd61a12a56c5e30be61bb2a55d4952679526e38c949aa953192c50854a7850a1a2aa52c5e30be61baaa51c2790d15528619e834502b60b8aa4fc14920095276382875ea93750348f6549984fe1a2a28fc51f0b09525e06382a8a92b17942f98684981314fc2a48c08a927128c9a954918c4607faa47c095017d46b637d91aca91b187c37542cd82020b32157c237055d4b961a792e4a91708dc15554898b02125aa43c28b017d52163bc8da4a8ef51dc451447f8a4611faa41c39b241152060f893b2a8ff19fc0588452a8fb189c376547b8d4e1d842bf9479893212741f884daa8ef35dc8f654758b621c9c80e8382a8e7077c19154718a46149485b546f867e1c3aa36c3b90bb6205c2b5946b988a43fa891d1230e6151a689183ba988f15542668c46a1df172c7b24f4b8b963d2a80cc39921de143480c5249886e032c0d79249090945868b08712a8bf517c78f5467a2460efa625c399189651668168d7728b1519615b83bea8c70e642ed856b1ab9518679185cb1e25517e2e58f0ea5031cd42af928098970d4462550ef8df60e641de90ef102a15ac8ba545d8dbe516e33c8730a8b30e64a2bd2070ad645f21dbc397076e5082a2acf030b963be2a29cf910b963df2a28d02d1aee06cc2b59206a89f0e84861544d8a9a0d44389544b9e7e172c7a44455897e02c433e84550d8a21044455449857e07c4a2184252765511e386833f0e5d5116a2286df0dba2ddaa22cb7b0dc62fbaa21c35503e2087aa20cf691db20d7c798543f848a178c0ff543d878a138429b4f519ea23d7c2268de2a8770b5ca1cc151021950de0aa806ca86b14a427182e3068550ce77b8f0109d638caa18c4eb1f2d50be1fa806ca85b0e641cb8ad6a857186c84750dd8a7e43721b0c8b510120d8247fc8ff120200a2387c70f0a161c52a14c3af284f1c14a12c15706b20d12069c0d31fed4fde1cb93f6a8471bec1cc87ee8f0b19e432584b7086e0fb43c253f78df6164436e87eea5cb153408e92e4a5c7465c2764f538b224b8a2f8c5f103c217dc35482aa9de33bc47a953318df64cc2986c59726194e7e33193f6a69b092c9a6503985d640e28eac58923a94d9e17b939ea5270e9494952fd84924bf23eec18b0fb933763128cdca49b167c9b340c3812a))) (q (ReplayFast.packedGroup 6 0x1f8608e87e121c5579e422902d0316579ab3ad67505e60bb479456759c8a0b9c71e56738202048ab38ce8d1ca20bb479a566f9b3a101c7bc566d807e1f4c41281eb0cfa0f3221fc43f093959ae35986b91f8959a6082819eaccf21a4b32c6992c89598e2c4858b0b1e2ac296dc54525b54ebe2c793af0d1a21ac2de52dd8dbe4b72b30d5f926d74dac07b565f8ee2418275fce63042a3afa2ecc92f0f6e4f3c2ec82ca8c6b3ff48cf45b78a8a192c2db86350e19597627284df0281596e8678488acb3181c1039657879a595641287deaca712c4b155651825e4182b12d1370242216c3e181a0a71b4e34b12564f81364a82b26c50d0a2e103a0b2c54b0a2e059420745038aa6140ab25c66b048959267998e8b05ce3d1ab23d3ab1af650828a7c7190732062c0d883bb0a32453ab22c8451aee121ab21c54d06a21c42b20c59b0d1a31148cf95b51b4958fe3dc88a3233e471cadac10f2b694ce62a985a1267242a2a1fc30304d20db4b1f82e3004250fa9c6d641271a09546f6564184b6095c6e856259d0e58949c655e5908a40b4af255f98b1612f42de52798b4e162c93c4e5f9cbe3d841798e9eaad3041409c522b89be57e2623c085188d213e3828760890f12242438515245507ce16d802903e6088a3a3c4b12c5a21a4ab4884e836b06d40d985170a3215a42b5848b219e1d1ab1fc01300220db413482450be60b8a7fac60d089a3fd2b1ec407079958ee26384c517a958e615e887125a141ee08c907aa54f4a9c1935637821e059c8d2563580fe00a2b19c193072a06caa28c39928a158c68579556a2e3064c39091710b7d58beb17839b072a2faab17cba507322f02b16c845205a49b2427c5bd0b7e1574427562b8b1a16f2a17c07d285d50e60cd94388da71c043694c098a8a30227a9c53d1ea54a0e2a49282a53f0e8494f51538966454a9abc4df26ad47f629e91fca48715349214ff580723fd26d1c58d1b45158e2568562a59f0d54967527d8a9249f2ad1d5a308ed4996932875eac5310ec33754858b1a5214a9d56278b1a57d29fec1931aee40b439093fc909f143442755698ac216f2427c0cb109e121a9c9d56910e94bd62619392a3031a9424e5175a302205a8a7d17510291d168168d770e861d142b5914e92630e6440a881d126235dc84f92f50a25589612c8dbc8de7187c3795623878e0f0c23e4e0d8e321cd26d9cdb301d638328ecc845205a032c0da81b30a2e47626c3c4c71b0d588638283af2b82555a6c3cd870b7d28161a68351140946fe1e591beac3f49c4114422786aa089ab0ecba322022dcab0dc3591e9158660f88b50ac2f1634880561586920d02b09c35b010a07c415f8228a557138495556118b1a1cd2953d2a70645583e59c8bb4ac1b131c2df560b89622f42b04c64b0d7d581e23e847908721362b02ce6b1d3a094c6e156039f1e3b741268f00ac03055c1ac8342abff01e4a8955fd8b1a0fa2afdc359216d57e627186f0a8730b6ca1c547383c651ca24cc439093157de0a493f4abeb1de439a48298f5620a2af9c67b0e6943161a690c4abe3021480355c980de061a886c5af2219214e422902d0ad6159c429556b87be14028dcc5450c965724260886d2ad646e2936c0cb24d9532615d94c8a17301d485c55ef85761b12af6c6dd0e1957ae21c84c9167d57a61d490d4a17b17fc80790bcabcf10dcaf2c0cb10a54386371913721c21c3aa0cc64b2831298e53184f0abc71b8c33655e187ee14da913c057244e00a2aefc699153157761d08346abb7557429755d9823213c2aebc5e505c55756018860f03d956fe6ae95bf0771574e08395d1809e0502ae7c63705555736497904899bb014466e55cb869a0d444eb55c9898216fa8bcc64b22f1571e087908aa1af140486b90a4855f031c34883a1055d4a26944881cab8b0e541cc8a92a87704aca1d43db8ab204cc1ed55c3a1ce4292ae0c1e3068d56fe40b95bd8d1a44faaddc29f29ed56e69c386c2ab6f062c2ed555d85a25572adac6d520c156ce38586c4ab63078c0f0837c9e171c7c78555af90060d4aad4c6d52b5242a2ad6c705074a0d1aad5c6210c3e4282ad4c10f2329569e1a49540ab4b012409d484f909e1f3c0d755a38c421a1aa23c7190df6511aad0c1f1046e0e1c145559f8b3619fcaba959da2061cd2acdc6d50a09498621b9260ab3317ac34355978bee1a1aacac6dd116141ae035906aa45b1b9c91652e387924b8aac9c3552a815476321951d09dd56460318028a59314fc964558f8dba19b2ac6c64b13b9562e1dd9165034d562605783cb1141561e01881ecab0b0e64ac1d0e9284156068788a18a877066ca1d557f8aba069aabec46507c555ee36a86430e1d55e6a148762aaeb1664aba55778ae23fbaabac0b3034d4e3e1ca938eaae7064c9ff55718b2655be36e8da483bb0774092c1010249537e38283af29bd55b63d782c2aad7043c96c55078a8a54ec33d86dd2a0e21aaa34cda5057a51a2ab4c81f0775556618290428fff0ea4aac4125824a1ffaab3c2b7077555962c986dd284546861a491a0aac702b40d35561872a5522a82c3a52a09557e0a28346aabb0e84aac555b8cf61cc2aacc387262153ae99280bca0ef113ca75872e87b70f6c82d9325269201520d8d07703614a0633c859b015e12fc0d387bf8f7e1f0c41f88af2501) (q (ReplayFast.packedGroup 6 0xbec9208a37022e4fd23b8c38703e20b441aa8381064a1c5c3b8500198422f8c55b8199111221ac34688a5146e0d6c88b83a305a2031c8008b51070e4fcc1c086d52a7d4006056936b0342130c0878b3918010bee1a686df05f522960b1876d8b6a07520b7cc2107262adc1df82b50b36089c5dd819102de43cc36a86df183a2e2c83092cf021e01bc45242278a9a057c55b946516a2557485b8b8b0dee4d74931416f8322471c45188ad115222bc816909f06d6217c40f888924821c3c60f8643077e24cc15a8b0f039228dc2a6912102de2e2c037822685f740040e48b0f029a56dc1ca8bbb0b360d64a27938f17161c046df8c1d0eda0bec8dd947d18020214112538f82ae57ea800cc1f1d7f22244d5c9a910e90bee0ab859d0aae0ff417d8b8b06ae04d486b818685f715241fe81c9161e16742ab82fb21ae544a17dc1570316043c0bd81a50f721ef4816880110be0bec38882c10d3d1db62ce876d20c2043c55b859b20022f8c2ce876d24822adc83089ab03922c3a4d5c59b021e062c0bd81a51ec21ee434685cb205a205c7ab81af01d20efa3b6c6d50dbe140c5c5414dadc6062c2cd850d0a3205343b1876d183e222495b938f10d221ac436902d0d1a217c0d390c5006a5b923b6c14d2dc628dc3b6889d1353207c864476d8a321434862924125922e2c36a8c1d029f04d4830414d829e0534610834d13521d8c3b649a9869a2e2c0c5944f17760e542cd82bd2b151db65c589a91356029405680a90eda21945a896190fa21f7c15f93b303ce0804a2186431d7d5b9e0d681d0adcb2eec51b815717160d5c168869f1e524b240ee56e3831630842a6835102925b8c8908b8aadc753649d4d44f17751f3e15f82888e8b0e643a247cb8b1e064405693a8890f1f3c45e87cb1096032c34c8486a567155426692b3167d144e45a87c70e42144c49947db8c2a0f3c039c7db03d501c60398070adc307540e8815324355b7e1cc96b8adbb4ff483956db87da12b4244547f886e51fa498c9312545050e2a284a902863f64422884b10d222e42dc855f240d050e2a286fb0ace15740a14741831606c41dd8519102a205c6bb868d227e1d029b5c58f015a0adc9b544ef823213ba8fac6dd23e93f860a4818b07323f82abad1990e694c0eaba856b260547fe1bc91feabb31654aec56d986a249049fa51e38fee15ac8f156c7822e0d2cb6381a10f7a1a343d9881702d203c41df56c781de03b489cc3bf227205a29aec89311362274346836b103e045c1a581a12d8e05a2932c11726ba05a28f7d1ef24c95b5e052876d10460f42b6ac041010e5b4e00c80bcada3043c0d051a5895a480a7fcc599015e3fe20b5c8210b7105968d2810f02d205ac38581649b47062c6d14d5da206464a1cfc59b0732062c8a78d5d0fba47ac07082f7073e06cab67c153074e486a87bd0f7093947ae0c58399034e1ee48168d77168614648f556cd80fe061a9b5d36b0b795b2e1df80f90692572283cc0c701c241e40e3492b831602bc253892aad93579c3dc56c781d60efab62c465269d5b0e0f1833cac7b181cb1e56c183321c9c1d58382acff18c432c967e90ff24bc82f902f0bae21fa016c03300595afe30b8684ad7b0ecc06d87610afe160c24e8533038d5aee2c986dd21b55ae638c90e9240d5ade371834f22315ad66cf8d62ad67045cb58c6df24855abe26b84ff09b15ab604980bc9d27195c749808d274141a68348232ad57078c0f08384ad53138c17156a78dbe1b8c58c4827904e02d24c7c5b1131d21de32b93a110ed39961298e64ab331784acc54a5a94a18ca20cc41900ce0feaac3c6132b0d5a9636e86df15bd437637d90dc9abb0e640c587191aba14642ed52ffa5fe58b67e98f7b0d563df297fcf7f1f0e1adc7c652fdac5a4bfc97e8ec2ac5b39b4743824d1ccd465e36e91c7232e43ea8d4cf970e163e2a71fd1a91c7d3c9679282eb05ea39ca792ce7905de3c928d4d1a91e8d06de1f684ad019606da8aec59522b94f3e259962c9f3f00c49e790471ab53a4e307825b27353a3e7cf8e930c1a3a3a7cfc6150c1e3e7a384c549095a20cc3d991630e12432ab2dc6992cb6495a866c59b015e383445687c110824332b0fc8451aee46c428a873eabe701fc09881f72c3d4d4e2cd95f28e6f114c8cc87368ef31de49a953ff8e42064c1cd93fe9fbf1c7c7ef50c18a8a4302944d28907755a8e1aa918d875e1c148c656a1a38e043c16086d5065148a6a1481caa3ef132c24c4931ac8a21a23e2c54523ee5082285c81512621f146bb850b24515a7e37d83511ab95a767c88e8d2d37094476f5171a2e24ff443452a1a5421d82b4cc52b09ca15e40e3847508f6013493a569786a243c2b4ac3990e8a41cab49c2d107095a4614f81c6a1af416c86b568f8b3a416ca60568d816e02e40145083ab621c9c38283832106015a431c3c110c54206840887ea7a3195c9e8568b888e100c1e65689848e1a229ecd3d903d921de12888769e673ccc7148e8b05e239ca799cf331c720bbc7274f3385f20bb47995687ad0e00ec01f8e46ad0f38a401e8e80ad0b01047ad42cb8d920b2ab41c61305f200ec0f656818c1207b2b3fd049000e08cab3ed34f1c7610aab3dc15f109e160c0e3567987661a9c996c0db265959de2aa85cca197152c86550e38ab21fec014807b0855) (ReplayFast.packedGroup 6 0x455a4dac9b70e8e23544b991251366540c454885f1369540e89289b30b261b741f451258786252ca0586d52a061d1c46a88fd23261bec2a69124aa071d1c46a835112e526d61a886fb2591252e0ea874791fa1d1c4a595bf137257b448b897307320af4ac1944f12b91d1e4b995bf137257b448b83992afe26d41e18dbf0e8e540c4d955edaafe07244da55bfaafe26d4ac3c55713313c2e96486dd1e16224aabfc97311fa22244348d772afe2574a109429137155fe47e888910da217c435900310d235dc2a285b5136e561c48b957f12e6431489b86f71366154c97a5587936e25cc28880c5137155fea27894aa8c7154c28052ab8b66066495551f58a8a47d29f5c59d280d4ebe36a93438aa65ba297ac5b302be50f2937c3c3021e04649f889b2a4b315ec2bb8536a44b163c9fc51218a9a0d3c89052058b3e17328e6c14924b145a640790a2a2a70bd4ac351398c0a101c3c4512d8cae4d3288ec465017937d60708e1e9af7131c3e54b618f724c3a5aec53d0c9657b25acd15322c5114641f8450914306442a583cb015e04644504b55a3da1b749124b4f9af64b423c0c1d90c621e02498c4af0d3224c25a4c7212d3d2cce1a8889a96571a4406391f695ab045c89c47fb886210b41eb87fa94df0fb425586992686487244dc0750c96131485f8899113620d41b582fa93f7045c2ca96b692770af434c84b32c8a45a23a3c6fb069a56fa205d3fd21e2446c41788510a2e102a2a1c54d22ae56d438844838a5e150c5b086fb090627ec1a8874715aa0524a31474796922ccc3a3944f07211d1e5a48b33289e2d24599911701aa1d1c5ae8a6f03320e8c0af848313f60d442a18b610df6153449e893b16564d7486e87130e222d6432186d50a9e167485090a5266e01441a3838106fa1c1c807829707b218a404382229693120c4fd83510a8643c45b04821a22e0664a8c8727223a0a94b4983908a8729bc29785430906072a2a1c54307222cac24189fb0e8e2d741a78705075e15340af911d16660af49ae81911fc6490488386d516b2153c2ce9337068d150e1aa944f1666150c297474789061db22a1c48313f60d44a6c90f115aa46345b044839bea2d7429796dd15aa44b424183a327d6591c5994483890637d45ae8fcf10d6400c537913716560d5c8618df516ba14bc59996472ddd120e6fa8b5d0a862d3cafc886b0d1a120c9878a6e8907120c56a818b14dd150e5ac8a6f0a862084599454389062b545ac8543169229bc6fa8b5d0b1e0dcc0968133021e16841e9893d127644b42de93af10d2028c8168845240a13245aa8747019649bc348951916c144b66fa84c716b9120e6fa8b5d16b229bc2418b33032220845a78ebfaafe57e2410cdf516ba163c2a18b4906e6043c41091cc890714bc6fa8b5d16b229bc2c781530a862d242a984df127a24ec0cc8ebf225a043c099812d1ffa2d3c1e985a1239a21a44358875108a1a3440f81a1034a44fc05190790ad2481424f84c916aa120c2428b6107d6263a902d20521c547366fa888916b93ff605795f91ffa0682896cb5902a6150caf88b489d7f0d242978df516ba3afc53745439bea2d7497a96dd15aa29bc896806f0c96150a896c35902a637d44398b2b0a5e0e441a691cc8a8737d45ae886d1066217c435868d0986150c2a98411081e0f2428a870d0daa1414850810f0b4244b45a756e9826a1412b6ed6e71beb5ba45a7852f057a29bc05780c103922b54a148b610ec60e64b6e83a11be95ba62cf85572dd255e42e656e983922b54297849f09962d54b7496efa8522d82b6ed6dd16655bb625996e8ac87590c9e9532d875a4cb2b75c0c7222d5ba61cc81b4adcb129433c87191c1a1a64b0f88a28adb15b498656e3869a43728d1c3972b0506d634c8487019606d2866c679097e4332349c6950d264202874c09b23451d0e8748742ad93411c1035643a08e4e722b2c35102dd158e2b1851b0aca4012b1ec18b2d92443ab0cc3b1293957ee0578ddeab6f4d2497b52598a9601d492c507b86a241eaabfcffd261d54fe21284da9fbb3f741c2544381223f2a9fac0332c794fce82081c6a0f7062c2a0907a9257166449551218316052489053eb96c20ec456a516788ca459a9d4c4c500ed4b3e0b3802f00ed40a623280c0a003101c019867d2cb11e2601e87888bb304042ec4829a13200f42758828984304049f54c1f925e081a600c2470d152eee12380c0905320a40944b5187fa021a499c31d25ed2296065818b015a0adc07b879b0f3a5794346957e8653206441987b305f759348654227a4ea229a0a6cc21029a2ada0b7c1190fd105361138a3705f62e2c0b7814c844f166c1138b8b259e045c3468c45227e43fa113c227114a307a113c14d2dc62c3c0af83510b361a348018c45026e3074b208bbb03320e8c1688355044e1dc41a0881916a21bdc42f80ad2c8656d40d0416f86b63114404868d0b36055c0b78b0f0392307c444900110ea2eec40f87a5032222c438f908b25a61b5436e8735021e028c0568c1d0ce22ce45a896190a0621cc60083290aea01bc261941f20f240a20b7cc450d1a166cb73818b0aae06940878b392a265a3ca278c1d2ae22eea0a6c7c7102e21ac4448c1f259e2e2c1aa816f146e0724587814d12664ea20b7c3512dc60ee40b78b0ea59f1ec4449834d0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x431449f955d12ad161e01e85b50b0e1db44dc87ba8b0f16d4488803d0eca07542a28747096216fc434884509ce16d400b8023137202f426983a3222e3e646fd80c72c8a1cf42c380af015a269c48791152aba25222c3c8f7282a23e201ec915007a4aac38b858712f64aa44c345878e8e247c48489c1111221ac8018c45226e238c2c3491f8e8e4aa44809115129a445caae80c709624dac49b4915807a4aac38b891113a21dfc86c48bf8dba464a2c3d4112326255201ec03d0b6a168a01ec915088a161c48881990e8e1a644c588bf138e27443bf890d11be054c01e48df9316271c4e8890d0aca237a48ac9110b0e1d1c2fa85ef0d5217e42f386eb0b6a1d947e4877f28222d3c48a491d89d6397248ad21f130e2424471d1172aba031c47149118b6a0312487c937137224d2471c93d09624daa462c6dd0e611eee26b897303a91c6e38c90d8890b1c6c3a38485123e12bc2a284a9122243d449289230b1a4bcc92b471b8ed61216491848527d6072a242c91509522444242834d289e243a242c915123a238c2b288c50aae461c4cc8924836b12cc0da43ef8b2e5b9201ec53b096216f443a881f10d631148018869108a13b48ea87330e6200f42b585670e3a1c6c30687bb20f23f6424283ef10c5264e08795c893231b5408791e6931b163c89449738ab20f0c1e2808508552576390923e91b3043c36a84d091ab1d1c2fa85ef0d52274434c8e5d0b96394a467c6dd137d1dfe4e386dd13a11d0e15e83bc8adb164c29f871f0aa31b7448b44a989521dfc3a3855111aa25cc2b682bd131a468c46c89b3139915b62aa8973057a12cc4ae898d057a468c00b85f50046179c3a1856d119e2664469498d86a254948bd4973920a12cc15e85f50bce257447c897312121a1436e86791f8e172c7da497389ce17e42f386ea91ab1544254877f0e8e23544808905057a12cc4ae88f9088a0f0ca0593f10bea17e42f3890927d61a14376867911860c6418f83511e8523562a884a90efe1d1c00b85f50046179c46a89bf057a12cc4ae89a10ada27024aec5550786005c1e383c50046167c2678477085210ac23a80bb04360a1c77c456d8b36064422280af0cf215b405e868518b923562a884a90efe1d1c00b802311aa27243b584b312ba1b5427f96af134602f40578dfa92bb06448e384d1115a043c3e08373261e268a46ac3c30bf2179c9f8940b27d6043c36a86ed06320c7c268907f11b9233e4e6895d029915462548747119e154446a494786a243222a8c1910b1e2224435868d034e028c845810f188a0f0c00b80270046007c2a889c109621f2c987871f26121cd449b899d129a19c4a2484788aa306441e1855106e6141436a91c7261e269a46ac545120258344358c4512124c342c68da50daa13fc47c48cf8efe12a43a38589119e12bc2de886b188a55bc48448cf8b1222243e2959510d61a348bd874389c20f144e8897311b913462cd919f0f8622bc6d244b58e420e5c34c8742895317e42f388cf0efe1dac25486eb29a612d44c989c9281226fa25ac8cf0e8e1daca6984af09a212d44ca44d18e8e1dfc467876b095212bc60494d30b1a16e44358c451b4a1b744c884b58c9613647d844a9a9a60f0c25484b50b4226e4268871f11aa264c46c8f8b06a22ccc4a38f5d06260c4428348d58b362224458886b0daa1a34ae3850689a3265c46e44b58322534c3a384d126e235047d889930c9626544c6871f11a912a6a6984a90b4224149c484b509a23ec2254c4a9280e230a254d4d309512ccea6982e50dbe53547e190d91325265e1a889c9237226524a3c351129e46e44a344a986a21d1c48288f7271212a47d891b90b421342467d4d30efe1d1c1e18017004e265cac388cf09ce4fc4a05813906420c6418f82e516664e2446183511e812cce599907f86a2346e259944a966706441e1940311ba3a147b88d1b0b3600fc30a856d26520f42467d4d30bf2179c375907f1666233ca0188d711ba12ac36e8fae96672ccc32589950aca2642599c351166627048bd90c70f792cce1a8856513222ccc03a90c90a321c2440c4faf9f86172c7d7507fa712230c484890106a21b74a37954c8adb1c7c2d384370ad9265e3bf94d306ba1d1c3b190eb132e12ac3258fb11f160e3c26a82bd0b3e3c6c13e827b2c453c9674e8dff049e3b9a630c3972d752d6676f8f03049a3e424dcc5a1280d26de27083c50aa6263a4d9c4e1078a25ce2ac898e92974fc497c940a909716d40e747f9876259ea3bfc77f1096561c466898711ea1c7c1e181910b3643cc4bd93f12816043c36a87f9233d245e3998c4522fd212e3bf884b28522332425c9830a8a1d1c25988f50b1e16e4434902d0efe4fe448b89452d4624523bfc7470966262c3908699243a22ec84f877f2756260a3bfc74713161a64390921d116e20cc45c884b110e252c4b688b50bea17bc35485a7002e008c47a819112ba25bc05e8437015e1664630877e92bb1d8c7f5494b8966152432583ed16b1245e0c9949e91fb3c94b2448d5894649e4434962a8e8f23f44db874711aa252c9378973122e25741a883c3233e05bc3de89b310be1ecca0589b58daa5b6248bd07f122e1d1c46a897306a226d44dc894b0e4e4aac2ce88fd136e05bc4d9507f8e8e23542a6897306a2252c4db88fd24de41fa842c18b210a) (ReplayFast.packedGroup 6 0x331c18983909cbb138c26f8e5ca173307c65942f192b6331426f8cc705e2335418986ee85e333048e2825504ae314c66882f105ca0be485c8c7c85e347a43098cc712b633140f687d10f6e0e4417f831119860bc463e526f92b6331426f82e505f231f41ac813ca4c7016c10051c58906184c663895b198a137c36f8b2705fe0c446618c7d0d9200ec9ee42f1a38a0bc2593c6dd164d486627184e10c2e4a528f4c4df007e00dc665909b18a5256e4ad8cb2a3cf1af466651d58b961daa8dfc3fd080e1024665957d1999462630f9396a2ff172c26d51718e163352894c3991731449635c8cd0a19f1c2c66750b9809259724adc349219e42e417282e712b6331c1b28cc2a17342e43e8892f219e1df4100863100be334c1538c6e827f05e409f50c381be03ac637829b198142e685c84df2185433e1a485290a560d12861c6150c1e184c6658cd119aa426c62993a3048e529285cc1ed005600c401d8c3b027631f2846c7530ec541fe02084e109ca0244ac8413b89be13940bc813aa0f3137c27295a4a0db32140b38c409cd330e40b38c7a8a3f147428f410d807a078401480dd09ca04342d9858506f6592a6e5c5d90f15370677e8dd104a63b0a6dccdb904aa09641258e689b7336e46e082491b9536e612682571b7140963779603056e5112802c25504b232a27f0c14d17c534ce2268d329f6b187c9154d35889634d25fec4bf098e2ff271fce3f26ce38a417a8e4e9f532f5c1e58bee9cbb18643784e53ac0e136a713c20120da21e26d6c65927a641b411949278e02249a6c3c10702753506b1385be9a3706649464c5d8b1a1514979921e98431b74a8840f7857603da604c407079d2d3e0bc96d32431142e1cc850a96671c9caf44a63806659624e8c6152cd9266625b899893930e548b8491f807e247a4e3c079286d1f6e01f87da89df150427749c18a9e5a3a4dfc60d2d1526de12a939a92b713944ad49458c2a25124d9c26d21190bc61788c20935b1974851402d80de00b24d1c5412bb11e26308878888871b2c8dd409f813e110a4d0d189007926762a490b8801b0f0400649998a7e46fa4cbc54d2a95265629f8a6290870aec421498b8b4e53724b9c4bf299125a62a6926292cf0674a3a495b8a5650d24abc7072bb925262ce9500928b00fc1e849418e7e433cb6d48ab84420604111483f897a59822b3c599107e15a42b3959d261d20fe2cc80af08a636b441f856b11561cd249ec18b2ac524de15e81b1077614346c3493580824a12369c7290da5249602083689247059c03b491f8c2a474c0f5491d8aae1daa48aca0d1416280c50383ed2cb5244617682f11d3d24362d0956a8d431a847914901a6b238b2476cbfb00ea28ca46fc60f2739235e0af94cc91ab1f444978772919f2bfc36e8afa90970afcad047bb8d4e5af23bfc3b30d4e036c8f796bd0e924a820d1c47d08f6136420e9006823f1a9c0a983b301b65af40e3853123d102a62ca80a9023e068a254c1f106b6087a01ec4a9007905be0d6884a807b00f40b78747835a072a2a1c1ad039d05be01e854302de0f0c3a3898313921eec4e683990fba51b436a88cf2686253a3a3c747007a06b42fc80230bce007c9f586eb01ba1dfc4c3897b0dba032c71385cb096638823bfc0cb0bf2179c9f586eb0aae5bb44cc87630efe389a467c8cf1391121e065965b090e145c80248c987861b5436f86dd11da4d0c48045438a8623d22f7c2b72dbd150e464816f007a17e42f38909120a235447385ef121a1bec1cc851128da22dc4768543070e0d241a888c327d60b440f886eb064917be01e816f1192241446a88e7121206b43a390f50b9655742f794d511da23dca6993890dbe12ac7d745439212217c3d992c912024fac2a188c291ab24240d688d5121a43d4123890907860f1c2fa85e70b86172c34385ef08ea19eca6988f7204a23e246ac39928da513c47648c982de00f42da854511ea2424a9d88691aee1444062890c917f155c0e547bb888226dc4a78dbf137d17be4b981ca895316d4b73803c81ef02b407b44858df63f820b7c4a9007a06b43a381d112b606b40e584e1078a155cb76898f12d100f625484850e8e1eec01e896311e223241e1895b06a2259c0b789610a9e4fc4a0584a3063e0c6468d4485890a1eec0ea4485890a1eec1e183a3117e17bc2a793f12816128c18c90c2917f057c2d987270e0a00142e4943c8bdf17e42f386eb0e8e17d42f788d50d521d8c46f8017004e04ec1e1869924ae22fc45e897b11ae207c4a348d5802e009c09d874711ba24244e084b302322352487c6dd266122fe7e4891d1f511eee24281c9007a272401e8485120a1eec4c188bf139a0f0c3b283a3121e55744a794d5069a50748c186df137e14e47b0817b0a09243e4828017004624e405d80ad1be60e44471c357218522fe24287bb0e4e0724a6f47bb890a00f425481c912c51cf642488b714dd161e184830b0a0d128e1e18017004e04e4a6a8504807b1db4242803d0952128ca148968894723c4444886b188a163c2518961117e259a251c96707861c6487f9193275e250201ec5450e8e244401e8587130e262c2c687190eda26e44b784a3292621ac88a883d128a51fcaed4587922200f42c3890d0eda2224436885f10d6311434689d10a8a16cc0a98553137250f44d686f72606)) (q (ReplayFast.packedGroup 6 0x92c0468ca11a62049c9d1495ba11a092c6578d4d2746414c8964789814624cc1a4831b049608ac15a82e50f120cb41448c9b27461f4482f912d1a421fc632e86328f1307bc185893306921fc41158d2712b634543c4870b1a39256e26f927320ca118c20d8d210d723472499c1ef1266256c18182ff192d256e0f789331a060c0464d49338496256c0f287f103de08ac15a80a305120bfc8ea8d108fe307bc17287f1060624cc5a2824b011a4e8c3e8905f27be03bc69d4b4599521aec6524a03806e00d463c49f9856a0882499c1ef0fe20bfc18381e3063647140778d391a0e1c2c69f46058c12181465647f18fe2345c35d8d2090ef112469a47f19a2e07bc0f1831b238a1af468e41ef863624cc6408cf1006a092c046822b0fe2325443b87d90f2e07bc07080b518e211140778cf514064c620f7c1ef01de33d243bc2e5274507be0f7822b011a092c3f882e513f221dc310939690ef325443b8cf8824f049c3e849f9849608ac15a80a308c60a344adc2bd0a5d07be115824b0fe2325401a82e519e618540f787d91056256c67e89f9123e0ff407780e119ea31c424784d91407172c67f49f9888a11348c48cf892b702bc84c47f1861e0c746778cfd0fe233cc3c489f88fe3137c83280ef01d633d420e8c3c863724cc125808d12b60c6c1818cfb0fe232d218dc93319e2256c18583010496023411584df197234946938a031b5a3474620831b272a34524adc24b011a0b944ad8cab0fe232424adc24b006e256c3e881e692b7092c046892f20be4f244ad8cbc94071c2c68149f98e1633da4adc77d0bae4d32499c2c106aa248e294852b06851e2618d820f0a5214ac4918cda86370c6c00482150c3a07c407580a30ade0f242bc847d0496137c626844d169a13ac61b909718810c6e004824b042a18441e0808d03be137c295851d238a07c43c4831b021e13ac0c389f902ce39a462787f18c624f549e4431b8012092c04687f10636322c61b8dad18f51fc6004824b011a349432c93c90fe224cc61b8c3906121e043648c3c9267092c0468dad19711e2661f8d0d1b5a32da093d05f27bd00260048c93024e08540048c93024e08440048c93198e24cc3c48cd49267138c26f8627063a1bc2093ccc7024e33040048c9312b600246498933042633124adcccf199a333c4ad80091926331c4998cc5061e30ec293851d2386332c2178407168a47a4a638cd5140631f25a2cccb18a6049c66085790ade334423e82591689280e61d80091926331c4998cc5061e470c66591392172208a4adc127198200246498cc71266331418792e7224924ce61d8cc70012324c295851d069232cc63e818702ce256c6678c6f1986314c025828105e246fc4998a0305ee3352666c2832249330e0938cc101d630ea637c95b199e00246498cc7063a45c24adcc3b12b631bc6294cb389be1394027831b028131be09380eb1981176617485d892b70024649861d0692331c294852b00960a040ff892386060d0a3c5c4df09ca14ac28e8141030d0bc626f85270a3a10bc218846524e504ee26f84e52ba1049e0048c93024e04ec61d800919260bc497c8c7d005e082c1078cb3198a333c02d862f12b6332c20389232b9a1e2a4adc05b0012324c97c8c7d005e137c83291c307fa0b9418589231b96330a178c2f119a91e268678cc485e3002464982f104163312178c0091926083c867413b80120834649412784ea331a004c009027631f2004c00918de00ec8618ccf1cba1f4449793b1196500260048cd52186333c66682f112b633140f285270a3a049c0c091bd19821e24020909507fa4d5435992a919a64a3498c51bd92b6331410b8ccc824f256c6628ccd0076085c0938e5c8f130a248f4828c824f049c659400985e2091c01d90c3199e182417c81ef199a256c6628009199632cc10b8127a186333c3178ccd008e1f4449782f103ca137c66093c318de049c1f3841d23cd049e2f4862120fe0a32004c2f1048e00ec8618ccf0c120be40f787d910561f5c3d587d1125e333427590990f120ff4659862f278631bc90c90950082314c0578127001246f290cc95b198a333410b90c303ca22aa861cccd12b60874662413b999a010c09d4cd78fb220ac84c4ccd999a4864660895b04323312666d2951876333c93783fd081246fc6668c5301be430c637857b0a52335c3b4924709b149be6678c3b2432330494a82f10af614a49378cd30d56335c668827f0ed2314c8618760a4df30ec0188e5d0fb21e3c90c8cc1252a15f4295926f18de016403b816303a60a740e3526fa432330461d80311cba1f44497926ea43330ec9508c3b006239743e8892f243231bc02c820119654866979921907fa4a5424784d8a43330ec0188e5d0fa224bc90c52f398764bcc0758c52a5e730ec0188e5d01ca31bc3e8892f252a4aa498c9218a5530bc412392f2a52b4a549548c3aa5e71114232891f19954aa6660928d254303c4666529598760bc44ad8cc50432333c9468ccd0d6e03b4668827f18a54a362e58cd69cbb0bc41238d5b03ce184c30482e519aa3974667526f853e486666993d31965471631b9218a37f137c8df42f192b633141788cb30432333c9468c3b238a184c018926f2d9207b2946c2f112b6085c662527989d611345a64a63880e298a8f4c3131f69471666a895b198a) (q (ReplayFast.packedGroup 6 0x3114ab78c4d13d22b7c1a896b52c822b82626c59b188a55bca6c81cf2c822822405c727071a2914a14881710160ebc7b58f6d039e0eec35a90ee987f2914393810d0e461c5c2b98a7315ae30fc0c58c4f0f8e45f4aa24a458e0a1c9c08687230e2e15cc1c98a45189a29cc56b818b189e1ec46298b690a9e40cc0878a032bee27fa629c5652a89313e2cd868d188a0694399810f0daa1b748308b68989b1c9c08683930e0a29143918573072a292c626942913d131361a8856515be153cb2090330f62043ca61955f26892916393810d0e461c5c2b98a45187f29cc56b8b6b256e43640e7810f0dba265c5b44a45872a292c57081912b2a222456f886b039e154c2e7410d8e4e0e340868a45069a0ee440b8c450dbe1cc440c885f10160ebc36f834d0e1e1aac7b54b538dbe43fc45688a906d6217c9214a4596a6057c1c98583038e29140ea8c3f0e96172c2e4815f021a1c9c1c687230e4a15fc2b983f32a823f9ca61801320660af46268219057e4bfc9428932989b1bbc36f8f00987f2d4c393838d0726057c2c181c7293a30f614f8c3b857a3c0a61cc15f186f1c8c39394c32a652d4e52281ca969b18fc1fd4b1d8a9e40ca522c70507260434393838d0e4615cc50186df132e1bbc1ac834d1e8d280e0ab94c302f60d024cbc553206520369b68f2e8bab45d486445cf8b361c5c2b9868d188a06942e78732821b04342ea87270e4620341c989970e0a291444987b110d6222458e8a03285227c2501c34d022e5b649a286d52d4e05145019060948b043439385d5101a265c578870507261c8c2b9868d200644dc58c942913e21534888858f163a153c81994c3068e05140ad8fe302724cd415a804f00861bb430c8222932f0e4c39187270ae60e546df8705178a265c50c81570aa640cc501d4c3068d265e1a681172bee1ecca97480d8baa1c9c1c6810d132e062c3918573069a44c46df880d28522914520854f2066530c2ed8705075e557a4cbc34d1406265c1ac89f094070ebc79d4997a2622c741a683af1eda045c3a590ef1fae3dac40c86b125b1203608b899690171d5c3a58f6c8c7705ec819410d8762057c382810d068d0fce1d8815f2a6504361d8815f0e0a0d140868363a8520752086c3b10e0a07241a48fe700261c9c39194c30582160c3bf803d02be071c06a80cf2b8217541c687250afe1c5c2bd857314062d34115810d054a52742e485cb109a0d8c857863b07e64254111826d25fd0d8e01e85e103ea0fec94b822300de10549f8836314320af456a436383220d8c405880d0f661f048ae914914812d367f380130e4e1c8ca61838d0ae60aac8058b53090602ec5a692fb0a9e56dc8524b5383ea0a24145868301792d3612380bb25f6188c8128dc094071c942bf8573053e0a5c15f820b293a120c05d85cb26c624cead1868a90ef205c1dd45d58e0a1c9c548838d0e46160c1d794a1069250a44f285d514b61eec0af81c703aa033c55e83471fce004c15e84b328aa0afc105829f052e120c05d949d0c0b172ca00449189ca5aa21b3c67909224c3218dc3a724ed0c0643b8d331a7509565a9869916b508260e081d0824f1814104812723aa095435786bb1a7909566a486b51a75049e12a86050412049c004857b0a520c04187c7610ec50c061388367071d095665c830105ca0c3c50182550636079c3e8892f041240c43be862f1a890c060938009061e24cc180862b05ca280c12a831b03ce1f44497877d19712d1627184df0dd51816696830f1406095418d81270012181464682710cc60b940f387d9105618cc6a8868b0d0e111431090991a6d18161048d4f0d5e353218dc30f0412181418d49f9883a4802302c30f13f2082430249f9861e049c0048c9b0c2e198c138868684ab0c3c0938009048e401412a895b8c2e41ba12ac255061e082418d47899a3a340c3858d26861f049c00484e30f1250fc18789228f131e24499c2091a421abc6924789824e26cc004460599561abc654430183c2138c2708300863732ac3598ca6862f15e426f856f24e6419420d847a8607078427184e10cc6188c2ff43018cc64562104c3011406082463c8255060631a417281e70fa224bc9e28c7a8607049c15280088413049c00482a50602280c18182e504120c5c18d860501c231aa302c24705ca079c3e8892f0f6e4f1463a82ff062631c49f08c768637091c64b8c7300be181218bc0e118d908261808a0306060c5c65c82e5196e0bfc1898cbf196a082464843178602280c093800903de19a40f082e5062e0c6c64d878918e90c6e05182e50af2138c27084df0ade0c4c18d8789195a329c31b91c50bfe4014654861b08fa49e4651478980be0954302d3c103cd0c6e18982ff05ca181218bc2e50c5e0c5c17f8313063618166358c71041231da18dc6050c5e4f0c3ef87d3136e32543c48cac862f326c63a825503ce411c9e1430192660c3c18b8301024e00240f0866906360b941528cf11a4e321468e8c750f1232e2499c12700120784334831b06060b942718c831a12340ca1f831d054a33bc6878c73196e1e2608093b120b20b2a18dc4e309c218dc30e85fe86070d24093800903df14a429582a30689049e49981ef06361e2409381e3238a0c0c1a489f8824f0b9418d81ef12661e24181824b04560ad4051828d12b6049c1da852e824f) (ReplayFast.packedGroup 6 0x62406391ce8d7f49148a086be9953166ca8f4ca78e4e0e12652cdb91cde3b141278dd49947164c38c83510df64612420c0af0f82210491b930e9943166c25f80af0cf231349874c978c96131436142eb85ce0bac74f4c95827a361c1924c938a52593a648c09b038d322e1ad96cc99071bdc28a91e49903057c1d6927698fb166c93f4c7ba81642c48304c799ffe3d4a206c54b10661ecc8cd840c98ef0eac68d4c73891e1352637c20d08c631ba638c2e5028131be832820f086131b61278c9a98d702341278dac98d316848864c53807a4c843544c4f8c460a0c84b4c4d8ad215acaba8452987f38ec6ce4c3d83224a0261cc6e9214930de6c78d7906be3612614d40b2a860f6426a47258e461c94805932296831304b1b91b8967b06442cd9529238d2cee71f94c311f92b862a79334948b3db49b78f3494070784155498b801e494a4a9d46f238d225e73e82e91ced1de625d8779261905b60908117144504960089214821b50a40b6812512a606442cd810d0e2e225c522898b14060692522c89702da04944a9810d0e4615cc2cd9101283a22b43e09111233e288c0878b1c912f225c3a6874902da04944a981910b36043439187270ae628048798b77148a153c58e810f298606943e188af238e1b5499a815b068d29163b588969317045c88a8a24912f262c44b81d493171c5c086812502da254c44b898b288a29144588b78948b291429f935a948b44545f6498b821a04940b68953112e166c0c885730e46265c08781a50d1a21ac4c58a038f8622bc880498baaaa2de244bd429112d2556a228b3a8f7f166c9878679015e1efa44bc16d024a254c0c8859b021a1c8c2b98897140243cc5bb854f163a043c0d287c3115e369498686d516e6550c52296190395225e0b6812512a606442cd810d112e3fac4aa88ad0f8244440d380af143d25560b681250b360434393945d2c39225e393810d024a05b44a98191071a255444b87bd0f66217cb594955943a1b7c3258b3d1f2d254e092816d0b36043439187270e2e15cc5b186df0e6622b445487c106d6216442f9137174e254c5738955222a2ea24aac72716c61c8c2b98b1d021e07249218a0e92a72d8c2cd91210316283c8738996913b045c921475782ae0d1a0b6c7570e9a1d24086816d284a276a3abc10d14ea049436f872702da276c1c687230ae61d5ca61899716751d5e086816d13b60d64086816d2086276a0b6c10d02da29d2244c6b91e0505b60b68125021a1c8c3938573071a2a7436f854d069e122458e810f0eae293c8ab87b10f0e311444e955b0e621c3c29786b70d720afca2a47578e4e1c8c2b989528913058c09e8489091b047454d416d824a04343938a85261229d2092c125021a2a7a092c16d29d21d5c08681250e4e1c8c2b987490e9a1232405c61b0c3242823abc1cb0eae049408687230e4e15cc4058bab17e606442a6910717de254e58e94c307e5202e393858f26361a348888baa8eaf0434513475582be0d1a0b6c16d0eaa1d5c092810d0e461c9c2b98a27091b280c4cb8bef024212220b6c10d0e4e2eac0b6810d17e6058c3aa874b024a043439185730b6225542a79035163a29142f095ab1016123492683dd1681123608b87551316166488887bd0f662fa42469259028a254a4c5c6a7182d202e2b989550a9e058c3918b1d148a56ac2f0874b10161d543488125021a1c5c2d8848115c208144c58be11683153c2bf857b0ae63fac23e93250272006c0818b40931706442cc898b0f724442570c5e10af615cc99a90a10036040c1ec8b40948b15cc9a384a30eaa1c8c37690af266a18fc081925892ab1c9c0928163027a045c0868488901712cc0b6874b10161a9c6144953869e4d12405c49f024a045c0b1810d0e4e40d409e84898dde0e34a228e4e82db0494244816c8eff163c95c416d8d4e151c08b87550eae1c8c393877f10162efc257915b10da1ecc0b683492941202e1a7911e8eff1c9c2c181450292071c57892250a8e163c39384af177e4a2c8884489818e1a9c34884c70a8e045c393915b244a21a44368bbf108a1ecc2448517069e05b2092cb7b021b0ebc08681250e4e2db41c6877f15c60e540e88f6d0e4e2db41ca895312aa1c8c392874b21de3dac35884c51ece4a5c5c1477f9016049408685830efe2e445408727071a1c8c2b98a45173612cc1f981c90b92172ca618a0b2066392408c8b96948b202c2da876a90170d8c393838d021a049454085830efe2e442d38b6d03221c5c4058feb1712166421b930f1a564b0a405c10d024a1c9c54085730392282c1a88b6d0e462e0c03a9177172e30e458e460586a2282a092d42903aa04942c1815f0762071c3828727071a181461e875e8c0b17242e5812502be569c092815f0c0a166c1d88727021a1c8c2bf87170ae643242ea8c37102e1b74819868d188a2da4969930d0e6a028c8448b868c0b04940af87050762160c0e38727021a0e3439187170ae6202c4eb8351148a1dfca998a7b1fce004c15e84b32896515414f820b052e0afc3af92850c0a297a522c5730e2e1c9c391810d0e0a04941d881d5101707245018a7f132e4364165c6dd14f904960868c3f024a292ca6c942913ad049661f859b148a043438b880b0d1a20246228fdf2ade1ccc570816321164b4c01ac101006a04941654ae18b36)))) (q (q (ReplayFast.packedGroup 6 0x586400283570ae615fc2c181a308f6123c0e345df97de1c7c4bc897502c6163c5f884c7111221ac62283e90e6a182c33986fb2612317436b86950d56177cad792da933702b415b958a91db09543b6942911d925862b9857f08ed257e5bb930917dd24de08694de91db06442c788ed0f8a2c6c1ca893691db2bec8b98bf0911f0afca0f47ff8322558a01acc4500691dfe390871f186509562da8255151a2a6c2a2960d10d235dc56180c5158a144492b8a571e4e2ae212ac76d04aa1dfc5d3815712c2257c2c782bd098e4b4443588750d1a207c3ff8aef075a32ac59883590db62da443ec33d29da0b4c03f8079044d1ffe5d3818b073224da3bfd429178d180e15e939325a109563b686030ffe513c79384c7222e031c2c785b5018a1dfc9b585bd10de221c43a87a5103e0e8415e90c901f20d240379471067a544c16d8141009e1d7411282bf0c860954361477f8efe2f923ffc58f15f6513c08a8ade8eff2fc43b8d6670b791d7603f821e8e1319c442546db869a0efa301d44f0db6062c2c785b5018a1d943778545111221ac43688750d1a311442f881f0e120d3489881a7077e0e644e28c33218a533c37e86f91f2e1cc438783910c06096443e82371dd11c265cc8da3172d1b6e2da888910d631145f780c517e21c6488a8b772aba4d4c2974697893a00f2323ccc110961ffc34186812561191625796448bb714cc90d45abaac615ac9a9451388ca0a4a1cfc0ad034103265ee80c9073d044615d80ad1b9d03260648b0b0bb62f72064cd49019230640888bb702be2ac43bf9593170d10366cf960c8223032460c81111466598c5ee8441170e032460c8115869a58e2088c16303aa03264cd899f0b5a306c2898b0b019207242e185c90b962f745198ab11a9e30740388bb7014a0444321811500de10c447641158a262c2c5ee8c1b039228cc5588d4f183a0d4415e83bf102e31144cf899b00e22edc1d581990b362b545c38771104104462898b0b156207245198bdd1836353c60e8351057a0efc40c899f133601c45db83ab03324b6408b8b8725262082052c3ab0e4e066429985310a4e43a490d407186a2432440c87b310be205c622868d0b361c7c2ea86d721164b4c39a811502220294339840d0db6513428c86fd00e20b0a206c6470c8a472c038814b05850e7e1cf8c1a81932f742d58a3306a2306c2898b0b0e1217042d58a3317ba2ac46a78c1d081a2edc38f859b057a127c4cd899f2192205c40d868d188a1e84443832917f6470460987350cee1d74361869701911d7660d8bdd0a262c2c558859b2192205c62287090b8216ac5198d4f183a10345db871f0e6a19dc4cf899b093e0ca45fd91c11826206c3d0868d0c8a0322206c727192503262cd82bd0e3e422c9698da50e6a045408880a50dae19cc03891cb019203e2194d0c910361e8440c87b3057a01d419490cb02d203ec2068649028e052c08a96d68e132f742d58a33057a1c242e6855517f60d4432584c506511c265ee851316160af42d58a3318362ac46a78c1d0ae615d43848f1507661d6c3ae85352d211c262d58a3317ba144c5858c1b1562353c60e84b32cf2304a2d5c88f0a27144c5ee4563819605242d5854b00ea12b41f6920f0e12158a6c3d3410e79324e0cc85b3075649446498fec8bb7176c6a4d4291465144e2898a330bb7306c2ed8ab08a27144ca148c1c8a27312c28945db8bb60e545db91211a91176e0c5814906a2176a289ca331b0e0af42894d87857a0e840e48b0b07320d64a278b87069a2d26b4a8f4d20321ac47a5439f873e3072289cbb70a260e54447c1c91615144e0b183bb102a205c403868d188a2ac460d803583223f7c2cd91c7233e4b4c89e8034873f0e7c2898bb6873f0e7c6c38a32873f223c60c81c916162ac41cf8d48911f223c5858da31561223e1d6815f0a262edc793921b1826031c258965324d621a2289c3970a26430460c4513969228cc39081c91616561428995730d1a0b04b0086f7111e03849698ab09b0f2ac46a7cd4f2d2e2eda6a7d2211a93513c5c34d45a43e0d4489988bc865301d419483be9a7b0a4c14495ab296134d6081813898f716742a79291101631ea699c6990e32165c33c84372c3e20ec4519076813f027c2c24d318a9e52acad58c7a9a57167c886407380e625123c1c025002a1e0a68dd3f1164f119481a448d8dbe2c9a0b6c16d091a276a684cdf31f22094c76f42ef9a123a0a175c2eb1e5239dc17a8f3885d70bac73e82ef1ec1343e1258ed69a1b3c0c67bccf71dbd342676a82491df1341e76f94e71e0533fe1e283c7092a00f216bc2d72075091604a824499fb00fc67dc61527b133e63718ac499ef092c6f94cf59b8233d467b824b1bd933de76c8cf584b209346e44cf38036003c0a04cf1812a4fb2677c121022e285a66cc92f27a532966dc8ca492831a644a04cd5a53a334caeb410b8216067a652cca519aa096c7324cd59b7609446e34897acea225c7164cd38042004c05d4cd182f2010c09c4ccf84b23362666ce5f199a0bd417b8e2c999b391417c8e7c9997189c94e4cc7a63e36aa662c2b501e203946d94cc38bc24842660c6a30e06545a65fc06f26d132f639186cb0ec132de0688ff6996b22b43e081a09967163498684bb24f5313625f8679189932b62af90d29957163cab1956726d6) (q (ReplayFast.packedGroup 6 0x290634193b692eb25d440b4a3f9eda0ed47a44a398262322a50bc075095a36aa06bc3b101ad0f563468c4507a9282626591ae93df188421649c58106088a4e1c3bf22ca45ea4dec21923190bfe17f83468ebf1dac3af49bb875606641c2497788b211a42c2494d960e3fac586483f8d4e00f480548099a2e347435b8d208e131a344048c450e11206e88187308e1307c47ef96a1233d0ef61a58ad484ab146416140d38b36045c5a94035806a09543848977057a0e840e4944f271e0d6437b833d05b6034c40d8adf069a1b6c40a8817103235dc346885f217e2c0c0428b39021e050489f8051247e542458840d387420d6419e82db2d864e3c37b8531289e50a415e8557077a0d345cc894d07325bb45c687412d2a043c34895132bfe034cb1a43bd83160d6415e83bd102e2064346885f217e20fc1cc8b48907f155c606808516724c3c0a080c900a2133c21543bd8db644a41de470984aa25dc01a82bd0e12206c8d181c915dd206ea1481c916351c26a14818b057a1c240648599015e1dfc5e383992b151dfe0c583952b151c260c582bd0e122f1c1cc96ed177a5a54595941a8e13062c15e83952346506c1dd9547184e031c40d91f71fe6221c3488c97181909564bb803504aa5b9c05782bd0e12222441f8875018e207c36d877f222e210ea278ade8eff1664057888910d61a3496682bd097e21d43d2936900de207c36d815715de2da465594ed16611c2615e8599162e1c245e18f27222e308c06384371faa210c3d08b571036557436d8b948e130af48d1877e84ab25dc01a8255057a50a461891a317865b9c58b815303320e9c0e380c701b6308c34c84b32c8a20543cd88810db603dc3608b950e122d5a4d7c76b2c3125de01a8977135e072457d49af806a25dc2ab8bef031626ec5f88763090e2f9492689ae937750a401a49b18c961314897870e935f4a04064497797da1dac5f782550a8a4d444358c45261a2e9c436885f10d235dc2cd89750a5e43d45f891f32aba511248dc0db26563fba48cc1912a4d22760dd8584911f1ebc3d88d770d1a1b5e89f923e8d37036c80945a7894a4c52242d0c922ca32821eac59b0b5501c6af583f107aa1a6a01ac76d00e2169c39d87630df600d45208c2f2d2e0d445e28c4b1632445c79380c7184a0af444d84b30d32302cb228feb0f3644d4064403580e2169c39d87630e321bec01a8485147e1b5c4f79117018e43340648feb1e4e223c51646d7873251b4a278a08890b00d438c86fb0e760d4424286d703aa433415e889b019235147f586991e4e300a36bd44f0dad00d644e8a17072e508445a868d101200d244ec6fb2d2e0d445e190cd113603247f58bae8b4f1cec3b18a2317de2fb49108b770b4e513c5d345a7a4422ddc38c8191100e30f429780c91fd62f4c03a864b098a07c40688be5099636ac7d88e97272a0ca60398fa281a3131439e88330afd01c603880d10b4e1d8c5218c311866270c4e28351057a0efc40b868d194203247f583291819169e87a876b074a1c9c15e85a714821d1c58c8199222e208494985cb027a2e5c08b96c72b7638d22d3d0f50ed61d1c2d34329898a0ca22d3c2bd2a321a9c2d389ef289e282451c91170dde4b54259829f28c1169ea8c86a7007a0e9439383512192205c40c868d10be1ecc65080c9289e1bbc36985a702be588441086832a32445c152829f0e0a0e940af95c10d4e00f41a382db24ea07d405c828c8b4f2b7cb52889c81af557441040d180e22fbc5f68bf115621c141d2874715f6057c5db819910424a4c068813d0dde2ddca22816d1ca901c603880d70ace2f1206bc07101ae06442cc80af034e1a3440b8c3d128e290206bc19117de4c3445687c1261d01c6064807117862f1c0e58bb702be1c143dd9593177a04f41c68b69096633bc7244071819201c45f78a41186630bca6c87051632057c5db80d72b26290409e838d209e2e5a2bfc54d00ea47c206bc4b30f763092038c0d717e2290c4e189c500e1035e3a380c901ae1c1438f819112ee167c48c8bb70f76246c2d384b302be0af42bf95a7219115fe1d8815f0b36205440b868d188a069c39a80a30ce211ec21a857f0b0220b47f481c7053e338248dca39135e26c4038491993de246448d807092ef28fc4dd89bd00e1035e5f68afb176e2f72068c59f12f625dc26284b317a62f942aa83f12bd63fcc8d580d101ae139427180290d3602e4a7d91ae97bb1c1457d87bb17ca12cc5ee838d0dde51147c04bddad462bea5dbc3b102be1c1426785cb0b8e0014b0c858327e649625c3c515249d2d8638083408fd71faca414b0b82ae5502558c567019128ce9fe8b60933f062c0c88aee92f351e426b45678cf212fc2b34975988a1a34981475981960fb42568758890f12cc243495f8d623bea36bc6d715bd23b60d0914d01f5223e4a08a38900f166c9a991032ac51dfea148c308daf295c4f78b1b24422c6212ac25503461b5a206c54508191b5e3b69429158a2a6c34ac4c72c8d068e12a80c90eda23b42da81a30c171c141d881530ed600142efc10d06ae0d120d1c1a30322163c3bf83ad0f8a30cc26392d12c721514984886910d60d246a08b99100e1a34338833d25a6028c6bd888f16b5068e2c78bef0e3e177c444886b0d1a31148cf92d30e6a043c05186710b6a0ec40a9876b12be) (ReplayFast.packedGroup 6 0x140c36a813527e20f2415e944f0b9e22a48a88ae923462c222e7c59b07d2471c57943bd8b3612143b19035093e034c0e4859d0a9e2f741de838b029a49347f585cf069a2e4c4528b2d1b722da22e7c38b0b3a153c2d688070b9e301a1dec59b01a60724242876317ba0af481a849f10623fac1de88db069a2da48d18ad691b7432440388172c822ba2418c59b1fc22b7438c834d0dbe17521dec0d3039212143b19035093e16741d083bd021e20c48648807102e2b6c36f8c7c90630d3457287191b722c6456648078b3a153ca9843bd8b3a265c38083bc8eaf35bc23b463b98663e2a242d42901a50ef60ab859d0a9e1d5c16e863b0689056640594d081a705643b180d3077a121452386dba1d62862242c59b090a064438f963f2c8235dc41894210db62f7451b46dba06a127c2a78feb249a28c436d8a3d100e192c2a48a0d13fa264c8b144858b3640d424f854f14360af45ee8a131fd649345088b4714290ef60ac876301a60ef424288db06a25a5c48c8fe091b712141a8859d0a9e1f745dc448586a240d424f859d0a9e3fac92684852d2e54c46084485977e2f340688bb2877b0d4446d82bd090a0ef40a648db86a240d424f859d0a9e3fac15e90c9077a205c40c96410e2a2ed2469c37309fe043c4da41598396034c0ac475b875e0cf236bc67b224651920acc59d0a9e057c6cf40d383961d6c0ac80d30ec61b5c46988db11ba35ea469c54f0b3a0d443ee89a7134a35ea36bc59d0a9e1b5c51a8a0b11a30d343ee46d786a220841a886fb113616742a787dd21922ffc5c48815102e470408b8d770d1a1b5c60b48218b3a153c3ee8fe082b3034c3b19035093e166c15e8bdd029a1c640ac83bd11a623446bd43bd8df6166c1a883bf1a8a205c40c8c4510be3834355944c82b3166c0cc859d0a9e16b426f84a3268e281486485d510321b5436f871528164cdc5708b7f07b2056462e40d38a9e1d8c9268dcb01a6153c3b1924d1fd640d424f859d077a282c51d8a47145e0d3438a873c877b16742a79347057a034c3b1924d007a3fac0cc83510a9a0ef437d889b1706301408b8fe326ba223cb6c81450daa20821dec2bd173e0ef460840d38ec6034c48a89f6968f192c34c914324ad27de429854f249a00f47f581990b3a16b426f83a305a232a44fb8349234e1c1c3808c4c93ef0af481a849f0b3a153c1df881710320f5438a955d13ed245615e854f249a3fac81a849f0b3a0d441df8815102e20641ea8715222e55740638b4724d62d2a069c2bd0a9e1d8c9268feb206a127c06986db2dd6245236dc2bd0b3616742a7834d0dbe1b6c2ea88190e321c5451840d38b3a153c1a880d3077e205440c8d770e2a2e0492b8b849c5b0afca454dd5a8aa514c6e7c6b91f15372e01e83a3195235ea6e3d1c312951d6e0e580d7039616742d684df0eb637060cc8727222e026ca8c475b83960eac39381992d5616742a785ad0eb532a6b6183132b6126461b984ff0d1a31144c840d386a21b7c06981170ad631f46548893248136fe1d987249807424ca05430782ba300a182c305060e4182429c6e92a85173e065859b0316432440a88172bca214c34685cf0baa368e36a8bc686270c441894d1b90161942650d3251a36334c09c48218b3a153c26f85ad2a864cdc62e475ba22e03540678f27007a0eb40af87050e4e546466095ad2b7620846d182a505b60b745208ca10271177e0ab8705075e177c3ad43bd80ea0ef26ddc9970d9e1d5a6dcd55d271e0d6415f87070e0240840bc899686270c4c8304c7998f24a7a6d1c4df06e624341fd94bc9b3f0ebc38283472b264cdc367830d20651eee38287ba9af7445c06a80cf03320eb40af859d09be16b416896510dce1ba44ab47dd815e12fc2cc90c9102e20743468d7a8717166c0c583990fba1c6436a9061021e0e2a6bdc841241606826a7c12d28711f1e3e3884724d921de1ca964110ed352616891a69a83166c3468c452da2597a670c3ad19c133be1d68f6c99c3054c096817b299932d62d787072bc1329e588803d222e06642a98bfb287224346404ca1a64a4d24146497592ea5192250c4370941325e15e95848d2f0f141e386968e4b1c9486a4c93853e3c52645c349231931e682d9349043d317636983a112af255c626d00f1fba17fa619c5cb1ef530be3468c452b521cca250c4a124053096099890c9847015c014823d194d30761c389fc983720fca8b4c19898a42ea2edc3a701b6176c24b47778d1a31143bb930e980706641d38c02982757e47fe8ebf181a21ac087856b07923114acd8732981b02bc7e695f8981742b441f4c03ad5649da5fdc12d026649d22e7c4df0ad210d42e7858497bb02bc6269280978f15d40c495c2978b137cad59086977b07841544baf901e1a1a4c9c06f29d903ce4c980f297331bdcb0a47ef8daa1fba0fec13103fa0c8a5cbc0af18f20682163c381058e0e125c6c45901812e2e31f901096d30af45728b6f03160e543bf9547015e2e4c2658b8a8f3712cc07b86992c8a1e6a5a9c153245d1d061cc87409693266c2414b31aaee470237ac4cb0de92cae15f93da8f9f0e1c0f882370f9d22ce2ca88b2963302b465a93528933036c24c48b39166478c4d14b1783320e9c96b4b1181b65b3a586c2971dbd2c0e0ef821e95ab4b842784ab1a05a58ca521c53d2b11))) (q (ReplayFast.packedGroup 6 0x6ce325888082973e8c1f18dfa81a70214a76400d857a1214006814b0732062c4fe859503662d2483d873b1422034c8d18a1916da520415f94ed272a02143b1921302f21a82242c00d02960e640c589fd0b2a06cc5a482bd07420e6439d82bf0ec63c12208c7810fcd052e2b2814b001a10448758af0882315940a58a110efd052e0e48565001a052c1a88411289e1b6a0a5c0d3006a159400687090e761214b4b896502951c26a2780d3006a159450889510296282a2b2c5650aae003438c859b0df628440e4815710360d2442187090a7e1b74b5d87cd2326245c1cb83b5285a043c4568643030e2ce43d18859290201bc57484ed0f3a2b3a384c59b1422034c56f8aef133e50841cb899b116a1c245694843801a15940e487190b361bec50880d3108614fc36e87cd122e043ca278b39202d206e069918700691f3629f86dd15a915960068a1101a600d42b296bb072e1f344f4944f13d51f3600680d3006a1b7437d87190a7e166c48b96bb072e159439d87cd0ec6206c7f5944f219a284a40dd44f29511f3600680d3006a1b748c988a31aee1594b5d8397142227fc7939257140d1e76056840101f51dfea278ae2828f12aca7a40a990be2d72006c2bd015206b4914879d028e02a40c589fd0b2a273c5e6800d072a1dfc523941b015e155c065814d185a1d8c926479d828e02a44fe853f14221e74a8c86910d4e50a4a27841114162e4408c9157279e1eba3cec1471422513c5cf4147815219dc0a34711898a47f233bd4290e8d05c633d881b1041051e15e80a90e8e27f40b887110aae14fc0c586dd0f9a043c5088b6f036201bc0ab8677029a583c3b1924d098a051c5e04711857a27f436e80d3289e1d8c3778f971e460afc1c846778a7e1b743e6810f0b2a1ddc98788170f3a1ef43e183bf0fee22bc1a484ed118a061c2238cbe888354e41df41718dba1654ab89561167a228c0708ab0828f47f40b840a993fa051c0549429088219dc490814b13e119de15e81c90cee1c441a889c28e231c140af83b3142248f450546779432259400642ff85fe4632220c2bd0cee28445718711088227c2388c6771242003233bc2bd0392284406b8951001a282a2ead297099e4a643fd456d8dde0e347cb40a993fa051ca1481cb01520ec40af87050aca1b742ca8a110ada1c7c64585d48adb48f44ff40a98aca165450882bd01ae057c38288c717ba02a41a490b681531b742ca853f09de0efc2ea86f70dfa1be440b856b0e3a42ac3469003188a02a434884ed118a26c433b8862828f051c2b681c9163d15b60a389fd0b2a284436e876303922b9415e8bdd029a3fac584864b289e2bccaa4856d07261bdc370c157247913be8a58710828f27f44f98763028e273c523814b857a00320a3c59514221b742b28a0d057a2f740a68feb1462192c0af8147143655242b683930dee48f20a3c15f0aca1b742ca83a303320b4450a8817112643245cc8b5c801b0d4408c85950a7e44ec1df8519028e052c40b881922321a3480187b3218e1b840d084ef02d2101c0064a158d1a3114399856b0e2e558c60e838093e727cc2b28b1e94230d340698035219254d489b49fd81a600d23acc7050eb1271e1fc89c691031a643618881108a35dc53749f78b022cfa4a3d26127e1223e40c894686c350841cb8360847f08fc1c145178df610dc34c84a5111e4d1428b91b124ba56f442349bf894e58f24ddc041169d26de026911c814b16c405249b584a23a4a4d3c607181126961a488fc933b129caf349938e4e26ea4a6c03123ad24f630f8b44923318645a244ef8b2a13ba48ac033137d243630489b690ef154c612476f809a459a0d9c39923da21dc0c5914f11761dbc07081b283e74d2c0f941658a92059246ec56f2d31236e1ad95f291a30e9484148a5ab62489a44cc4c5133921de2cd91ea90630474b5b44ad895a4732410c59b1279201e2ce854f05260a2c04a94ea8fbb0d341a889e8858f16741ed83a127d616b44cb82c70e0252ec02b47c98d9e265a163c59d27e241844cb83d9250e1b3c163474187420e2a34fcd6f29d518161b9831f09fd173e429850d833216742d684df05a2057c1d18ca912ae1ca49164485ab02291a208c34d0c09056e2ce854f0b5a137c99b8ae10da6550c0cd815b12ad0e2e2ce85ad27e241841c583dd251e52b40cec19d087a42f21c5c59d0a9e418458e890d0e021b3ca2c41b182ae3f42069c38b090a1d8c81a849f01a607242ce854f02ae0af42e7818b0362140c09a83570daa4fc40c383c900de10744e0924d0a1a5bb48d18c05177e0b44208450d98221a7c6164171819605c20d8c0d3039212143b1838b0b9e40d42ce854f0362133c8e0850d2dda2e444688c168a1b2e7c1a688208363034c0e484850ec60e2c2e79035093e062c15e87c907321d041dd81b1021e206428693f120c2217c1e486d5253645441a68b828f932e7c608834d100d173e0ab9035093e16742a78b1f0b9e140c09a83570daa4fc40c383c9083a2704583924d22a21cf458a45cfa06a127c2ce854f15c60d343ee880712990ef62a48916871712143b19035093e034c0e4859d0a9e055c1de8503026a0d5c36a93f1030e0f24037841d1382493415e85cf071621dca278bc1176a1a7e065915102e11046325854922a210443e488350d3e226438645cf8b3a) (q (ReplayFast.packedGroup 6 0x58c3a3438b8aa61f24852415982b20174006852f001a2de45f9800d17ea1c6430586df0df60e4c4628bca858f137c34f415980ba00340ac8a01001a2dec0c582c725022dca163cb7b16fa155c3b1924d090e2dd20c7cbdd17450566006852f1252062c3b187470aae055c0c786fb26262fbc2ce82c7071a2eac0ac925f17ae47045f442c7801a062c9898bef0b3a0b1c5f0892b17d247046dc42c78b3a3fac6dc418f801a063c16394450ad90b1e0c5800d0b3a40d424f8921129e1efc5d1418f8b36063c01a81210f99063e0c5818f0b3a24e4163893e831f062c7f593eb0b3a0034305818f12720e4c0bd896b0715253e0c5800d0df61b7c0c78939259605ec1b98ba0858f16740c7817b132e17ec163493f801a2f3c36f8d5d261d24e60c785490692460a0c7c59b0c161b7c1c99193031e22b40878da092530034514876302ae155c0068bf70b3650745f8859d17ba2f8c7f58bd902b236e41c64921a7fa58fa2d3c6990b4d210e2cf827d04f62822408c89b0a320e2211fd00f047d1e1e08c8b968e7b13341f88b312cfa37ea28bc4a51a65017602e800d0a2e2fcc5bc922117e9145e0068517006a511408c89a310b6400c3c388931166490c5bd4517801a1cf428b8b7b0b361d8c81a8bdd16e6132c7f58b7501a22dc228bc1170e7a003437d834f24421d8c81a889b17ae13347f58be90a2e2f823bac70105ba469a39ec00d16fa2fdc253c6df022e31f444987b12485103e3258549098a1bec4a0873d07da06cc41980e5081d0e7606c89c6831b12fc0578de882b3137c2d683fd098a192c0ac863a80bb0034297884300ba06320c7c55302ae265c85287010d9e0d020c6c00d15fa28940068b7917520e345f987650dbe15b467082bf1e062cf407780e11f06387c06d932e80bb210c0068bf316f228945fa800d15fa3c9c5f39117018e06644c1897d12fe26041ae86df0c1650748c9839d17da228c4568811194e353c42287c10f462f7c64080af261e129ca85802b01ea06340c7805d0ee9210e421800d124227b40068ad915fe2b9c38488ad10b244dc57d859d0f82467c0879061163a1c0436796009243003449081c9144d24860e483ad001a283c0068a010e1222b442c9137144616743e0919f021e418458e87010d9e1d52421c3a1001a210c56c8aff16021c6437d86df118b464c4518d770e7e1a447164843801a07247938a27140228a451086df2326228c6bb92568eef1b948c9475d8d52123c154460b8dbe15962cd90da891b19e450f43d58e0e0d121dac5b319210d860b181d485ff057c1d8870505fd0c6e36a86dd0a0600d20a1c691109d03ce99f8896801b03cc00681d081e71594305836101e6163c3e2831b111221d440f80f30f4a163c3e28153075a0d6419e834511ae148c0838fdb1672031c06d9639069a2d945b384c302860ed4b65431b918e1d74421892881e7513cb6780c7111221d43d2886b0d1a054c18d83d509060adc1ac947101e50f5618d83a7072256c4444886b188a57f41ea8b11007a5b3c2468bfb11890c6e588803d074e054c0cc82bf06b25b0c462833d02f2041c10f804f06350d863058565001a0d843bb944f118e24844b148c782a60eb491e852314720d5cb618881118d248615b91a28eef0d840068777069a0adc8d18b6b16225b3c5c780c70f351dde1b082470e7600341ac877686c30eb40a9800d06c20d5c44096c3247a1d7429189391472231e46389208ebb0eb41ab96c32902034ca69887c86c30eb4006875d06920d34b61833d058224fc5b581910e420d8249fc00d129e5b3c4628b9b021e2fec2cd87cd17291d7637d800d21e21d745b592311786338459c8bb10a92460c5e4475d875a054c006819916225b3c01e8359118a0cf4b61817905b62fec18d804f0eba089415f8643165243845ab488182560b4c0ca460b8aca182c4409429111221d43d2881f10d61a342c7815319560adcab195670962130c1df818907260d240e380c701b603cc2ac8c069103182c2b29429001a27344e5815311020eb41ab88c7247a0cf429182d314722486aff8226918f0d5c1d68153026204ac5a99275044e14c40bc9436910300340568b9d2c4a30c41a689cb186a25d44408ca702991ff60cc831a8eef0e443b28f488c1715943bb800d0c160eb446387fd111221ac3468153247a1c1c49085e7127e520406986509243054c1d6923d0a4628e41ab833d05a65b0c2c7887d166a120caca88b11902368c5ad48c7801a1d943fe83ad071a0d647a48a3f069a3c0c15f8b2c8ffb50a4a2796cf162200f41d6888910d6400c34683592d8623140878bfb1ffa44fc0d187fd226e2e7a462c3ad06b25b0c9c78523162200f40cc81532872061c03f8c808eef1594a1485650eee00345af89cb139a220443ec357075a054c43e4881801a2e741a68765071a586a3bbc00d28522d7caae96cf018e2c4401e800d13962e746158c350b36507436f8c31194e2fec0a68777086e211c8d28b39181d210e4448875103e21ac3468153098e32aa079c0ad01e6068240dc0c10b424d5a3f3c5a10a051e760f888aa8f03168485493390e0236ea3bfc4c50e291c262cd91008db712fcafd46a1a152419a322c71926a5142634c86448917205440b8819108a311442f953d0916142428a90c48acb00340ea44858b2a166406443e38956) (ReplayFast.packedGroup 6 0x1f4482f892f04ca3b7c98c8f952cfe3ae2415c82b147a047a415cf031b3a20ac02580bd01221f6a415cd9d1f223c0c746825711be1f64415811f0b6a03041458095017a01347bc89151f061abc7ca93190fb7039470f465b9f061ac47ca44539d1a3c0c34585b5093e19c4051824704e63b7c4fe8f952632136c70f83fd083a023c7bc92eb0fb6247c3e885892546417c4358233107a196c22949fdaa7e27f2523c6b51f29286e0728a1a84633a347818617148e091c1184a478ede3de430a85b5273a1f4449780e51c3e4c647ca93d31d7128f67c88f030b6a28f451fc6bb1f0528f67818f9109b610946e74a3b8d6e3e0a51bc6bd1f1527464e887de946b4f4470f44bd897a02d2518cd9d023e16d45188f8308363e2c06f8e1f140f4c645034a3181da3672506c3fd0896183412c80ef104e03847c1808d1c3e283476f4a198c1a047c2da88270d56022c50c47eb9f2a1fac76f4a2f81c2286e3598a199c3e4c647ca4a158cb24e840f54a13a632387c75c8a1190fe1f440f548278072209c1e64a0d884a0a94504cf8b140f1aac7ca498192fa047c2da89811f1625343e8905f01be387c98c82971f2a4f2476f4981823e16d430b939f13023b7a4f8c795164a4e724c0c0df09ae387c247898093df3a34226825b123d27ae20083cc939737cc781811f0b6a03bc26d8f82937727c46f9499f853e387a4bec08d011627aa4a7c5b509b61a260768f82847b1a14b5f89ee84631a243318d06823f047c4e58f03057a2a7208fc11f133d08be82981ea823f272c781894f1f06091c118811f06ba25f420e84251ef226ec6f98041017a022411e8edf045e1fb45928dd5050a270a4ddc23113963c0c4a78f8312fa133401e811f1a5a34bc05180e1296e387c2e08063046e0a3c1448623008a015c843497d93963c0c1188a071be626ec4a482bd12f9281e4e58f03129e3e0c118811f0146038470f8c731f2a08dc14489ff842a27f63598f8a8463272c7818d9d046203044f9c0eb1be508c66ce89f31be608c41fe824713963c0c08f8d2d1a5e253c0728f831c3e13342e08091269e02f47bc8237001e012402580dd1ca23a341458199101e1a143ed861f286108c64e58f0313ea091c08f835d01ca387c048934f18e602f47bc8f9500963a340f587d120be08dc1188ede93eb253c7c149f39b3a272c4f8c0eb1e0527ae5868e1e8897112c2268f83083a3de24e7c1eb1ef126067ca8c6b1d711fae1528e1e832f3e4476f8657048e086c1068f8b05223ae471d862f2102387a05fc247017d047e3f5811f13963c0c15e89cf075a057c6968d2f152e12fc7c185c70b82065c0dd80db130227348d990111f29065e70f81c701ca03840cb8d9d262e37ca4e7c7bb000a267c4c08573021a1554a2485cc939b577c55049cb857e267a4d1d66f1f15047e54787eb13462a740ea811f15920e5c67749a389ae3e0c25f89a2938f561455f494f81de03a4078894e938707ac746439bab8a2a141cd8aa092ab032c54c47eb8fd6293c4aa899e8fd7072ca1487ea93631b7454d4955857a0afc78147eb933e091c3f595c51eda255461d49a389ae30542598f82933f1a2c33e8f9093371b74a37498197f213547c1497d952e2a7c54d8a950cf20f2c7c895151ef11fae5278a97153e2a143f58aa092eb165c706496ba7d22c3a4b2c96317ed25467f0895115d60e5c57b496387360e645d54955852a0a7414d8edf1f2a387c75c93e30ba125461cc839b1745253e70f8c3f1be519f64a784830cfa2ad24a7c67b13e924fe2f285f30d0d19ae335872c8aa31bec38c8550927300342cc859b17c124ae15d81b28ad74c7423c84750af24d7a0d4c59521f6216c3fb87c3115206a42b592c68fd71fac9864929a4fa22a23bbc00d187a2bda09ccba70dba2eaa092c1392ad252ca059cddd1cf2093c765405d8eee1d8c0b880b300ba00345bc8163048e003409280ad1ca237cc08c80c116ee167c494477780ba02cc0b181710ec6045c7288125848e049491980ad1be5182e06d8b74831356ac5d74171a0ba0172059c05d048e05c40608189001a2f7c05983910ece37ca1cfc79b17cd05c60c481d102e206240068bf316f201743058bed02421ddc45687c1073d182e0c4800d144a01740b8892b001a02b443b855302a616cc123839117e62de46f9881b250a160c0e383930c1524ae0c487649253153c65047418c96245a0c4c17100ba1d040c449219d0e0b9c79848c5820e06aa3a0c24707221d0406080ad0ec637ca3a0c247072200343b189550e82155c90282470722371c43b8e8d015a37cc23580bb1f220254b4d47ff9aba20823a0c18b001a233450088cb144e1bec36f859b0e324b2c8c98a0f115a1f0442c913714460694acf810f0e82287a3e6cded0d3f19ec33e8be0831305c402e869f031200340e48ad915fe507457d47c99d1237bc1278eda8313091c0e480ad001a2b642ce839115fe166c38c860b0dbe2cf4399839315ce22b43e081a1034e043c0c4838b132e418436683808d3f00345008a270b361c6430586df0e660e4c45687c110b244dc511859d001a289c2cd8247072202b4ab187ff03420624507810f20c24a9458e417180ba05c434f47bf8cfe37fa0b8c00d16fa2fdc36f81708d3f1a7c0068bf48d3f0034514800d03922c020acc00d0a5d017602e81590adb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8346ce844508e2065e1078f791f164fd475c8c1f104502d6746813f016a001c08f84450cb636740cb8edf0d1237cc01b824f04661e545928d5b0c12086c7c546899d723a3414f8e1f04363e2c31787972caa40ba32dc0b5000e196c7c180e7133d196e746813f023e1114231846b1ef237cc30a81971dbe093c4f88232827f047c00380b51f2204fc7c584251be63ae43178eb9053e387c14c8edf0baf195c1299080884b109474685d7041a36722ebceb9147611142328a631ef1109675c862f05323b7c12886572102267a09fc007016a04fc75c4197800e0a6405a413f9f22083c74682991dbe094414f8e1f10fe1f4446f819682274e743e8892f24c502d6003811f088a3e5405a8113041a367409f8f8b1d72196c6f98a631ef207362318688827f001c1078113816a3e54003811f1d1a07342128f8b0226387c14b879282273a342128f8b1d7218240eb80b51f2a001c08f844500be4f1c3ef88250f2e37cc4be80370bae4f6407182e51f06118c7bc83c1128a219427380fd02263944021813e8f2f1824222846b08e23e0c7bc803f13d51e4e76f824f1be6196e23589808baf037c6ce4425839a3a3405a8f95000e047c2228eb9084a3b7c1278df308d611c47c18f79032e114e30a803f00b6100cb2b93b8884b02d4746842512b5073674684531f16175c0e68ede8bbb08cc982939a839b02d47ca8659000e047c22281cd08d6196a2ebce8d08a63e2c30480b51f2a001c08f82971c3e3ae49e387df0fa607ac9cd8f7908e237ca229ce8d016a001c08f84530bad07366f9897d0399175e76f8f950436367475c8c6b27a637cc3ef84710fa6273a229c0070436001c14b8e1f1b3a114c06f8df288a7001c05a82971c3e047c23580e71f05109605a8f95000e047c222824704fe099c6f98edf12fa19640e6d069046502d67ca80071f2202d421281cd1dbe0944746820f08a512f68d48f4888a728247c841cd9f22114c10a81cc88a73e44746825b2d0a37ca212cf951f22001c212820f039910966ce8f951f223a3475c81cd1f2a3e4405a82511dbe096c6f980310c1e091c00384251c3e112e9ec809504323d2417992331ca1109614b8006816b3e547c880b5039908ce01b87ac816b001c10780071f2202d40cbc21b1b3902d6746860f1f2a590c75c40079e06001c7c18a37016a08540cb40b5800e3e0c7818a371d1a109405a82330893091c4d642339e06047c21280b5000e3e0c1198637088a11c47bc891f07fa538a119c0ef1be502d60038f83148e3c0a003c4251e06047c2358df3016a33dc00384491f2902d6212811f08d637cc2318f79007211142258edf011a02d43ca879320fa417c11985d70efa3ae2225c0071f2a109408f846b1be63c0c224c2a51be9001e003819713fe3c0a003c425023e11ac2318f792706112c0038f95084a047c23593831be6118c7bc80391e06111407080b51c3e02342244007884a047c23593831be6118c7bc8039088a270c3e887d9125e1e5c05a800727723ae2212cf031f2210946e74449854a3b7a212c197042a3e447818a3f1f223a342128df3006e3c0c12b85dd0fa2417c89680e10d5e1faa212c11f08ca08c67bc8e8d007e3e4478182571d7217743e8892f20be1abc7ca82311dbe4f7c00393c084630a949e28e1e832f065c7818d9d0462047c23589f2832f3674781819713e507363558f8a832f3e447818a3f1f223c0c6e7811f1e061abc7ca84651ef211a431b81970c3a3674019860d03be3c0c08f84451a5a34bc0728e1f091e3ae402d842507fa3fac1e688130f2201dc0b181cd038206ec3338c52884b065c31b901e832f3674781811f032e27cc781846b046303c47c141979f223a3478182571b3a00c42ee87d1125e498c75c411f846210941068425032e52646f98e8d08a63e0c08f824f1dbe0a5c0718e1e823f11242298f83023e12ec533444988a63e0c41583fd1d1a065c1188425293237cc01b897d023e091c25e8795164a11247bc938b1f1618249cd44498c2a112441344539d1a065c3458231023e16d4212819709b610747bc94991be625f412382671dbe284c50a8f94884b3c0c2298f8b084a1af47c14425884a065ca538df308a63e2c781811f0b6a28ba229c425042a08c2225c795164a270a212c44b1e0608c40cb811f0b6a114c6f989bb084a28bc7c549bb823e08c40cb84531395253e0c081d48463065c11894a3129d26063588f82929f36744a78f83130203b46f94981846252640cb494f9b3a3a341188197293237cc4c0824f1dbe0a5c4f742319b3a3c0c4f98231294e065a415c11f1056130408f482b89762a8a118cd9d1e0627cc7818d9d032e047c4fa8f030b6a08c450d8f8a832f065c225cf83098e047a0cbc82b129e065c1068e8c832f047c2da894f2a7e3e2c0cb8df31f22096c4dd83fd0896107450c8f78929f065c6f98d9d129e27be06f8e1e929f3e444a78f8b023e16d450349bb8b6a136a4a7c94f041e20aa4a7c1971be6367408f894f032e37cc7c883fd146227bc7bc482b9e0627d44158d9d1e06065c6f98f91023e16d44dd829327323de450684da937720ac6ce81971be63e447818259023e16d4533844b09b520ae4dd819790563e4408f80c104ca065c06082771d1a099476f82470b6a36742638f8311be1f4482f8a350182091c13b8e8d11be) (ReplayFast.packedGroup 6 0x2a9c369848b00e22ae208dd5190d220af4222800d09ce1b7437786d30236275c1a683bf1032122c42f89e10e1e01c4ac6411b8dba14fc2c982bd001a0d4486487e909de205c08e811b0a321bf437c9003188a23a41c484ed159e1cc4306871c96af055cac94b4f90661ecc17d4b4b85fe1d8a56ac0a50622026e3b1809b2852281600687470fba294c165d0c9102e311400684bf28ba516c59682ca81370e340cc8763039204341c885ad2a32445c2e585c30136137c50282bd15a928160068a050192277ca9b8a7895ab19e425f8d3b04fa338a188c7630e0a0bfc5a58ad50aae0c425a5c2ff1693058c0e5431182ae06c41d7831127cd1b966228b2d0dc92d1e00683ef03923c9c4f04b45801a07244ef4b35801a2adc53c834b2192205488b8f27018e2c1c55746e5801a25d4a2d8a830dca2b12596c67921690d9e32584b706cd113ea33957086eb10dc8cc844e813f0dd404f4b298326551a39cc69909661ce24bac67912e91cb62f585ed0e592c8614e833c8e2b217c32584c50e2a33e43874b1589664762052d57901492c1e2599664814b2c1c0e580a516292c7e5498a8715161bec6c349bd801a3f848788a88814b1d8c58c800d156a0d442d685cb0b92170c05282bd097e0efc40c88330f660bec5558431137a338c6e04b198ec65a8c1c64b15801a27921f1c00d13ce27744f082b907c52c3e1d6923c961b2ab4584d0f1150d2c1e58387632d46072a17dc35105f52c1e00689e506a21d8c2cf810d071a2a040e58199057a0efc40c885f0f662c1c56184df1a562af4259854f001a27941a883bf102a21140cc83ab021a057c88b83d9018e320a583c6e3160d0bee3258075098a0bea583c11d2db12bcea76838e8e8b1bec02e8a7513b61d1454b4aef826a06c219fc05d14ea2a6c19f85a90692043c8c84aeb821e06c2574c7190df651ac8624969801a278c63089d88e8b1b7c4b4859725bd17be2cb80c8877317bc53542af801a296c5408399069a0ee440a9451055e1d123bac77523750f660068a811212241c1a8854d0b5a0efc27788190daa1b8c3d986d315862c7426f93372816043c4ab83d902d201d4555433f8e32437419f8ace95cb0e44431d44f071d1c7638e886295bb0d440068acb15ba296a570c0e901de355256fc0ed1b5d2b760a494fc95b72a5c6108a9495af02b408c81a895ab00343a389d295a700d454d4acf8b264b1a566c6dd11652ac62c986dd0a7e449a3edc593022714fc2a840078fb63674003800d02262ac470f8acf159a3e0cb1d80ed085a37cc238934e959b2b343ed4acf9b3a1f6c5588e1f000e00340898219159a3e0cb1d80ed1be607540e881bf04fe02449199006959b044c003800d147e37cc05694ee95632ac408947db9e06367408987db01d603c46f98f8308d6074406d84d68fb73c0c3ed8d9c9563039c06f8f831be628fe235949893e327c451f4a3d9c12093c7024a3b947a35624d3c033134d240e51d8902948f0bcc79f4a3f9ef6364c2038f6e947b35e41278d6c943737146f58d5914c6379a4beced7049e3a1243fc97d10fe286a51dc00d12fd25f64be8db09437382c0718ef892fb37440748de890ff03bc0708e14824f049c66d44899b6a379c2758df0889714ac0c34425801231b462b42319d0a37ac1278ed6823f39fc768824f1bc902ee365947c8033047c4be8d7c801f003c00c80ba82273e440898f8b091208c46f98113000e00347c8844b084a3b7a225cf8b1f221aac14c8f94884b094ca7742318226001c0068f91046208340208f5b1d1a3b7c12894ee84633e2c11882770d563e5421280c0846336747c58eb91d1a1aac35b8f951f060a6421293191dbe21fc70f4113800e00347c881131e0608c46f982590a5e0a4c10a80eb1b3908c60898f031d723e4435786bb1f2a3e0c31b876f1ef21834118821504263674810805b00660ff40728a1a84631dbc1184113800e00347c8820f1d1a044c6f9825b29dd044e75c844b161a3ae47c8820f1d1a183c10d8d9d04a2044a225c20f1d1a086c6ce80311f22183c70f887f1dbe0a64132844b1f2921fe128887e946f38641268e08946b0f4c8154a31812a09ac960497d92fa3be2517ced526f237a246fc3fd09b521fe43f87d111bd286e70f848f09ae111450cc3cd142b4efc4114a13848e02ea0b6c16d140128360a981c688bb11745904a099af2365c1298d58940f41b468149ff9d963d0c1288e7893fb0bd47c049f5898a2ff24f9ce8904a23b6a4f8c9f11ee210246c849f18802100c6ca49cb93963e124f7cd6d1b2e09446bc49eb93d639cc1748e2893d70b9c1798e38933f267c7be49cf9c3236c412d8e049303260475949cb9d0a094476b49c39c0a094470449bb9efa3a0c12d8de8935b3a041288ed2933f3b541288e82930339841288ea092fb039c705495b93ce01d4556491f830605dc29b482b8b42202a413c4c90ca11fae0ae81c68f5b59541e8411f823e364c0748d6086ef1b341bb866a8f2f05841a147958dea1484926465b81ba196c8484127824e315a3c9ceb71d5a13ac7174689a4e6106c81a465b80d20372316cd271a2a13ac6424233a0be59fa0e6c2571f09065e31686311d6104fe1fe83e4823f03c40728e14816b059cb394007800e04fc05a820d1b3a047c1198df3039a047c2228007016a08340cb8d9c8467)) (q (ReplayFast.packedGroup 6 0x172cb3c809e8e0709bc1c3852f0cf61d8cabc80a50b3e1c0c09b80350a9e416c3029095010e019403390150ea2486c0e541378dba04da381c26f0ec61dd4abc80d713d90e268e981ec84df1d8c3ba826f05fe0e2237fc59b091509be1c787630eea55e4052859f0fd22b3401a854f20b618144298087003a007c0328067202a1d243a787030dfe4dcc520843b2c52172c137847a8fd31d8c17f89ec8eff5bb455e4739857a1ce23bbc4ab23f91dd60d6957903951ce600689c715151cd600681630e6a072452e47358e6a2d1c5a24735801a294c1f78a548dcb12fc3724733801a29ecb768a82882b105448f41b394ba29540d98a508db7192c262892886cf00340648aa7057a0d9a0c7c00d0b36063a333c00d11f1175657d800d14ad15760068a4c892b2bd40068a50891b152488943df9172221c39c43b58d4e53e424a438b945228745108a2b12550c468a8888482235a8c3b140a5822202946458762814b0c44052838b14ea04443b1834f2852276a1c5c3110b6a05c41c6942703950bf60c58ae684c737e46d480eb1e2507ce2c98acf03e622b43218859201a10b20f9c99b159d06a62f19326834b12345134145828a2fda0c4c4df031105164b18afe8223029408881452af21d8c1c68a9f14ea276ca9b8a9b09be170c08685ad039606642c28dc111e623d40f9415b894e2b620a2c1110b6a05c41c6810d014a16b40a2815b16f6261c4c28a27022e172c2e181cb0332069426f82db1b810696a2286ef006a04f472a962501da35aa0adc3a52a321c1408685c90b86072c0d092f50332057c88b84df268e0ed4067815a8343511401a88b3283a28020a2c359028906766228ace828b04442da8171071a043405285ad028a06745bd8a27022e172c2e485c3039617545eb81a503420bec3ba84fe834b5114377813d1c85067608685cb039606642cd8bdd033a129c36f941d143e00d426f8d2b144212cc7ab928f034a043c9f88373146a477c50e41a59eae362c7208c7d09fa224c7a787350e1e101c50e419d8b362f745b98a01159a175401a866716e226444494145822216d40b8838d021a02942d68557039205145bd8987130a2bfc0c59313006a16742e581a110ee098c0ce94ad251e043c9f8818707ba06a20d0c2c70db62f820cec59d0316155c0ce87bd109206940d0855d0146098c17e8d6501da390217ec877130a261c09684fd08ee10f421c90e317d22f5c2598b3684c7137c2ab85ad20c213fcaa1817317ae534426291de833b167442f877f0e6a2f5a0a2c0a5022216d40b8838d0722172c2e1814507220e3413d83df27d609d42cd85b502e207242ab85ad17ba098c087906127e20e2c0c394db295a4a3c312815502a206745b98e2b098a12cc5e78bdb07b6308c14d8ff084c7166c5ee826304f609d413e82fd15ee210c57c84b31cf61ccc7aa42fd8b362f740c581a50f7a1f0c400885f0efe22bc33386df05fa1c3c39886b70e67377c4da8ecc8ccf2dcc39a8b7087bf51143778d8d1eae03b46f041458cce4fac2cd81c90aae16b45ee8733021e41849f8838b030e1b54a6d94ad251e18940a2815502a20674a558ef10c864a4438783db1122308c816839316862bda0cec3df03391cce2cd8bdd0eee1ef445481a5227e062c39986df15b11dde400885f0efe1fa439a877716e51fa65b887778dbe0bf438781e522d51cd627f957b05f5199ea2286ef1dea36340788f56835305540a8819d833a00a2088c0a5022206a454f431d89662a620d4c35503520c143b186670a9e2bba0d4c1a9022202943b19505175506a601a81110b9617240c885950a7e02943b181a9144e04642ea81a517ae1ef43fb951d218d06a6aac81b0826f501409b411186aa17242e58763014a04440d48a9b136214fc2c98863070e2a146d288ad1152216442f84ed0e1e0f24321864b085a2a520d4c30515de199a088c5c30b92172c3b180a5022206a401a83050cce06a4577803483532b34431827b04fa0e1c36e853f0b362f740d48a0f143e471c97184788353166c5ee827b04fa0e1c36e853f03921ddc5d18ae7108611e423d818b174a0f2421a84b309da579442841118b8617242e58763014a04441c381a9063a00d2333d20d03950c762cd8bdd063a1fa43339061021e1cd23f4ca0f174617543028ba08e6b166c5ee871f233e1ef43e188af0e6a19c4778864325b21dfc9c8431d8b362f740e48503026a1b5418e8187028a45ac4a9870f17462b9c44888930c0a062c816868d174206bc0d384c501c23bba3bbcaeb232d06a63b185c903521c7617f81ca835306c436e810f063e06a477a80eb1b1904462d6852f071e1c9c38e881b02211c7601a86dd0a5e19ec15d8ef3294a3bd2333c6d5063a45ac4a945d5898a01d46c5448b97ba287a1c4c77715cd0c46a278af2814b1d8c052922885f7133caa842db8b0a07ce21e815b89be06642cf85ad0e0a546488b815f0b92405433390412b5a0b6c16e85d4814b029456a8311071a0e443b182bd075604340cc96ab0b3e4aac0e4800d176e546488b85c90d22031c08d815b13ae278c1a684df077e34ac24589e082b7546488b81c907561c140af80c7176e04340cc96ab0b3e4aac2d683512192206442f88330f660bec03884df02b640542c286d500d610f4ad6870f053e190c0f94071aa321a4400686ef14fa) (q (ReplayFast.packedGroup 6 0x20dc0b243138b2e2f7454a4311871a02a40388bab153e2f5c0578191114201d425c930f15a61ef42a7859d15e620cc3d990d72daa059418f8e0083e706dc0c7809b206a133461e83ef1531063e0c78a84836f1bec5d58a9f03221c8498787b91aee481c39f839302be246c34c84ee8367051c1c6809f01522a5c5f08ba3159a2b4cb1f8313060a35dc83a83a4813f051c04f800d13ce2764a1088b5188a02a44ef897513c9027e054814706a226f4038838d071e0f6404f9035093e2cb4a91409f87b200342a683510e062b1454986dd013e1c7c037895b289207ca0a3c147015206cc50f89db0b322f7451341b3828e02a42da81b3036e1d140b88aa0836f06cc0a380a9036e2f8c2b38aa0836f02a41c380c1028e14bc0d98071036e19fc12a41b78e3202a42978a97159a02b45698d4106260c1445a907523d906ce0a385b5036605c454f41b3828e02a40388387153e2f8429780c1015e1a2c34f8dfe828f003405481b3289e051c50282cb166a277a0d9c1b3001a06da12ac68b29fd06de55e89e51e4e2b720d9c0a9289e0af40068147077e20546bb81b30596495c55b41b3896600344f28acb07722b720a3c00d2b9503de15e8b1520e502a612a81470b6a05c40a380711fd6167c05481c90aae49340d985cd093e003407b852f070e06dc18d831117d658bc2b24311801a53942cd818b062215243258487175a245c8e3851923f2228a0dbc1b717ed0c465ec848717ad03de00680f717d62fa418d87fe81ef003406580f70f362fda0d9c00d092a2be4580840f0e3212b20c9c1931509051e0a380710152167c2ab85cd093e07245278feb152a493454c89550366177c55041b387da596c54f4147828e167c03880a90aae173424f924d03923fac1c690f503661ccc1a690c9102a20646bb83110a221c5455643119aee21145558abd14de2b2a0a3c14704ab01c42ef80a8828f167c03880a90aae173424f924d03923fac0d98255026a4fc483083c90daa051c1c3839b06222a4c5948abe86235bb439c41478366152c5658abf155a29c433d82bd0622051a2a5c399057a5ae43bf42558366513c12a8ac52dda2ae212ac39b0a422b2c54982550dba51a2290c3992d761dfa0d9c2bd0365026e5698acd013513be55e800d17d112b657f800d14b5122e1d78724871701d42a58351071503de410914d01ed0f8e0af8b0e82b70d3c34c815a87735bacb32411b801a2c32054c1cb02360e3417f80a887171314864889b0c962e1c40c411b815201c487a40a980e20ee408d80711fd60e2c1c680a915422fdc5148bd917d62b343258ad3095a0c4c1829235160102a61c5838f071a046c0388feb07c653940388feb0df6122c0548ad310a6072c2a784df0b5a057ca6894808153166c9638acd115202a450e438b807a046c0388feb0b6a0e2c5508bf714522f645f58acd0c96017456984ad10a61434580438b823601c47f583e3007a01c47f585b507162b4c0e5848b0b9e0172245ca9513b6034454c438b8e3216a42c992c7114635dc90f89cd00ba04641c3838b0a5d0f8e5138be901a22f5a04dc09b13b5046e038811b07734934290869b0395046e00680711fd60ee424f83e30236122c1a890eb13b1122e00690f1163d0f8e0068aad13ce2afc2bf8351135220e208dc0711fd600342a8811b0e3200340388feb07c6277420789e087c701c437d81cb1fd60f8c1a8854d001a226c15e8a770dbe13ba1f1c03d0b9d046e0388feb001a154437d811b070e003424583e313a9122e00685ee877301c47f5800d0aa2481481a81cb0a460ee438e870309151c76006806f0e06279c562809f15251c0e38c800d12d25a7c651839715190ee600687030772122a381c00d0aa201bc1dc8aad13ce2b1455f8777111d0ee600685510772046e00686fb023617be651835111362a9a2a8cacb155627940688abc89172ab44f38a17157d0f660068a9115965a5c4f243b986aa35221d2cbe324122e8a0dbcbab17ae2fa44b287210326032c34c89410a3206da16dc5930bdd09be45687a301f509562b085931636551c61341a18e760e641cb896b15da0fbc578406780ca019c80a415b8a9a1bec41886e31959046e00689e313ae0d3455840a5801a0ee42ea409f8a9a0d44ab88f0b115a146490b409b8a9a2a8454d859324921542038c763013e00343ba9579014a01bc0ad835103420e341d2807114b6057c0cc82bd219217242e1881907b21ecc12a40718ec606841c683a50e0a027c0ad95790396057c88b95c10b961724063809b25ea09bc1a890c9023620645a7807083431d8cabc871c82b71d8c04f800d0eea55e446088c313ca274c0ad80d7222e172c2e480c70136046c13789e282b7027cabc800d0eea2c644e9409f813e2a7c04f87752af202942da815b02e22bfc1c68a2716f60d3c08b8985130e01bc9328169015e1ec45f0900304de44dc5f7415b9696027c3ba8afe813f1dd4abc80a500de16b43b1809f11e623d44ed8a4f02b629d41c6834f0b861f8456984df04de37020adc09f0eea0444527409f8eea55e404f838d0b361d8c16d81a10a9e1674251934702b609bc2538bdd16e50b6e3b1859b119a232c4f681a1091609be26f8199021a16b42cf82da813f1d8cabc85ad04de0e1c297867b0e061a2c05680c118be1bfc09b80350b3a0c140e581991326) (ReplayFast.packedGroup 6 0xe460389454871f036c01e9274870f1cac8b7416d8ab205b21b5c39906d50d9e3358584863f24140068982862729740068b0085ff0034549419d833a21aa089cdcd04b639aa069c07101a60c7c17f807101a6044c0f9cbf5001a2b22089c113055d046e57e800d14b1044e0db80d300e2044c0f98247071e5b3c58880c70626003408d8aba822706dc069835d071e43ac0388a9d187a2f7c08986430c96584c5ea41138df6166c38c807102262fb42d0860506360ef45ea4313873e2a7215cc575221507ce0388391001a14bc1c38ba882370f7c92b40d385fe046c182831303e6046c2568367001a0e640698a91070e120c15c83bb06d72054285902d1aee15842af93fa81a700341ae89c9071e13040698aaa86cf2a7c2c7917303162eac1c38483111221ac346956286270c4c0f9c2ff023607cc182cbf7001a2b2a0f9c1b703e6046c2a28305001a2a44b678b11018e13bcb068b0710d10c165d58a9f070e5b3c5888483018e1e6c27742cb97565b3c58880c7059507ce08d81f30d2a2a7a165cbef12622fa20f9c35d001a0e3c4c3898510fa06da08dc11b059606dc0f9800d0e32430486c83991192513c4638a4c83e70b2c0db811b0e3216340f990d90cf619e42978387077204e41d28ba28597046c1ec81b706ba046c38c858d05fe227c1828545218243643bc82cb12a10c1638c858d0a8a430496890d90ef20e4c43486d51aee495c18286dd02ae0c6c01a85750b42071c06d8bda836f01c40ea411b85fe06dc006811b15260e1c538867b057200342c69419155a00341b389e70a8a54ec4358c450e621b74a0b8ac486cf15141a883e882371c7c00685450ef23f8408d89e721b21b5436e87e71589046e00685450ef23f841ae8351290a1b7456286050b4246e408d41b785fe06dc17f8367154215143bc8be31162565418d85a117e10d9e5508a290a8a0d9c6b188b10ef20dac4368be310661ecc30285a116822f621f4c8712a750f662c687c487730e1c542436b8c6a54ea19fc54506d61b5419f8138836f2a845d68387036e14ba1d2c5a106350e460388a8f070e29b21bac53b27ad0dae2c687b486cf151c6b1886b0d1a1de41b381a2831f122c0c7803c86cf06444c6433f826a154c9a190a9079230345d1416580ea059218fcbf3001a2b1a17fc2ff28520c4e03881ce86230adc944430593621f9c54b42cb8daa1f9c46742af80e2074212ac071018906de2cd81b683e757d4aaa41dd8cba213a0d9c4c500ea217c41987b3036506de444886b0d1a31142d541b382ca22620d0c3b30d4e036c8f7409b8b2e0dd2038c09b00e20e320c7c6a729d105b61ab8157026202040c3409b813648a417f809a80e301c487a809a828f1c7c0a3414d90ae15a42284147832220b205ac3a1070900be01780b481ef34dc6a6844d18c9030605887be8153139c006811902d9027e1ec8a9e8137027c04d8aa10152051c5f140a582f2435a04dc09f00e202a4052903501361bec2da805d152e2a7c53a87190b2e1b7c1f488a31aee487c0608a950a921d02060c4cd1399026e04d8071014a40d42ce8557015204d49f88c39297e155c0d840a58152026c04f80a50182513c07b8485029a2f74054848517562f5c7d484b903922bfca418841117503062da944500ba2a5c54f8a9b0b224b8456d40a58152026c04f80c1014a03dc0a6848517ba2eac0db819114662bfa0a6cba317c203245aa81c912a103de54b8a85153e2a6c2c889b107d2072445193fd149d030604f809b0aae16d40b88a9f010a0cfa052d1090135027e038809b001a027c0e480a514ba02a40a690350aae03040c780a5001a02a40a68acb15060d3416540c1801a2b2c24f84cd157e2cb428780f7102e2a4c1c990c911c60d3454140a58136027c2ab80a9014a03041c6818f826a27040d840c1814a072405480c1031e06842cb81b30a221b9445a41b3801a2944525854915d106860068aa314a629e42a491ac831f0e1c43140c1839200340548ab501820e4415f82ae81830d74273807102c602a41728387060a04d40608483298202c40158ddb03ba36da052c6fb00e207242ce90350152133412a80a50b2e063c1c681a10fde140a0c7c0a501521cd41cc82bd2d710296006877f0959027e0c7809f015205340068aad158a563c565409f831e003404d80a9013e02940d981f315860d9c54641f3801a07cc55584ad152212e420541b38392026a052c0a9013601c404f818f001a0724052853f0b2206cc1c383112b1e2ba453b43119556578c54040a5801a2b0c55380a50b2e15241c38ae914f9063e006809b031e2b1456586dd01520534a2d88ad10b2554c59c4255801a294cb768aae831f003404d80a9013e063c12a8ac3151a5084a9088b484ab026c00681c903e62a4464b8a5a83e7164400686dd27ee508c526418f801a026c0c78ac3039202942ea8387073251b453e418f8152026c038809f057a12fc0e4818f1662133464992b2831f00340c7852107de12b20d9c00d018206cc33e82548367003424195651491063e00684ef2aca295204fc00d156a032416d86dd28460724529409b813e026c4ed8a2701521bfa04dc1cb013e06cc04d8aa1028f159c5fb409b8df606cc0a3838f071a027c054807103e60c44a72809b206a167424f818f062601d42cb854d0c964c3448b88ad06d6)))) (q (q (ReplayFast.packedGroup 6 0xb2a183c6ff059e0c1a1bad6bb0dc90c1e1838a7107320c1c53882bd06ea12fc2628a671fd629921bac2cb06ea132c3ca8f99053a3c521bac68b0cfa517c7cd829d052a0a6c7608fc51dce1a4c712430785961a9c3ca870285970dd4241852f0596292437285930dba1d1ca11863485970b2c538837503922754297848319461b92165c3b306ea07244ea852f090601c453488e711ca15ac37286dd06a2159c52f858b14ca155425982bd0d42172c2e18715089a1ba438e82cb089e2982165c3b30e4e5b0463b896705960c1c80d92390ff51c7653484b306ea01c47c046e994d212cc1ba86e509061b742b58071294a3e02226c57d089a1b9e49e8d3e8d433fac38a458b86a21b9424186dd10210dd62978a6d14d212c49d588691aee0d8c5388375284229821baca6914da12c40ea86a1271e1bdc1a692dd090504562d984df02b229b447388e5022a034c0ea815309061634aaa886b188a0dd436a86e90dce3694530819907460b4487e895686eb0d5c09a8553268642a41ba832c822b0564536871d14ce162c52f81150a5d1c760ac8a5f0a5e075438e8a6129e218d238ec87711ca445c6a7838e860f090418346e58d2e15ae372856b02b229222b5c1c90ad61c56297800d0e07299c345867d097e157a2b5c52f001a1c540e589d506a229942a7859d0b5a137c26783d309fe0dcc2b5815f0c3e46cc38e87030762062238ec00d11ce239403890f114c206646b447158a5e00344ea838b0a5d1c0e297800d14e11b96297800d0dca1bfe33b8a708dcb00343728c9714c11b96241839928da0034350d44f14bd1a6e40a881d108a427c9d646978a5e003453546959c22385c3858e1c8d132f7c0068ab28d0f0034557463b9286003447543438e0e17b41a2834306ca530a2e7c63b0b9e3c3478b86ad1e31173e2e786b70d623c722e7c5cf1e1d18ee31d8fad0d6a1aec7de463b8d721acc35e8fb28c6b50a4538436984a63b1a0eed38d06d24bf20c4c5b1031256ac2c181dd0d0d0dfe185837e8c1719c436f87308c0b041c19e45ef85320a5c34b45df8026009c08387968bab2a0c07a8b9c85a70b4c19e45bba52e08822dcd349264a0a4a2d3c7b310be5ac2284c0cb0b4d10ce08b854d069e1422205c6b71df50b862ce854f00e20b84008843285c3167403885ad100e102c69e423fa01e015c014838105c208fa2c7d4772c2d15fe196810706490b0616091c68ad31c9c02b83828a8303d402e45138b6a017223ac5810aea11dc14284748a13455c7f291fa8a0b14fc48744f188c6144a269cab70cf22b2a250c54109e104960218124886753ac69e440bad5a2f121bfc3090d4214121bad41720cd0cfe021821e85af56e42dd42cb81a60b5a0fbc04500860cb20b5c13103ed03d63b6942902d600344c480f4833b15fc1fc843282d705ac3b684c71622163c2de886902d61cec3b6800d01ea25c4b6780c70a1105ae0b5800d12b21cec07ac16b0eda003407a8bad17ee5554435868d033a154c1658b7d222a44fc24283a3021e1e047f042cb833a003407a816b175a16d43b2833e833b003407a8bf702d62eb43b68bf1283a47d45be810f02a60e8c1ab82d105aa102a07ac5b50eca1db40a985b3001a06742a982cb03325b3c58880c7007a2fec2698be9111212c4434886b10ea211441e87a50ad20dd45eb837317c202bc8ed8ff901ea0fac1e4806f06fe10bc221850486eb137c2508fd906ea2f822b4c76d162200f42a98153287628e43fe44d38eda5b3c588803d17f6031c0cc85530b660034aaa90f910d2211419f8b7509a62dc41b9848516e5134e26f84a11fb22dcc1bac4350b424ce43948584867f1db4588803d02a650ec3fe887702da034c2da800d0b72134c7c142cb82d61db40068bab29ca43e419f8b62833b1db400685d5162200f40ce82cb17de22244359003226e05b45bd42cb833a1db4588803d001a43e42b4816d16ed06763b6816b001a0b2c3b68b112d9e031c00685b90b1e0dd42dd8869108a177c38c819c8bbf00345f281a323ba2f4a0cec58f033a16ea2eac16b001a2eac09c94e521b115a638c8568890b163c609416d82da22040a983ad090a0e3c113853100f650da2dcc4c32c1505ae0b585450eda163c26385b910d61a34ae38b38834f0e343b5800682d7163c2a2800d098e16e4436883310be21ac62290030d1a05ac0c8876d0baa440489b80350bbe192cae38553001a4a0c0d380af17c1177e3b6858f0a8a003426385b910d605ac2ea8c4522022f5a2eac35910d235dc1ae815328520eb45be94cd12ba182c7ed416b8baa043c2c78545098e05aa2eac76d001a131c3e5852f0a8e1b544588987118d173e3558f108b57078c2f481df0bf61bac192457f89be31a22b4c19d11110b5616a8b6083ef07dc19642c18daa0b0419341478b36051a052c5530149159e1a795368acb01c431d4561a97e27e22afc07128a51546038944a82e3034c0b8454b8d12419a0fec0d303f9151e06994c48a77034c595452180e21daa287c0d31b4d142e06991ba8657034c195432781a60c9a196c0d306590c9606983248647034c191438d81a60e3225cc0d31f69122e0699472890b0d5c5a944518b3a34c2226c4e111b9102e06992a687d3034c46d43df81a653821ecc0d324e10ef6069918e877331bc93943a58b3a2c721cfcc292d5d) (q (ReplayFast.packedGroup 6 0x1fc23dac24712651ec612394b88f47091c49244a9895204523cdc24722d1000e12380028f2f091c9344795848e40a23c1c24723851e06123929c8eff522c08a4779848e4bda319c2470c651dde42581148eeb53b408a4771a90204523aac24729211d4612394c68e93091c9854745848e523a3a0c24725091cfe12392f88e73091c8224735848e40fa340c68102290a0e1418114850b0a1408a427984f204520ffc24703fd09f613e811484eb09d408a4287850e0452140c281022909ae135811484ef09dc08a427b84f6045213fc27f022909ce1398114817302e408a427184e20452136c26d022909a6134811484c3098408a426784ce0452132c265022908ee11d8114847308e408a40b7816e04520f8c1f102290a4e1498114851b0a3408a46838d0604520fac1f502290a2614481148e67091c57242c18faa4ff49ff810f11460b02395c15f23651ca6aae81148493002466d8249193507360e6846b26fd1c967558d8f1ec63d9c8008f688e3b3d0c3858f84846724bc1194489a866122412c8e4d1ee613ac7c747159efa3a0c12b8ef882b319a42874017802e05622ddc0170b7508fe00b823e833b005c0ce4703802e5a3237fc0172c6105b600b816c8de7005c3cb46e9802e1faa372c017118d1a8600b8dbe8d2f005c63c450d802e1432349c01717f5089e00b82268d17005c5204647802e191a333c0171901199600b92768c77005c3fe4635802e1c92301c017124d057600b815c8bff005c59945fd802e23422fcc017114917d600b90e28bdf005cb2845e7802e555a0b0c01702c1169600b866480af005c02b458f802e4a5a097c017025d162e00b90d08ad7005c8574569802e403a2a1c017114d143e00b85fe8053005c01441139e4a5814128811289c3164ca8644c98bd2565a251c0170ad1073674281cd1df508de11b8114889f27f4741433f95ee003452940f3889e0cfc572828301a61484079448393ea3d62227c33f15ca0a0c2908ccc8687187c957433f867e2b94141827d04410cfe57282870c2e0d0c31b865d272e09543548439067e168451a84770992538a19fc25500e21d9c0698ae5050609f422782eb020e0cfc0a0444f81a61bba12ac25507190d0e1a1844f0d9e0e343948ae504e2120c1d382ae890701c41c6838503320742227c3430da60e32226c76b1fd90f1e6898cb105ce34021a1c01715ca034c0d18071078e29041a1817302be073a1e3c017071a546403887670c2e2b9414180d3034652bc342900f0cc20f1c2d186f305d60dbc2268d111a26421a226c44d0b0a354417a8cae889b32c417a8d52878f01c40e8838d222e005c06981a300e22fec0ea43c581a601c498043c38cba0aaa1cbc00919d6092c6324395896612fc2638c1485c3148c298842f08c610c20d1c2e10346250c1ca88cb069e23cc07a85a512250e56170898505c2250c0d1942921f2262218fc58d0a8a2ba2183c00d11dd0b8631d83c303461634170800d11de0c1c460834b2c710c1e00681e103c60c1c47089932d9e2c4448580c711f6131c3b84307801a16d4062830712150b860068907063e0b8418f81a30c760e54006858f12150e56006839705c2242a18fc1a3063e0e541e1858d0c050f0e0068906864326acb06431f801a2382170c70503c60ec43aa42bf857e0452145c9111201068e0d189030f0601c431d81df03c6536c79941a38c76078c0ef890300e2536c47e403d83c2077ca5b92fb0229009e14592fd0229008e00b81e1257d007e5bc800d14fd005e2f3803d0bea1a1400f80170bf2008c01393eb017a0c7c3b581a3001a242447c88c91966030433c8fc711e20454aae86ec8347007c01393eb0ed6005c011803d017a179c2fa8685130e25bc92588f4804f179c01e85f50d0a007c1e1802303aa01c42a793f12816128c7e58321004e120c170403d803e16844dc803d0b5e0f1c27083c50346153c37a9013249a1d8c0e5874b1139068e00f89b903a9009e00f83c300e2252c227401f803e068c2f385f50d0a143c2f7401f8346268400f854329a5007e22681a3134200342f3803d255a23dc0d189a10b1611340068017004e008c00f856b0cda23fa2c5c667089b261c226858b12de17be0d1803d002e009c2fe83c520260e3c3b185c3917e49322c5c1a30a1e25bc226c445089a150e2f385f50d0a068c038803d0786005c1e380232a1213347f792ad19fe0a7c152828f042a521a226c97b2b1e25b20d1c44d130e25ec36e81a312de17e42f386eb0bea1a143b590b2889b1dac2f385f90dd611342a182bd1e45150e006856a889b0afc3b585e7034617d4342844d0bf21baca078542889b003448441a3888a11342b5831f001a068c36e89868ad7005c0138023003e242436e88fe889b1dac18f85f90bce1bac2b58f23089a162607a81d08ad71dac15f85f90bce1bac5728f968a873f1ca0880d31f2114be2e58fa48a1f00f42fc85fd078a179c41f86f4890717bc148444f822a0a442f7938c851f33d41478114889b0af447a437588d64812148c29126c60452169c35505a50dae1d0850e860f0dac1cc8fd682b30e841ea8d68822b056408a42cba852150a08ac30714da0b2c29781d1022a1a5c2c487bb1e4e29c43e28a60860f14bc165830714920dd453881a1acf2172c0d04375889a29841cb8375090511361838a491e4e) (ReplayFast.packedGroup 6 0x152143c6d1050d05660f0815882d70d6c0b54423994a0a32144d2fb05110e1e24581a285bb0e84ad8856907020e1c16e850e87f7078c367850e878b51c434b414982920e64a2b956c85274e3414943c397a2003455243bb8012336c1268d20872b00d4546438f85ca01721c2c3090ea10dc66b787e086df01c471f88fd027a041c99d432f8b56068a143c37b0cd505fe0048d2104a2326a079c0630045002e079800b065e05fc6af417181e600040bf82871abd03ce0b880f2868f2cec16f88fc8667365c6be82571ad9091e1238a9a866319640478234865f0a1c662800a865333946738584855f31546678d0a851714742254287998a2b820acc63702b109f613e87310d6e1aec220427d915222bc42f881f0e1e1af41df420580e20812138c071071a1dac87a827d04e10a0e2c68c2e84fb03d41574271803e43e4550423d847a1ad435d8fc4847b3edc3578fb8845f016c713420582f207520e9c56b0ec107162d9872a832b13dc377418f912e007a0bfc0e901c6355a0b8c0e7106d03ce6d980f115bd0156079817100aa05fc0db411b8b5e54b202ac055050609f4111405580aa1a0c340811b02e203cc29085d5031e09c413e82ab075a0cca0c7c637104e1aa208dc38d031e05c402a8683088a046c14180d3034614842ff81951d2e1bbc10284e70651063e02a86810d06046c1388283050e09f406981a3071a0d741b7836506e2063c29095cf0d16138c6a18e971bf63b8c78a909310f608bc7d1418f871a0d740c787631d2e37ec7718f151f622434829887a831f0e3406981a30b160b7460d41718a4205c20c2c46720c505c602a86810d0609c4141827d01a6068c00f8385038a05c48388ccd030a17b40c7832f0eb9061602a838508ce118c069868304fa0a0c13881c502e241c4283801f199a068c038868b065e18f431b86a50c7e0aa40c285b309b20cc40e9823d138a14dc272838e83a715640c0842e830b141c038818503a601c40c0842f09b1061611e8185044508f6038855b0846088a0b8c46708c6034c00f807102e21bb436586ef0a0214942a98347075a074a0e2c055070a115c233868304e20a0c13e80d3003e0a2c44b8171191e12e437686cd0b0a034c03886ef06e639d415682230556071411e428b84e20a0c13e801f072a1b3c145439580aa1a0c138828304fa034c00f86ed05170a2c666438580aa1a0c08d828301a6007c74b8e5705f20bb47dd90711e6d0cce03893e485170cbc155423d8302074a0cac01f0ec64c1a0b8c28b1cee05c479c405580aa0aba079c0f3003d05c617c8e3c80ab06dc0a98171047a5454141828701a6068c03884ab071a168cb708b11019e0e140ca863b066601520cac1990b6613940ca880f06e24ad21c2c01f02f603ca199c071003e253c079423d871a137c0b885b304e2007c1d38199036e5b3c0a98b110aa60354a5780f3178a0fec2b9853706660e120b8c27104fa01c40ea838d00e2007c07983a71622135c4a783c30479046e03884bf098e1a2426381710776046c24f8071098a12cc1ca84852bd62c121cac00d00e2126455d417180e2046c25f963b098e2f7caf587dc8237131c25f8171093e01c41c6868908720eec2ed811a82e30e541e28171097612bc34386d282e301c43448171094a2aea255c3a707190f161ca80710fba0034255865d0d5201c43b3828704fa034c94784ff098e0f1470080ef1e450e5629083948fbb131c2598be6890b12cc24246d3897612bc5ed43958d4e01c42ea86830729175606981a3031d12160388b13077706b415742cb825a00a20b7c00d13cd007e0b7807101a6007a0b7c0d30776175406983bb16f60b2c5be871921b2511436a955510d61a343ee81ad02de154c3698a75232a1214087933916e50b2e06983bb059617523eec8430fb921262078b709087034c1dd8b6301a60eec4218b7d059701c416548438776034c8b98a748fbb034c1dd85d58fba03d453a43bb87760c862a2832087770eec1a88349001a034c3ee89d70baa2c2c541800d01a621068608a808bab0e641a8800d13ae50a454143bb81a60af42a2960d10ea207c1dd8393069201c42ea80c72dc23f6c46b45d581a60d4400689d700e22104a1485d490831514b068869098e00340699647160e29ec58888388fbb034c56c800d149505be2a280d30e761bec0b788412a764304434886d10ea0e646bb885f103e27a43ee9245289a1acc1df416f81a605bc56c484195c62e7c6648a0a907b00c40f3483994e600345b14837998a36cc06f8dd2905b2ea40068a8e9043188c34744c18c4601821d1c3a3070512ae2608abb09562aa2260c4c1095e2a9240ec6c5270e16fa270c00d01ea2fca123ca9f09c22a82122c2470489018612380608993091c26445b9848e33c208ac5b902290626123818883bb091c0ee423f847e045223ac4750229206e98881148e071c0c08a44f189e2045240ac24724b520461239598900f091c8a2400f848e003a400c24717191ffe123909c8ffb091c49f47fb848e48ca33ec2470cf91fde123881a8f3b1e7408a41fd83fa04522a3c54702291f3e3e781148a7714ec08a468b8d1604523f8c247175d1fbe58b81148c8f191c08a47eb848e4d7a3f4c24712951f9e1238cca8fc3091c96047d5848e33523e5c24712691efe1238cd28f7b091c85147b9848e))) (q (ReplayFast.packedGroup 6 0x20ec4a3427faaf22dc41018b75077e153c2ce81c90b9a2b6426a818b077204343ac42038a9e137c10183bd16e2131413f817902ee4fc465a8a3524ce159213fc54f2a26080c1de8b71098a153c43b84df0b5a05cc0bd827f07ba499ca68856484ff10e4265859d09be16b4a05918b08ee187c973849904fe087a1dec37307a605e4a84420396f60efc2a7859d0b5a2dcc25f80af0cf20ef426683f107b6111c6fb80bd2cfa080a223c4df2b56421c9cb89f6877b2dec5b98679097e499c2288c7b1f56172c7df43b996fa2dec38c87631fd621221b3c0ad06cd0e5e70c84471c250d9e0588a96862f0d5c19243159c2e381c6b090011c250c0e3a682b286030ef437742f193e63e32157c73906cd0a2e1d3933284eb3e145318f7284d33a147b88f891c96335cb4141ef85320a420d5c9eb29ad04ee77b8d7d1df6298c75141278cd2197401340f7920e00344c240c98a9e167499b86cf061a0e92061c0630051028603c8028802f0834050804b0416005c03880d30f16075200bc0a104ee083c105801701860a2a00bc0a1041e41e400b820b09be00248328d151882281c68e840714590286050801709be002483285790ade11f406481270276172c26f85790ade11f407b80c88277028400b84df0af215bc004906508fa032426d81278602316462f844718b50286294852b041609e40508127041a082c503820b041a0a2c00b84df0b45049e105801f189e12e42908d11191a0bdc6a840a1a2da1d4200bc4df09ca028409380a109be0024832813b002e0c2c31640178142124409d820b09be002483281df0afa14ac3168627002d04ee050820b0a5214ac069866f0689049e02783090281030e39f87888143082c49140098142002406987830502015418b827500e2030a004c0090142137c31484e30dd5002600482130012084405084df24e6149c28e8431099e118c10580c38ed6351c6a686b919d5002626f80a124e6149c28e8127001204ec17884310186133c3b58d470e16354209dc1270012028420e88088013049c26f80a10a4e14a428e83b90276002418181ef0c8104ee293851d024e028426f927308c610c4491826d03e2021424886970395049e49184df0142138c27285270a3a04ec1fc82e303560ee484d81268357139449184e302760b8c05080530a5214ac18b81ab04d616e4a1782a1247906ae10783bb09ca248c271813b03e20b8a09dc0a10836137c02992730a3a0b443c1813b0bfa1a5c3b1920503a104ee135826d062d002626f80090776426c2d740c389be028493985790ade11ec267876b1a21028605080c3062a0c2449140c3818604ec0d58bbb04ed030e09d80c30096028406981ab04d20eec40a86230ab509a60f880a0818706ac061413b8142049c28e85270bba0284106812781a6049a050c4df072e175409d866b008a02843bc8755042209a400f8489006a0efa134c2af0c7a177c62882f718c502860ef83970cd60114343826900e215f42bc84e50a56075403d80290142082411381d08d0f138c26f92ed027619ac26f82110d0e18b4569468787160d34681466b8a3a149c217861d09c6137c378813b0a561a1c803866b09be18b450385a28d2f15f42bd83a28d0f14742938213085d19ae28e8527085e04ec038866a8cdf0d94248466b8a56084c80381d48c7b0abc64482f71a95177e3388259055e31fc17b8ce88bab149c28e85d48bbb083c21743978a4e14741cb85d5841e08342174397a5ce077c2bd857909c6149c28e8397085e18742c7878104d60a043378d2d09c616ae41f8762872f4b9c0d584e309be08545dd828103ea1bc426f8d1d19b60e5c15e9444872f1ae46a541ab8a4e14742d584cf035617541cb87810c3a10bc2edc08503a90e5e2ea81ab0b56133c2bc85270ade147423e8755008a10bc10783968bab06ac2d584cf0af2139429385290ade147406985d508fa176c2178045041a16bc042807d0012008c18186410afa14ac15193768bb7034c10785af0012193418145d581a606ac2d5846b0bb6083c2ea45db8b5611ac06981ab0a4e1474217820d0bab28c41dd45af98ae092c66d439793661dac1cb41ab8af215bc0d5847d00aa16ac26785d48357077c27285270a56147438185af00f610bc0d58213200d17563b58d2c8357137c27281f1035516be2d584cf03a916ae293851d0856085421445a3944600344f1455b8f2e0ab2288c13528c512d625a87f089ef1ac435e8efe896b11cc60043f98612530a06cc3f901b2125a257c9c31c3112ae51e8db089332eec509847301261fc2245c81129c50efe1c58a74876f11ac5dd438b801a0e2c5258677001a0edc541838b14960e6442043b7801a0e2c5258a83073229fc54087630a22312c45c88bd13ae221c40f85572dda0af43a18a7b249a29e433c8597097e56cca4d438b801a0e2c88b80c7076e2a0c1df89d7039229fc26393ab10d22c1c5888a7a877f00341db8a830716445c06383511e4e24ec53d43b78716445c0cc801f11290e2e00682bd10720edc0e48a8113ae0e2c1a88a77077e205c40c8c4510be1eccab8930d14fa234c53c43b783aa50a4006883915060af41d6848b1fb60edc1d6834911ad122e41c800d15060af406d84b514f510462089048868f15fc1a34485849e1772225c0210bbd0ba61728b3a805f0ba401744418e66) (q (ReplayFast.packedGroup 6 0xf341e8835326da27c420284e9097a003418891a312ee172c3a68ac8822f007c0898eb1005e3e2402d834900660f241728e4b09d6045c09493bf0f4d045e089832717760bf401a402f803e0b9439f830b1c963cbc0b385d90f4e200c017800d06a5044e00f804b25ce1f9c17d81ff0f063e242f28601022608346ca8117032f1d0470b412185ee20a208bc01f1ee23ac402d803307823d6c00f8eb103b23e1476b8657011e045c14e8f87032e4f1c3ef905510ca218419880fd0d920d741718f2e822f007c76b808f1f0a195c0ec93c50fbe4154432823501fa0d74171880c8227007c17d92e71f0a3bec1268a311dad034e00f8b5880e3007cb4e4007803e001a02ac01f086501461a68320803f01c40e8838d222e034c03881d104aa15040ea80510346007c02a8a9d158e2b241a68ab115821a4c2a9951280ab034c03881d104aa150400f8121069a01c406981d104aa1504190812080a3081429081170496044c73e8e4500760e343998055049614847af81171cfa08bc767835d00a221e47ae91d10fd9044e3998055022e148400f81131d3a0bcc72d41138a42045c12581130e6609ec1408e7100a21ae474c42818a42044c399827b003e0bcc71b81170496014435c8e58822f044c39982808227044c290828d041a011410a8dd7022e0154211428d8226092c2908de3003e034c6e182f305ce36dc6ed810719a1030e02080910185092e038894e822708bc051811300aa092c14682170496148400f8369040a225a1b4c07106d2075436782050496148400f80d30dde4ce404284db09050da611780a302260154125828d042e092c290801f040a3332089c521049608bc05184410225092e051820d008a045c02a8215045e14841258ee51dce1ae4763424b841a028c022824b022f034c3aa811684970834290824b1d4a085478d862f00e2015478f84a50bae1adc707840b1e29092e10682150a42092c02a84a506d21ae435e8fb700aa148403880e11c4a102e24785db09b10da61258055011a148400f80711f7e44b435d905f1f6203847118205091e396426c8ff5083a102a08bc22f0a42045c78f83691bad08be399822e894b12947e08fbf0d5e3c6a252d66b1e3e1aac35c8f208933197460586a889233be44af8efe8913007c0188e1527b23aba242ce471c5e392c8008e4c88fb119402687448387070c0cf447b83ba4c9414944518cc61a3a219c1171e05108e6ff86b91bf9102e7d386b91f490f1e01f9680878b1c747c7437186e21aec20543719ef61ae477c436d9dfa3e143598f8c86cb37ac6878efa86570cac0d143198612574a17ec5a10b0d0bae331863285971adc35e8efc84af3e3c74582571e0108be11b838c836f53943908baa802f005c1b84195888a298a0c9c9db01ea28920c7c18f03220bf20c7c193149d01460c78521003e034c1c681b7032a0bac08382cb118a0504021805100aa148400f82eb06da0d74069807103a2150418c822f1cd60bd4774422f86ca35cc74e822f1cc50d9617a8fc7136a380218ccf611cfa3b3c6f18f510c261212165c38d031e034c0d1807103a2445c34981d4826704cc16541958a42007c069861920e20f1c0c786ef09f6110c943922b071a01540d182bf032a0f120dbc38d0a42034c0d1801f021a06dc17586190bfd06de1b291c8831f148400f8ccd036e14840c742fb809618740ff4271821a179a0dbc6cf0a1506566b7847d051906362c5876082eb0afc1544161869a0d3c4ed4143952a2a6caf18a96824309c454f4117822e1ccc6f9411784b21ccc7c8411597e6162454f404f822a013c0b084ef288a1bbc03884b31f0104560b0810d16f62a7c03884ef022a2fbc37794450242045c09e8e4e822f2a7c89b88512006127c08b84ad23b21f1c1c98142822f155c89b8851108a127c0388d27131e3fa45db83eb0d2246c45f04115822a1c140ab91a1022a127c1ac8550822b2dec54f8a27022e15341a7811501920fcc256908502ea24e426584ee82eb032c21941158b9643d2027c16116f650a4513834f16f62a7c513811709de043403881cb022a12cc7248f3f13161c140af8fe9202a2d3402784fe82c305842898a9e82c30434a9541158a9e167400680710b5a2f84163818c813302640488422809f0c6437784fb021a137c2d881b7022a013c0b08d6f0092068c0ba80270c4e11420baca13057d0586148828f0e7e0afa027c3af063252b40d1861f0b164cfc99e86ef09be045408681950b6206dc65e863506fa1ee4342876b057e013c02480b7207a59a40e49568809f137c0db831905120844109804f05f60aa4820853702ea34d208ac319022a4cfc0bd83f30395045618c810d0346045439f8627009e08e422841158632043423d94f7046e0c3411c83190dde13ec0ca81b703460a64151811502c254ca23dc319021a06542d881b70dde1fdc23d829288fb027480e447b853253da228c3af0bce05843679532836f05ec0db44478daa151a0a6c0af0b32290c7a983cb029910f676e824f1be10f6e0ef81e1004d0ef629a8523100e1fec0c343b9952e129454c43738d3e003433e427f89662952101c4b3098a2f42096c3bf04062dd413f84b3025a2dcc1dc81c915b104b62ce83db09be068c2d684cf06e60f4c27f812d02f210b42fa8619087a4a1c3ab43b98b3202bc4df899d021e) (ReplayFast.packedGroup 6 0x386404780e7278a3df43ef87e50ede1f4c7b99153078218547c7877b03da186407e82e505e6248482581a31c9a4ccc2b487ea8133007c7598f4300b609dc74382010fbe1f4c41e81eb05ca504c17989211ee6393427e88c480cb086400f80371b2e082c7438eb31f0a0194043cbbb003e00dc6cb8eb300463e34222829f1c3209d407384651ef90196b64894c806f007c7c8801f006e008c7c6829d042e086c38e8f8f00825b0c19e847f0d9e1d8c41f95412852189429980650852021a01bc06f01460ad4011849f01f61e9444686c08047007c01b8f7d05fa007c01b8f7d0046083c7e9403b82ce110201bc01f0076365c01b8efd01d637b40728e190046012c3a0801f0076365c01b8efd01ca386404c849f0abe082204cc01f006e3bf401d8d970d22008c0758ded04d60aaa01dc01f004600dc348821506d900de00f8023006e08346cb4037803e008c01b826100763dcc23e8ded003e0a5c04c403b803e008c1078f851d66065400f8023006e083c105849f03be1a4438e8f910abe3e3c8bf84d70ed2189c14b829507e210fc2c5947a806f007c24f80231db2082c106820f1e86365c7c28eb300b600dc9e987e50f1e00ec05f8f73080e4b3c38e8e4d0e7e3e3a05fc01f0046014c3148783211e0bdc9678e4d026a0da201dc01f00463b641068d971d664f4c3ef9055006e083c1058659088a09d43c184651bda023411a803b0536026606f8e188077007c011944106160f1201bc01f004609dc6d6808d1bd9008e00f802303ba3a1c01b802705263acc318803b1b2e1e8cb628f73279607aa01dc01f1d66077401b80990526009c0118e871a42348c01893d3017e1f7c01d87fb0fa63dcc72696830c2a3e3c0f682e505da3cc400781e7037607a65dd87bf12ee0dec82541e7803e0a4c9da81d109962eea05fc01f006e0a4c0118e8727a6411c1b34063893e157a01bc01f1d0e00dc6cb80310046077414b8eb305224f4c04887df0fa60d9c01d8f730c2a07b4205801f1d0e00dc6cb81dd1d664f4c3ef87d300460a5c148836700761f943c78ed90cb218c400f8f73078220943e9805b0062075c10c8f850c125a0413a8407134e164443080770df220c201dc465009a205201bc01f07ca007c0ee82171e8609940118e87006e0a5c75982910ee6024402080bf0fbe11943e983c71ee500de00f8e870c12077410b8f4304ca07a43e8801f052e3acc1198ed88047007c1168d970046085c00f83108047007c0ee822d1b2e3d0c1328e870046393401d8433006e5a0c0f381ed1f1e18547b9939509f213cc10d847a806f007c2418eb28047007c7a1822d1b2e0e347c284230fa2107c00f822d1b2e010c0ee826500c6008c75980fd020e3cc481887df006e415c2e94423803e3a1c49787731d65107e10d8026871b007c3588f7c806f007c74381e903da00dc3e58dec84cb007c0318e8705ca248417981a31c9a010c083802301860a420f3c01f1e863a1c0f591d703ce3dcc7c2941305e6107c1c6422d803e3a1c0188423086609947598f430c623e7c30a86131ee63e3c25281e705ca2484179822d1c99129600f848391aa3a1a132c01f04ca086477e4423803e099477e8f7d03ba10cc14b801f1d0e0774759803105220244220842304323d0a220d3d30fca1e3c02d93a88867007cb16440b88163d0a164c04d0e81099600f82c883bb007c70c82651dfa07740728d9688170bcc2054423803e059c205c7fb1c990da62af81d486cf007c4a681eb1f0a1dbc7b941dd803e099477e81dd05931ad47be41dd803e0b240208265004e025470c8e871d66017c9dc87df0fa607740f589b71ee5077600f81dd04cb007c1648e1906d2099476c85d10fda41f400f836687cb086c7c24369803e1a441b48d9707ca086c97f43e5803e0da46cb82c91c323a1c5dd8795042e11147b98f43007e185475993c727b21f7c17282f31242209472688c509ce25121b4c01f05923864743803108161efc5dd844507ca0da43ca8f851ee64fd4219882286d3007c75993c70fbe1f4c412876f06d23dcc7268615128a01240f684e718e10f9600f83e51c31102e00f82651db217443f68b25129a3e140f58f730ede0f960738f7c86d3007c10c876f1e863acc7b982f319f50b2600f8e191bda0da4205801f0526086c00f8ded0816007c1f28f7307823a1c7c286091bda00dc045829303ae1a44759805f278e4f643ef82e510ca03f410b8f432826248482595190ec60b221f2c01f05260f9421182171b2d10ce49783668847007c06f8dec87cb007c7438f850c1237b401b83e50817037c6cb43e5803e3d0c743841d1d664f641799413071b33747264369803e38647be80e31bd90d9e9e38eb2864318641fd43119efa0bf635a8efc85ef007c1fe840707ca3dca164c01f1f210a3600f800d06ce2eec60087cc8503007c9c1427b861a0de41bd818484ab007c4f8424b803e341a117c01f1936345463a8d2519fa32e2102c01f1a5907fe00f8d16832f007c7c14117803e28dc705402f803e00bc77d801f009603940cb402f803e00cc0898eb100b600bc7c48611022e058c0b38e4b0ff62eec9ba844509ce1eb41004117803e044c758802f1f12184402d82b5069200cc03783c91a3a347c172811706121fec5dd8a311e5e024c2228ed70d9208043ef87e320ae209440290390592))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c24a80d70392277206bc00d154e0d4406b8aad0d32141206bc00d01ae2a1c86f96a30715035e06b8567077d0b0e161800d13ba072424a42c3892a0b0c3b1800d06a2058c0af870507620d14a998355077e043406486df0dae1fba161c351001a40d447d810f09aa223c16185a70daa0e2c5db9543155a143458444d589aa40d247dd03509aa418436a8351057a44ac161d03506a215340b1800d10be1ecc94d924105862edc4ad467f8cfe008a47cc5cb071923de2c484eb08061ee247ac041008a0a4a270c4e1153d18b631682f906f523c617e80eb078d229682588a491df08e414448eb878e0e44075838c91d311043c548e78ed6001a3f4c023078a1aac0ca4491964e1fa200fc01f09210dc600f8370890b007c2424397803e0e5a472c01f14110c5600f83148f93007c3e44257803e095a1b2c01f06c90f6e00f83da89ef007c27b40b3803e02ca471c01f145d0a2e00f828a8277007c09d4269803e09a2406c01f101910f600f843c824f007c09348e1803e286a118c01f046105fe00f817e8777007c1dd48dd803e27ba46dc01f139d0b7600f82dc85e3007c17848d7803e27fa00cc01f0031234e00f8a3a8667007c1994347803e0d1a468c01f1395233e00f899e8493007c12441cd803e0732392c01f0e49233600f89a28e2b007c38a47ef803e1fba465c01f186d128e00f84a29193007c4dd444f803e113a01ec01f00791a5600f869485d3007c174423f803e08fa40dc01f1035049600f812489e3007c27844bd803e12f243fc01f10fd047e00f811e918f007c4be48c5803e50ca3c9c01f0f25230e00f8d0c9183007c64a48bf803e24b245ec01f14890a3e00f828e9177007c63b42ef803e0bba459c01f134922c600f96c0915f007cb4345f9803e17e2453c01f25fd229600f96709143007c71f4293803e0a4a44fc01f2b6106ae00f81aa895f007c257489d803e327a44bc01f2701225600f9400911b007c9be487d803e4d9a43dc01f26f521e600f933290e3007c9744289803e0a22431c01f2045214e00f8894909f007c6e2484d803e3982425c01f1931212600f8cba9087007c62b4841803e32e241ec01f1bd520ee00f8d1e906f007c68e4831803e3ac2414c01f1d09209e00f8df0903f007c75b4819803e3e0240bc01f1939205600f8d28901f007c7554809803e3dda401c01f1bcd1fde00f8e128fcf007c79e47dd803e3d8a3e6c01f1b211f1e00f8ed28f73007c77b47ad803e3caa3d3c01f1ee11e2e00f8eac8f13007c7b7477b803e38523bcc01f1ee91dce00f8f7e8edf007c77f4767803e36623b2c01f1f251d8600f8f868ebb007c6f74759803e386a3abc01f1e891d5600f8eb48ea3007c739474d803e38a23a2c01f19351d0e00f8e8c8e73007c7444733803e399a395c01f1b791c7600f8e808523007c148470f803e35b2376c01f1cf1009e00f80268da7007c6da46cb803e3212352c01f190d1a7e00f8e308d2f007c7234687803e376233ec01f1e5d19be00f8e328cd7007c7964669803e336a31ec01f1a3118d600f8f648c67007c701462d803e3942312c01f1acd184e00f8d848c13007c72445ff803e31022fec01f1a0517d600f8d048bbf007c6214383803e0e0a1c0c01f0701177600f8eea8bb7007c6ca45d9803e3bea2ebc01f1f11175600f8f408ba7007c78045d1803e366a2dcc01f1e8d16be00f8e8a8b47007c7514599803e39b22c4c01f1df1161e00f8eae8ad3007c6f4455f803e35622adc01f1d0514d600f8e4a8a57007c7034521803e3a9a28ec01f1d51142e00f8d7489ff007c71744fb803e3cfa27cc01f1ba113ae00f8d7c89d3007c70e44db803e385a25cc01f1c0912ae00f8db086fb007c1be44a5803e3b52247c01f1d91120e00f8ea088f7007c76b443f803e3722219c01f1db9109600f8ec28847007c6bc4421803e358220fc01f1c21105e00f8eec8817007c6ee43e5803e36221e3c01f1be50f1600f8f8a8747007c75c438d803e36721bdc01f1f2d0db600f8e1e84b3096401143698cf6008a1b3c01f1e910cae00f8d088623007c7818df51be50bf600f8f0285ef007c7bd42cb97aa03d454a4275803e12aa05fc01f017d09ae1aa832c84cb180c9c74261803e28ec07384aa8467007c011806314c626b2116c01f051211ac01341ef803e10920f5c01f1a5d079e00f936483bb078c19541bf803e3db20cac01f1f2905de00f8ede8237172c0e840fd803e429a074c01f148d02fe0cc83a2814300d42ca8994813315ac3b24087a8760282031c01f130100de00f8dc504a63a82011c01f00463e34690803707b63bf404380631f22026470c80e501c2365c6f6804103aa07440bb8183010a01e426c85432012046a04cc01f00463e34152801f010e008c7c68063263200dc14784651d66123c26c8445013209d42ed8d968133007c04380231f1a018c7c8931908b211a424784d91a42348c31b8417084207440dd81bf109a4042032c01f00960192031c063010f007c0118f8d006e3bf47be80e91c3203c46cb82cb1f0a007c1528215004d01961528026806f007c01b80231f1a01946cb820d03dd019600f80371bda008c7c680df053e386201bc01f006e365c0328099017e083c04340bf803e00dc6cb806501323acc7a1805b00463e3414c8ed903b234846918e87044a00c431b829d053e) (q (ReplayFast.packedGroup 6 0x91614c80ef8eba096c39c40e581ca30041e980d708c603bc119c4c50ec6065a077c62109921ff440886fe81cb0394310800f01de035c83283e108c611b422d8233052e1314000813b098a1dea119c0d7112a234c20487b5035208c20f7c483049e213a01dc74d00762132077c0ef08c630020acc979022f172c0f340ef9802056423686210252116c28f80e5274e045c84981e10cc603ba0acc0e50c42003c0ac81ef053e0a5c0dd87c9112a234c0e580ed02c61cac4278031088107be2288261112905663108c0108da012c09480e5001e083c17084c108a20564007829b061d0566260800f041e082c15981bd03964134597873f0d2a04ec2af80e3000104ee07380df0ad104a62bd85770b061fc208bc2d103de424a077c52709c6163c218404bacee001a007c2330096003c072c4711801026621780d6805700ac12a406597ce003455d400f8466019400c82550096185c00782bb19da19a425a81bb03a1003e119806504aa003c0258617003202442d682bb11ee19a406b9509096a06ec06e406580960edc119404b80ca012c077823314620eea032c2bb19d9012e11980ef0096019401183db17761f845188741088a11942348d6f09d6045c09480e50c3a04ec267864d01320bf209dc0230466019423284eb022e03943dc860d0782109432b81db01de111409482fb0426168c30e805907b604ec16185a5055904ee30e873f0612174c2ee86c904021f7c430862b0ca104a615d813a81df0aec1198065004e11f42cc80950666008c2d1824d01ae01d40778bbb0ff611a4337821f0252095c16481592baa17cc36386cf0fa209142ee87b706ba0b3212bd3f128c607520acc61906aa1bc2094c66f0b32095c28388c505f200d433785990062009c01195d50fa21f5c49787ab025259cc46285dd0c321b3c0ac93d30edd0b2630c859905ca0bb495785dc849b08cc0328bbb099e1dac17e4065804608cc00c8091049a1f843a08333009a019407887b90ede24544118cd90b45093616483fd0466006404880230b12000438a824d0ff6129430482a50ee6161c02d93d30fca1e3c96786ab09f6084c17b42c98466006404880d705921f8438a42c9859208cc00c809101e21f8419942c9803208cc16488f689d713ac12684228c8b188422845fb832e1ad40ca45058cc61ef222cc769000d08ce11988f101d609a62e588e684670aec275402b84461efc5dd845908d2111451f80230f2a08cc14c8f5b0056012427c883b0bb620dc4188761105214d413493d30c1e1f7c3e981ed05ca0bb433e91ff209508ce468823311b913e635587670eaa40043bc40ef89d614142ec40eb81de03ac2c480ed09f103ae07880eb0ad103be275800101de157a2f4d03524e5169e149861f07951636073841e8a1b163435d850c8b271ab4011458d8b121abc3b9450d8d5a1dba282c4070f7113563f384fb08021752253c5890bb210043dc449b8ece1de42038760892b142c3c5840710610fc626f8c0287970a4ca58828880fb01f406b43c387e2035a1dec6430c96311c06b43998aaa035a1b5d67701ad090624f84b704810d16152829f05110b6e4ef800d143d0466569834506d60b6c36e86fb02310dae54f8be10f0e289a1a2caa114521e1c7f0411995a226541e58a1f02322a5a1a0c6fb0dba164c38c940d24890c9e1ed847100790b4616582cfa74e424a165c4df00124192135c1f104d50b0e36686d1064d095612a8281885a035a02ac76b118601544d9828083bb17a40ef85fb0dd60772160ca8b001a2e92042c08501ad0a3645a88b90d1a1e849b042838872090659f80d6837f23e400041ad83e208a20d3d0f70935050e06b95e3006a050a0d0c4c529690646600867e822319e401140d7832204440068aad034e5b9c0888191001a2ab433b8495032204440068aad0342035c55541a7892a1eec0d64191822200340c88a870e76069c1d08763037d069e088800d1556064454381a7068a0e6424a8f2701ad069e08885b50585064608882c3032207240888c9709290646088800d13ba5a5c088c19104822bd45eb811116e2069c54a81c9094e2872088c24102210646141824115ea069c2da8a9503222e8411b88b1071e1ca45b8419184822bd45eb81a7152a06440e48a1d21e6129c61e8bd316e22f3c1e19035176e2f62141ca95015a2f5c1208af5034e16d4146867b00461ff41418b7100ba4cf436f81a1104e080c1db881885072f5c54a867b0046069c1418a1d0a1a04dc1e38bd30a9e0dd2141c24115ea07240d342418e8e50a43a3815717ae069c2da8a9517b20e3c5b8835705822e841d0872906d60b4416780ad04820d041de83c6834f0d1454a82cb092a22244358c4509aa2f5c3b5850516e216345d081a70e3e5654986818317a60a0c5e7458da1ea1ca43228bd88a0b22244358c450e1243e45d090f517b10f0e390874715ea14144ae921d07861a4406d91b50b02127429883e28a0b135454a8a1d1aee14145e9963f17ad14162828bd68a1b1d1c088c11115e914169628ad70e522e8226ac2cb039d0b0e0068aab001a0d142c690c10f8a0e4c1cc8a87092a0b0c06d96e0868b0d145ea43b183e20e2e15f8292868b003455441ad801a2aac0d682c381ae12540ea800d155216341618aad063e0e2c1ab87c521824aec54342c386b2463206bc00d0786) (ReplayFast.packedGroup 6 0x5dc01d805f00c61aac23d4063895e008c128860f05e2086446b806305664f6417282f305ce0bd40d1869f091e10cc0248107061a046c19c863a80bf00c401182510c1e0244031805b20024ee446887df04321f4c46b81ed05e61fec34f403b8046094435684a4806f1ce401b8593119e09a43a1403781ca1c743878003001e00dc01cca3f04a900de01b8a3f0ab500de01980e70972024410c86ed0ff600ea016c4fb0fce1d5c229851c8007000c01c80770cc600dc3de8224800701dc016805f00060394007808b01be02c410c852b14c6136a03bc05f000600b401b80df04e900b602f80390006039401b802d001e0a5c1a2829b0f92047c0588077049e07bc3e38a6327a6185446387df04321f4c41280b322a607b44a2843d05ca0b9c2738343111901de05880a7005a1c74399884d0cb2016c53193d3118e1f7c3f2821920aa20943c780b3046a0d741af875100ee0ff42454077879a4b3c308874d061a16ba02fc00f00be12ac14b843f01ca200c01b872b0c2a075c1e08003005a213c02d8089107a101c317829f0eba4f4c47086590fbe1f943e9882510c21e3c0f689a700ee1be49724089800600dc395884f00b600e4007805f09560a5c21f80e5100618544218c67005a185c1a2875d0c62196482487df0fa641540f682e505360864205915305e60b9c41386d30d0e0c341ae887908fe546411a8089011a21ec60087f108b2110c0cc84cb0cb5023625f845280bf039440180370e56185401c8003005a003c063813b00be035c203883d0c2e0864427840b011a4f64030875c811b185c4218c6705ca0bd417982e70346209c3698687061a1b3c1d0808d0566197431b850e811b09ec9cf405f801e000c02c80e5100600dc3958615007200b41fe805f0c2e0864427840b142a0f341e7844509ce1d243ff875d27b20b9417a86f1104d017e001883d00be0234411405f8072003c00180e5006e00b4401872b107a017c413861f0276031c9fa844529965a243cb866102b1017e30a805f03da1f44046c92f040e213a02fc84f27621f7c41286e3134d00e601b800f0072232401182910d5a091201cc0370006003c01c829101be0a5c46d403981ca00dc01180390006003c02f83fd0e560a440118299109e03bc4e893d280bf017c01b829101ca003c26c8e53052a0a6414b81a70aea14cc0e381d080bf00dc148802305da003a01cc80304b61c7201bc00f056a079401b86710072097c3fa88590006213c02d81d901ca200c01983c10c46083c105883d0816238410384070c5e181c22287df0fca5a24412878f0ca6269c03b92cf10c2164436c84a08073003c00180370072083c072800f011a1254072800f00ea029c05680b10416038c3d3805f09b6175423d829f0536126c32c93d30fbe415411a835d101a0e1439a85350242175a071c0e5001e082c0538407040e022c3fb87e70fbe1f1c14f829b20aa126c3ee8659046a0d741af87ad0e6a03363858808811b082c05880a7011a1e2c29588310a3a0a7c14b829b27ea1d54241880f1046196482f823506ba0d7c38585210e6a207a046c0a700b6023402f84db0baa11ec14f829b0ec219649e987df0fca41543c78235259e20341c28534811b016c05880a7040e298c3ef87e501161fdc3f390550f1e1f1c14f829b259e1de43ee86970cb20e1411a835f0f5900e606f8002806f000c0078023006e00e4046800301ca003c01b808b1005023614c808d0eba1aac41e408d852e017c06f90010a55022e06f82970fed017e06f829709b500e6107800e806f003c10780e50046017c01b8003200200e202fc80304a61f1a01cc47b04a620f2001c55f0006108c04688d311ca03943e6800f0162083c2ed850b0c5e00e4210829f05361d9c32c877d0fbe4154412823506ba022c4654039801e000c469820f0bb6142c31780e50f9a181c10583e50abe02c4211808d03b623941e08039205e017c3ef9057104a21941e880cd0ece0a740718613119640e408085d10e7e1892071c4e701ca1f341c286252132409c2e840cd904a41540ed80e50f9a0f0432c833110c20d74162861301170e1439a862521321742001c0e50f9a157c01c85df0bfe003c12b82970cc61084045800305321d9c28580e3041e0864000870f07ca18549ec82f505e60b9c2e8862504f6184a045c0e50f9a176c303800f0abe0a5c210808b007202c428580ed0fbe20941e683fd071a003c07282550bb6142c07687e50f320a5c210805f0b96136424096e70199095e2af80e5001e008c12b85db053213e212bc00f04b6083c38740ed852e4ec421040e5801e0394011825711ce03b44728299052e0b3447c826081db239c12b800f01ca03b417c82c905c215a217cc0ed11ce095c00780e500460bb614c8297059a0984170c5cb078d03b607680df05c2239c12b800f052e09842e5836c85c303b407288e704ae238c2e5832a85930a44107849f05920a7c45342d186160cf2166c2c90d5a1d9a164c0e701da12aa130c00102761dea12bc257001e2eec232804d01ca3d6c46e88cf01ce1d042574257977611bc00781df041e18a49d382610592239c2e48257002d0b26473906504c21e0c5dd8465001e082c10780e50b920dfc59088a685871d2c18142619776001c7f5849120c9095e2e58763206e15aa126c023114e0a6446786b711a1))) (q (ReplayFast.packedGroup 6 0x12fc057806901ae192c49c8bef02863ea408c814d0cda2dec22a810f088d01ae5f090351f52052a034c5550e79018e02c800d0b6a0452027c063009e24da031cb5700b2003402784e1039d013e1d7870500b20034031804f0dc2072a031c059001a5a8c027405f80b216d402f806900c60172034c30500b2003425681450369018e02c800d00be2eac25983050392289c03180ad0576000c1c882170ec60d9c146895c80c7018c02c800d01ee53bc1d687750a760aa416980c280c7016400680f703920eb4182805f036e12cc34c848100c608ec034806b07c60d543ba81f10ee21c1c380833d0b76538c3288321228e1d8c11e88f504d60e7c460406b89661a642408763081e3c8478a8ceb01ae1aa42e381c480d3016400694ee80c702b415d839100060a64b42875c80bf513c289805880b7133406b405980b6035c02c805f060a2a7c03184ad03922b1c3b484c32c8e2a440cb80691e4e13ba034c48109b1018e54f805f060a016c06b82bd0c9640641a683bf289e325c548405b953e017c02d84ad060a07443b18feb2dda2ad427784bf099a065a02dc0590392156402f876900b608140e2405b80be0c1437d805903922b1c54f80f702da0efca78834d152219d4b6781991e4e0b7456180c709de179434984b1132e1a6c2b9805a80bf50a402c405ba8ca1fba02cc1cb00b6279454f91170332031c02c8f2710a613bc49d830480b7075454f809f13ca0d440e582bd0f7613bc25985510722085c00182be80b30d2ca2783be809708ec0164049809207c40fa82bf1606012c06a806b00d233cc0e886032029012ea21804903e24b9c04882bf1606012c15381c10396074406e81332bd641948c5404b857e2c0ca2186050e05012615f821e8077072c108918c807318b43a140378ab2035a019c89f047d00be2a7802e806312fc2598aae805f16b42ce82c6805b049c1448027005a0ab471d87cb0d0100b62f985eb0bc617dc37f8127004e087c11182ab066a0cdca71876303d60bf410292f10bf500ae149802700561e8c199402b80de000a00bc07f010d003e78384071e19000e0018017001e00ac072820f04aa47543f440038006003c072802b041e0edc12a401781ca003c001802b041e095400b862308d61e5a00bc00f01ca00ac107829d053e0a641058023062a005c21183e50a16176c32b808f27621f7c82a823506ba232c39a870b0ba1005e007802b000603941078255053a082c9d38017005a1b4419e402d801e000c01580310f02082c14e82d101ca003c001802b041e082c0118033053200bc0168036802f005c2348bba805b0394001802b001e083c011820b006600bc01881df107e00b4007802b000603941078255053e0a640118315011e195c105803300621e0402c829d06ba0df411a830908b21fb424285cb0f1a2334967402d81ca003c001802b041e082c01180310f020a7c18a8059053a4954072800f000600ac107820b004600cc0168823102624bc3c88207092a1484967830909fd00ce01c85d4805b00b4017c02f0f4d00b6011802d019900c60078003053200ac072820f053e008c18a829d0e4a082c2f2862703f2044c01b8039006200ca01cc7e72002147201bc7c72002120a018c08f006100ce015800303f2044c31387df040e1c2c40f40318046195c0899055104a08d41ae835f005a1f543d6402da002269c29083f90f2500ae015800f005a0a6422488dd053e12bc07388cf11ce172c038402b80060394015402d800603940158003005a0254072800f043200c43e6870f0ece0f94285803f0c2a0a5c21093d905e61fec3124031801e0864016800301ca0a5c01b8a3f00661ce43bc87591d361d540188059040201249f7403384320a5c01b8a3f0046025411580a3056a195401c871d2776212c40b874504ba12e4376884d078200cc30687f300b218c49e987df0fc61f9420887fb0f5220143c786c70e9a059c96783ff080a00ec1a986f9001a146c07f8122807702543fd82e510fa00ec0d5403984320a5c01b8a3f0046183c01880950ff600e402c8049045e4f6410c8049147e008caea87d90f1e02543fd884909fe147496783fd052a08645dd880108d20cf48ff81a910b9012604a87fb05ca22840d586cf00920bcc35286cb0075012636785fd0bea00ee3df81e906f20b8a01cc0310fee14ac20f86330c2a4f4c17993ee806f02543fd80370046198c30b9689088a00ec07384b900721d6201dc8af0f12156c2c387730ef6182430a80e927b100de33880370076156c747877309120bcc304403b81ce12e43ac839700731fdc229852a806f163427d402d8006039401b803b005a1d9c3bc861500622eec222846b0eaa1dcc02d8403143100b601d803700060394007802d007203943e6803f0c2a177c2ff8003001e2eec10c847307ca142c3de865f0fd6189417988d503d900b601b800301ca003c02f8255009200c410c8bbb088a00b402582f30f12161c30a805b27de4ee2025c031005a0bcc0b388e9006218542018388809300ec072805f04aa185c01b80030092018c03b840301ae2eec222847308a6012c9e6884109fe04a43f540778ef6182404887fa80c7039c31e81ff0c121fec5dd809308e61e6a024c7890d2e012407387410fed017e01d8003147e003a01dc03700060394007802311ba0bc412880310f8e) (q (ReplayFast.packedGroup 6 0x502a0aec0ff27e101b60ae8fdb0a8601f4036416d847202f20adc237000102060af815b0102564c3b14081875a005c040815f07c60d541ea833d0e025b0c16982fd057607c43b8804b0a1e0c8430d861704d6502cad2829282b700bc00b83e32d460afc29187630cf602b409c802306ea0f1a090c0db015d033e1e1815a8103072400bc16d002e0214067816d002e00dc0178121000606c4394810f232e000203dc153006e06c444083ad010201ea067c12109ce1bbc01786dd018b1dac1bd4017802e00bc09086dd0a7a21542ca800d019e565400085b70df603143948b7c819f033c00b81210a7a00bc42a816d001a2de43ce86430fb650a45fa40cf857e005e017800302421b7429e885502da00340e7897f16f202b459e8001002e076406781d083b305b4b6781d0839f00bca838120838f1c0c477416d86c200340b641938eee00020bfd44f000104861b0800d024205b60c981ce824300340908bed285205fa0aac15502d906e636f837a82ff07442a08153001a2fd44bf802f02fe2c44a1d8be70c760fbc43b8bde82ff00bc0068001187a2f7c2d0851106360f2407f86db23250366057843901b22d4204bc217065901c6038876300e206e400185cb177606e403885c90b3e16c4035820d100e086c3e5809701260b0c2c2852702fe11c408c81c5898a07fa0dcc76b00e306e45dd846b00d6013c03841b9977606dc0ea8069034205da0dbc59f01aa06d626281968367149429981188357009c23882888353039482880d6812b025450941a7aa3200020c7c095017905a6394800082930e84000411d86fa000206fc34b0aa10356048836a819b0f0c02d83b48163000c06b80ef0d1502960018775021900060008361014902be21c81588003069c06a80b1023a029406f800105820f0c0ad80cd029202bc542415b82ce036ca4440af80020b0406a80df0b6a02940b1805d031e072a000c0df01aa02c4052800106a22a140178763244640d41ca400181aa069c06f80a50a9a047405880af02c6072c259815f075a000403e80830a86089c06382d3160e20e444887af02b605a206fc1a701aa02c4048805b01be0b041f7802e82d30e5494d95b502d1069e32580d501621bec08e80af014a058c06884c511360b041a8834f150a20e40d384cb01be1e1c1ca859d0a9e06cc3cf888526d225cc15a81f10eea1dc4025905b10162d443018066834f0354119418f87c6059c06d8531291104760c7839500de000c06a80b1014a058c37d81a7150a0af415f8775107204f408e87631c6d069e00180a513f6069a0c7c0d5014a063c06f807501221d8c81a418f805e035405880a50a2e1d8c160903500ea016a09ccc01004503d613e881881ab02940b181cb005e02940b1815f2b260fcc41c80c90ace0e52052c0d5014a50a405840a5814a03d4542873b00ba035409c86430c961dc40bbc085000504e606a80a5105a072406680f5031e04e406a8177026a06a209cc0d5014a20b41ca853f150a165439d8557005e1d8c09c8487288e0b0433c924d01bd06a639d80d5014a20b42ab859d0a2230e40178763090e173416084cb0ac103d607a80cd01aa02940e4882c81eb0af4b6f802e814b03542da81d1014a000c07a81a78eea20e207ac0f5150a50a4058831f005d0296a1481a7072a029407a8a85015e02c40c0802f063e20e438d88810daa140c0fb85750ccd069e05280f5150a3f3c436885f285202c4b7186e5107101ee03d822683230afc1c8417b80061dd20bbc55315dd05be398802e82db039429b406d82ba00a4072806c82cf036c8da41598786125a0a6c24d011d052e2968b8a828b16b41f8414385ca0dba09dc445032104a644f84a282470094225412181ea029208fc3fd09b1046e1fe83e681af10c406b41198852035a08ac42b01ad044e20d80d68203107406b40ff87a6035a07ec3d701ad03de20980d68107020c06b40ef8c9a035a076c64f01ad03a621380d680f701ec06b40818102035a072c3f501ad038e0d1850e81bf2e8c0068a8881ab283c00689d8819b157457340c3944200344f040b382de28a2058c2ff175902be1838958814f0fdc8c040a58b6a074204fc59d001a0c6c36f812c8123133c06b408f86e2008a046c4bd0aa215942e5870b1031022e07e860880130854293800920fe125c06b808b056e080c0ff408b8afa15ec66f8ce308020ca2043c0590511003e21680d7010e022c0078d80811710042048d7e810f10b404380d681131004203800080ef06e403b40879e1a360c2018f0880ef06ec0de854280d70254403800280d3086c0014063a72a000a018c4b3097e00c40068bda80bf176412c883c80b30854001404f841a000a017c059001a018c5f9804f060a1bec3b1805f09de01a406d8b310392035c513864b11360d241a7815f236a0eb45bd923d0aea160c1ea8523249a2f8403b80af005e346c41e406980b200340318bf3009e017c27787630b860164256818b001a018c5f9804f00be13bc3b183050df62f8425f80af00d2035c2a4864b00ee072c03583c927e2502c08786d5221e4414386406b80b200340318bf3009e1d8c03b859d00be13bc5f084bf015e01a4052806b01ae192c49c8455010e05ec09a8c7b0a5e53bc833821e810f4fc44a4906120ce0afc2d3407780b200340318bf3009e1d8c02f84ef17c2) (ReplayFast.packedGroup 6 0x27c056849f013604fc08d8461003602ee15e82bf0b960bf200dc12500ea06fc5a8801b00ce02ec99a409b815a127c07181f1005e075c02e83c90122016c06f812d026e517433c809a81bf0af407880230cf2037c16d40f184f20e42064c103025a145c09b40ad80ba07c405680c9005e075c0b086df01e2073c07f40f1805e075c36f80f5103212fc09640c9815a038c02e862900a607c436a947d019203fc0eb8161005e52540118679025a0b6c13e82bd01bf037c105839081934a3c09f8a35019103963258564815b07c437781f100ba03c407181cb24e618a4029811b020a027c2d6802f03ae0b2c0ef8763021a0504105821101ae057c7f480ad01ca150c03b82a508ba07e20a0c6df02c216e2078c02f03ae083c10a821302c21bbc1f286df01e102b63a9801f815a007c35e86b50ec104163148053013e48142f440f7850a023a071c76b03e20174003821106ce05840eb408d878a1ae417e405d80ba07c401781d70dbe1dac1bd81f10dde01740f88629250e02ec947876b000e01749d2805d011a014c16581df123e10540ce81d080bb02342d681f1005e075c314805300ba0b2c36f80e302361314325810521ca05cc07b8fae820b192c2628629251e4e142b240f78c724e12071c1f1011a167c314805300ba03fc04280d50dde1d8ca89810d0b3e16b402986290596050418c8105215a1614040843b01c502361ac822b0c52014c09f805d059602342a580f7040d03c67ab80f11de902360f8862900a60174017813f045608cc0fd81d70dbe16e42eb834d077a076c0464233810a544a115c62900a604fc04288e6844b1a9c0814207931e1d8a101c28b00010806152887e83f3424c14741f78b161d8a0f7c4c709660192006c00d06390776006824682c300340b041db801a0ee20ecc00d04fd075e00683be8363003426941a5801a27320bac00d13610576006839a828f0034433413d801a23ca09bc00d153104ce0068a9c825b003454b4125801a276a081c00d154103ee0068a4e8167077c2648290815b007c17b86b30ee502a614b829f057e1f2411886b1112902860f181e1113e22f4000409f8732153c08d409786d200ba040c5e10bda068c04082710ec50206006802f077e4a3c0dc405d806e154c08d4035801a2a842078a98802f218c2eb400d80ba000404f80170142167c040800d288a1bbc01a802f0a7e471c26e859506f6205445188ad028e216421a84ed0792172c8ce8b3c80bb005c04085b500ba509c04f80970102003409e80ad021a1bbc01a802f117e02a450090fb075208dc3f7885115b240b48fd82bf292d027e00b8097010202b404f80b320c20e94367810e8167005c05080fb0c96153c081882b0165040e0818017019203ea087c3a91035040e07d84df002e02842cf85ad0102153c9c28639251e040c0b9933481f7137c00b80a10b3e16b404080ad021a027c8aa854f034606c40ae94ad01f641c42c588bb0396055409940fb802e02840ae80ff0122027c04080ad021a153c415828102f204941d581ca813f005c050802f0002027c0d888d902b9027e01780010e3e166c00b80a10a9e139c2cf84450c96152404f86012b56550c41583dd0c4e008c36a87a7105219cc48b83c103ae251437e86f92579027e0408001002e0284017854f09be167c2d680fb270a18e42f6928f074a043c0819335013e134207dc0170193192c05940ad802e020428940a1802e02842ce854f010216b4006802f1272032433c80ad025a517401188ad178a52ac3e08bc6815b03240178679015903260408017014216742a781a30b6a017408680c900465254ad585e68193020400b85b5001a2dcc02e802f014219c407d80c9285206941f9912115ed032600b80812852032207dc017014216742a784df012e16b411b83a901f604a4382906b02e903ee9a49325052102b600b80a10b3a153c04085ad004652ac5e29061020a4cea050c081001a00bc0508b730cf200340408b77002e16d402e813728522802050c02f0102005c2da838f0dde00d445f94290279025e0ed802f0cf6000c03780ad012e005c15d80ad010200bc33d80230ffa4cf400681b1288a174c0388826812f0aec262864b01f6546caf74081802e02840568003005e01bc04082bb098a07641c888ed0daa08340878096810302840018081035f02140e541ad810a06b20b5c16b0d9e07f2050c0a1057e07c40d7808529e506be04081ca83170f0c02d80af053e1bd2050c0a10102062c09a81ca8317028400b802f27e20f2483086d5098a45440c540a1810207bc00680a113da0d6c15f81f115f600bcac78af7035e043c0c941af8102003448985a9232e0c4c323800083270f64110418b9152471c0b440b3898a1592050c1f1005e07bc00680352b1e028408780b3143e0d6c2a382bf07be0fa4013816d0b4d02ce01780a1021e077401a86dd03e2062c59e800101660d6c1ef81928167191c059418b805e028408781f101460ec41aa83de814300d436e864b098a166c0c590fb0142214442b885b0a32145481688350f8606bc6b8848c832700bc36e83b101462cf40c940b383de02cc262864b0e5205ec000806f22364ff4417964c83df02045a441ed8a1a008a0f5c3a9000107a62cf81e58ec603520edc3730271076600180ad0576556c037826e839f131440c41b181fe)))) (q (q (ReplayFast.packedGroup 6 0x1ef400182150059002e008800b0576162402a8011041e02843de8071119101561078011004301c444a400b8016008413b8039008705a40eb403980220b9427d855b089e0b9c30c90710cd500860ad8011004200e4045800b004e185c34082e50086052408e4043834604c4624403980420b94008801b08ea18740408128804305fc0eb401780221622005c039002e0044010826d003611d410a810512c201ac02a800b198e07040e885ad0b3e34ac19d85c9025e196a01cc0170ce2190c15a86c51106311401c860b005d00e604881d1002e099c01c93cd0d02185c0eb8763012604049c283990396010c1c38135065d010e0fb850f09c6010c02a81fd02aa015a048c01704ce00e40728762807300440cb402182b60a2200bc01108f2006c0ad8290802b0e6408c40118042127c00a84cb0122004404d8125026e03442b18103176e03ea008c01100420054048849f021211a42659579057e00bc00e8038802b00540ea817911cd0056008802108d204240ea9463005e1dac00b835b00290426010805280030424000409f813e0002056c35d0159043e0878000827f0d74396413184ca000205fc0bf000104be8aa800082170d74085412985ba0002091c129000100ce0198000823f0d740ae411798360002080ccc1000103c61ae87b081cb22c400040dd8bf20002069c35d2cd1032e793800080af015c00040b590f20002055c35d0619029e0cd80008143090c000409786ba067a049c727000101ee0cc800080d70e0c00040678702000202ac0b50001010e16c80008073010c09b8039024a01d41c6403987da051c065965b006b50a4081401180420044341838b002200840fa4011802200d401c820900420afc1884039802200d40ea80550072047c04280068073075c010805303a2075458880db141a3f6c1888007057209e40bc803880ab00d40108053014200440e881d500aa047c21c80db014e283415c868b01b63f6c0a9839d06b605ac113405583aa0744050805502a60084029807b11020b541ea81310d160ae4332405586ae075201ac76b0023008424f80110b960afc4754011802201ac0108671099602442cf8053057e00f4017864b003a04040eb87cf00021c7c01a8043857a0bf201ac125026e00d42b186a101f5007601781790302518c00a801783ae1bbc0dc4015857e07c40c9401180d655e40084013803a07dc828401180421a04048801503ee019c008852709c61a2c2d58640802302442e280210d0200540fb85ad01be011402a82bf0b3e416c02180130022019c3b1864b04420d2404980172766075a049c0910c9600843408671099616b424f86d5291a330c8af872308321a440c2853703860632033c02101220afc00a85c50b3e16b410a821d045a08e40338919270a037c82d8cc280d7008404685cb00d5023610a821b052501ae15f808d0045005600e801516a1017e06e865b003a07da02ac021046e0afc1164021800601ac10a80970ce20084055805500bd01ae04b8021015603c40e680558c96024402a402180d611ac05580d3000602ac23588f507b6284c04980210b96199c0e840ab809e039423580ab022e079c3b481d502ee047c3dd81d082371d8c0f3411781ca11ac055811681cb02ac03882908157025c055876301564f34231846701ca000417584570ce20a5414c82b5093e1134a8b80910a521bdc32591ff0a9245841a488b3064a075a072c2eb0ffa0a5414c829706ba000c3d88217013a02ec174822f055e50a423f818926e902ae14c8297012e11ac3fe845105d61804055820501c902ae00183c7032a0db43a183a3042e02ac17493d881cb025c33187bd05d6115c2338295052e127c08d8199141a075407280908237072c0e885ad23fe21c418b81d680bf0aec02f846b1e2d017e1b289b300bd044e2288894821b0bf41e286bd032d04261d38199177a1ba2082c56f0af211da080c1610dbe553a07ac3990229019e05d81430086075c07980670bdd03ce46080ba81e3185c34784510059037e8288b50814b1a241418064813f22c40e84047857e014c06f801b0096027c1558a0305621dfc078804701e602940c640f380a61d8c2fd82fc808f011c9c59395043a03cc08080f50afe0d1c0eb40f589be13f451a928f274e0414191409f875a027a078c053003d027e02980df01e2027c023811b035d027e00d809f0542014c00c40f180a6006c07880f503560a8400c40f5803603c4029810901ea07b2084c289269e0ab207ac273054205c2078c05301be006c07883cb003603c41448237047200f4149805301be012c00f845b0b42011c26f821d020203d4b3481090c061bcc14393a70b09042626f85b10b164144849812f021903d610e81010b42011c26f80f521490416084863907f503d61d786030de60ddc08582ce81e3014c06f801b009603c40d58471046e03d42e7410189e613d405d40f5843a02dc19380470c061bcc08580f50e0601e40e540f58246478416f80810a1d03c60238e3b02da0ab2071c58b03a5037e310861b0b9d014e02981010226006c15f8222813f009c84d828880a7006c029809f11bd02ee450832d03ad00e64528038815b057407d404d8526009c026818e813f00bc00d80bb057e13c409686790046188409f804d0795026e15e819080a70afc278401b8c52014c0f8805d01c6) (q (ReplayFast.packedGroup 6 0xa6000942a804f00041e5402580023002010c0010d11007e0009662803b00040d8401b80025afa00cc0012955005e00094a6802b0004a4c4013800238ea008c001272d003e0008684801700040964009800230041b440078002131424f80070396033c01840078002131425f84c70d1204b415e8031093e072419f80071fc200041cc83c3025a0ef480c80852a260d340ab80f501ae07ec0eb8a39029e50aa003c001098a12fc2638689019a00c2001c719005d000600880070006002400580010036021414040018012002c042800b0002000c00380110502011c1a282bf02e100260e58003057e00040018009008e006c1a2801110fd0026007876b00060afc0048001002221fc000800700220d1400f4009802207240038009001600ec140400b800e0044262864b05ed00260018011000211e4340800f0d0600f40fb85c9039204142d9800901d6011406f400980020044007859f08ee10e42c08105000e00640a5801e8003001c0048011000211c404740018012000c003801d050a088c001801d050a19c40058691005e001c008844500de0004262864b2c123e7474888850e2201ca000c00f0016004c3a5801d002e16b40008003002a40f434186a30e9e002405b80b9000e00441cc81a9006600840128bbd0376025a010c003016e02e4000801d0d06002c00986a3002e16b4008800707320054007874f035200cc3a5903d050a1a9c03b81cb0216034c0c0849927e20c02009c01d0042003c00b8009000e00540098222802b001c0088527038a0052009c00304e61a0c004800b0042049c00b80010b5a172400980270052124c15440298042005c0088009000602e4003801511562d42013c0170b92000c1398683000216b40058009016e17c435482a903ee1c0c31f923b00bd007600480070022023a000c00b054e0a8c0048003016e02e400380110042009c1118221035600740c081cb000206f401480d9277900a600b85ad0016001c008863f002a131409f81ff2079007600582a3001200840d580070006088c00b859f0ea60ecc00e81ca804300240018007002203da00bc76b001f002400380110219002e0038011003e002615f8003801201c4004800f0992002c001807d0106083410b8011002e2254089829505d618844b0802100ae0374033810701750086008800f0012000c1068017022618844b0889505d6002c0418085042e03c404e80f3028a075200bc01100160024001820d000e02a4057800f1022085c00b82310d621f2403093bd0c4206ccaa040178022002c0048003041a001c054800f099201f40418085052a114431081b30a86072a007c0090022000c10680070299002e004804f098a001c00882f7001213140088021001200440058089042e0f2432484c5000e0a5c14c855b0b0e1dec453877309aa00fc9ec82eb089d002e262800b00120a6400380110f121914453400b8022225446784710f1100260088007011e002c00882bb000e11c40078041012a002c00882bb000e11c4007804108e62044004824b094e227412482ef112e13dc00c83c3277a1d2c00b4019800e004400a876a8013002c00882bb000e11c4007804108be11cc2648821274e002432f80179ade284a005c0070022023c008800b09820804144400b800e004400f4007800e0d640e58007043a086400584c5002e0af401581248017001c10e80030016167c2d68213043203bc076839901aa1d8c008804b0766006415482ab0356009c14481bb0e960454293903c80330ecc00881e10472038c1528171017201b2005c1d506b2001e014802d00aa002c48e8006801700e402a8133098e00bc00880292c5621ac622800b00060afc01681d102a61c7c0c380eb00321164b0880490d3a143202ac039005a00a400180110aae0154262800d050602bc1e182a5022a006c0c581aa80ab00e4005802d005200440a38003057e03ac00c80550c6a50a408f4055857e0a9c254821f25ce07b201cc0290006004415e8039057e162201cc02d0052004422284c70966131401b803900aa1da40f786a701490156014805900aa0f9202cc02d0392131400582bd01ce015420b90ed0316076202ac029069a05ec0eb403980224814003402d8052004401681b7000d00b60148003057e00443b181cb0f7600b4006803903ae058427d40398052000c15f81f1043d00b600882bd0b12105c2598351018500a60168055042a018c15d821b00960af409e8059098a00e40eb802d279a247403f8079005213940a8857f025618e419083228053071c014406380b2131410d801680b300b404280558ec646340e5402d802200b40748085240a0752016c011036900ae0088c188017004400584c5005600b402a863700b2018c2d9807b017e0484101857b2021018e0e8805500c600ac008800b098a0f0c21c92ef005a02d402c81e480c7002c015802d00aa016426281e903dd016626280110b620394049810f03d61a9c0f180b500d607bc2be8581014e03541cc81cb0e9e0554091870301fa11da02ac00b098a12cc0088445098e02942cf80d5034e1d8a016c15b0057002c016850500aa000c10a802a80ab01c40168505098a004423c80ff00c500b601680870022131401680550ffa185c059821b041e046c08b85230a6202c202ac291041e0a3a016c02d00e20164013402d80d2) (ReplayFast.packedGroup 5 0x48f40eb4013801a058c99681ca801b1a44003800d0006487445b885f10661ecc00985c100b601d444c816513322b4a009c56d01f6000c90e88b71066036c0068013002b16040b3401382b2125c03a83eb0919003600384b70732003424f873b005e19e43b185cd206a15c456982410d220d02004c0010266165c25d85bd10d631149868597097616f44358c4500125174021400f8cf2009415d80c100e23c7a005c00f001600ba007c02f001e1b7c1aa81d6802305d42de940b0265003e00780110c2e084c10c80268023006400384bf00223f0c7d7876a8023009415f800f00220a243388019002a004c15284e901c2209a009c691000e12fc7918f130d82222c84f85cb0025004600384bf001e006431182111366004413182ad05560824a3085cb0d663f2200ac5d30d661d92009c0012bf204ca007c00f00320312007c0070032003c25b8013014619c425b8b23004a014ca05800115a5004e00c8818801f006c0178597003a211c4498017004a09cc00a80a30ce200641a4804b001e1884a058013093e016c0008ad3026e10dc39b87170e3e02fc07d950f0a2a4b22009c281002612fc75d8e951dc238845088fa08037005c00a802500350076622867102dd006e025801a803300bc003867906aa0064011400b8222001e00580018002001c15e803b032100060ea81d10042131c01d82bd005a000429c80370aa6060c0be85bf0c96007c436881d05ae1a4400e834d03ae07c42a386d5135e49f43b4860d006500760ea80370c96008426382bd081a0e4c00e4001805a07540e88021098e00ec15e8545275621d443787a5110e00041a681d70062190c40e86c30ce200a403791b7011900a63488153147207c443980291d1e00cc4d7876880673a5c6d596431d7900c60ea81d100020d340eb803b03e20d2401084c7275621bc443886d106600b415e8031006600f406b81a10c961da469c898e807b131c9d588750f4a0af4037808501f2068406387f90ed100ce1f5803300de12340424033857e08a2018c69122f20afc0d640018042131c9d5886f110e00b40ea803b057a10341c9801d0c86192c042828100ba011c34886c10ce20afc000401da75621bc443886d10be151440e86c30e261a4437b86fb0ebe0072016c03b057e00cc01883c303a200ec02981d5006e021404c8643057a00842638153275621bc44386c30d2232dc2a2881d0ce200b402881d6805b07c451c802d052500ee004802e80430d8c01082bd234607ca010c021005e04ec01d81f307de019406581d08077056c04f40018002013201cc001019100ce00088de8063000426b402d800202f2015c0010271))) (q (ReplayFast.packedGroup 3 0x4ff407d400f800e00bc45189748013001c001802f0cf200ac2cb873b001a049400481c9028e02b425f93fd03ba526c434903500a60042001c007000600340928013097e155c39d86fb005e1d8c33c859707de003c09b815b077a1afc34880470022511ca4d85490726016c05a85cc8023001c2cb86d50021000e0018007001a0494009814710d22114284813710de221c4358c45077a25cc0b481d7005e001c33c85970dbe1cba009c013000d00360b1800d03a9004e004802e801b001c39d800d034a00bc33c803906822b4a006c163001a004c02d81cb01b6005c00a849c802f058c0e585330a621bec44d8161075a) (q (ReplayFast.packedGroup 2 0x892004c0090ed90016003800302061c14017867900260e64006800502ae263c80a9259097e05d400785cb1ff50016003800d00260e640018103005e19e438285b1097e072c0af90150a6e49640ba80050b96003e3738d3a801b14cc001810300165502004c0350007003409280030e7600243b4800f0392) (ReplayFast.packedGroup 1 0x40038003020600140048133001a00bc00586792b1e00ac569859d0a9e069c023875b0a0202aca05400d800e0014348800d026e1e14017400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37780 : (runProg 6 (evenMask 217) (s37780,get4 s37780 0) p37780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  intro h8 h16 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z4981 u96 96),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1849,Z5795,Z1849,Z1849⟩,⟨Z2522,(R Z7036 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z182,Z3826,Z182,Z182⟩,⟨Z1138,(R (R Z5125 u78 78) u126 126),Z1138,Z1138⟩,⟨Z1996,Z6190,Z1996,Z1996⟩,⟨Z2770,(R Z7454 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z414 1),(R Z4168 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,(R Z5276 u96 96),Z1335,Z1335⟩,⟨Z2203,(R Z6532 u64 64),Z2203,Z2203⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7658 u30 30),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4571 u96 96),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1515,Z5618,Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z6823,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R Z7785 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1037 u83 83) 84),(R Z5014 u96 96),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨Z1880,(R Z5837 u126 126),Z1880,Z1880⟩,⟨(R u113 Z2554 113),Z7161,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R u87 Z1188 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,Z6318,Z2050,Z2050⟩,⟨Z2830,(R (R Z7492 u30 30) u83 83),Z2830,Z2830⟩⟩,⟨⟨Z478,(R Z4245 u126 126),Z478,Z478⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R Z6586 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),(R Z7686 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4628,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5708 u96 96),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2360 109),Z6863,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,Z7821,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1082 87),(R Z5045 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1931 109),(R Z5994 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2626 u83 83),Z7251,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4050 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1254,(R Z5178 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2066 56),Z6402,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7563 u64 64) u83 83),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4428,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1409 91),(R (R Z5471 u96 96) u126 126),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2246 43),(R Z6669 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3234 u64 64),(R Z7736 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4688 u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5737,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2476 80),Z6942,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3456,(R Z7847 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1122,(R Z5091 u78 78),Z1122,Z1122⟩,⟨Z1980,Z6089,Z1980,Z1980⟩,⟨(R u113 Z2713 113),(R (R Z7402 u30 30) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4122 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1299,Z5242,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6469,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2960 60),Z7621,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4532,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1489 u30 30),(R Z5508 u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2301 45),(R Z6739 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,(R Z7768 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4914 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R (R Z5766 u96 96) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z6999,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z962 u23 23) u27 27),Z4985,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1856,Z5802,Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R Z7098 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1142,(R Z5140 u78 78),Z1142,Z1142⟩,⟨Z2021,Z6218,Z2021,Z2021⟩,⟨(R Z2783 u120 120),(R Z7458 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4184 u78 78) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5284,Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z6550,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 Z3061 60),Z7668,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z618,(R Z4586 u96 96),Z618,Z618⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5630 u126 126),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2330 45),(R Z6839 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3341,(R Z7789 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1041 84),(R Z5020 u96 96),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1884,(R Z5845 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R Z7193 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3876,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u87 (R Z1195 u83 83) 87),(R Z5160 u78 78),(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨Z2054,Z6334,Z2054,Z2054⟩,⟨(R Z2834 u120 120),(R (R Z7522 u30 30) u83 83),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z485,Z4328,Z485,Z485⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨(R u107 Z2233 107),(R Z6595 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3150 109),(R Z7696 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4645,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1613 87),(R Z5712 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6872,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3413,(R Z7831 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R Z5058 u78 78),Z1096,Z1096⟩,⟨Z1956,Z6007,Z1956,Z1956⟩,⟨(R u56 Z2640 56),(R Z7259 u30 30),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u8 Z307 8),Z4080,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1276 u27 27),(R Z5186 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2076,(R Z6416 u30 30),Z2076,Z2076⟩,⟨(R u49 Z2902 49),(R Z7579 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4440,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R Z5479 u126 126),Z1413,Z1413⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6690,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3238,(R (R Z7740 u30 30) u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u80 Z810 80),(R Z4704 u126 126),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1731,(R Z5745 u126 126),Z1731,Z1731⟩,⟨(R u80 Z2480 80),(R Z6962 u30 30),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3463,(R Z7852 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1126,(R Z5095 u78 78),Z1126,Z1126⟩,⟨Z1984,Z6102,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z7419,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4137 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1310,Z5259,Z1310,Z1310⟩,⟨Z2172,Z6486,Z2172,Z2172⟩,⟨Z2992,(R Z7632 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R Z586 u16 16),Z4552,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,Z5602,Z1495,Z1495⟩,⟨(R u45 Z2310 45),Z6758,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7772 u30 30),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4924,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1782,(R (R Z5772 u96 96) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R Z7003 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),Z5003,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1863,(R Z5816 u126 126),Z1863,Z1863⟩,⟨(R u49 Z2530 49),(R Z7128 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5146 u78 78) u126 126),Z1146,Z1146⟩,⟨Z2038,(R Z6294 u83 83),Z2038,Z2038⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨Z460,Z4212,Z460,Z460⟩,⟨Z1345,Z5292,Z1345,Z1345⟩,⟨(R u43 Z2218 43),(R Z6566 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7675,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4600,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5636 u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2334 45),(R Z6849 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R (R Z7793 u30 30) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1064 u23 23),Z5028,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1888,Z5856,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R Z7218 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3880,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u87 (R Z1199 u83 83) 87),(R Z5166 u78 78),(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨(R u8 Z2058 8),(R Z6348 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u56 Z2846 56),(R (R Z7534 u30 30) u83 83),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z499,Z4338,Z499,Z499⟩,⟨(R u91 Z1389 91),Z5458,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2238 107),Z6614,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7701 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4651,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1617 91),Z5720,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6892 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,(R Z7836 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5064 u78 78),Z1102,Z1102⟩,⟨Z1965,Z6034,Z1965,Z1965⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7264 u30 30) u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z341,Z4090,Z341,Z341⟩,⟨(R u91 Z1281 91),(R Z5212 u96 96),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R Z2096 u120 120),Z6434,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2937 113),(R Z7597 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4461 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1432 60),Z5487,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2270 107),(R Z6710 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3244,(R Z7753 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z4732 u126 126),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1756,(R Z5754 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R Z6973 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3762,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1130,(R Z5101 u78 78),Z1130,Z1130⟩,⟨Z1988,Z6126,Z1988,Z1988⟩,⟨Z2734,(R Z7433 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z372 8),(R Z4148 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1317,(R Z5266 u126 126),Z1317,Z1317⟩,⟨Z2178,(R Z6498 u30 30),Z2178,Z2178⟩,⟨(R Z2996 u124 124),Z7647,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4562 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1499,(R Z5608 u96 96),Z1499,Z1499⟩,⟨(R u109 Z2315 109),Z6787,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,(R Z7777 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z920 84),(R Z4935 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u107 Z1815 107),(R Z5778 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R Z7007 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1033 84),(R Z5010 u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1870,Z5823,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R Z7141 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1178 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2046,(R Z6313 u30 30),Z2046,Z2046⟩,⟨(R u56 Z2795 56),(R Z7482 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z472,Z4229,Z472,Z472⟩,⟨Z1349,(R Z5301 u126 126),Z1349,Z1349⟩,⟨(R u43 Z2224 43),(R Z6580 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3108 45),Z7679,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z660 109),Z4624,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1582,Z5642,Z1582,Z1582⟩,⟨(R u45 Z2338 45),(R Z6853 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3388,(R Z7807 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1071 87),Z5036,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1918 109),(R Z5974 u83 83),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z7239 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨(R u56 Z1216 56),(R Z5172 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u8 Z2062 8),(R (R Z6366 u30 30) u83 83),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u56 Z2853 56),(R (R (R Z7538 u30 30) u64 64) u83 83),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4352,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1398 91),(R Z5465 u96 96),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨Z2242,Z6654,Z2242,Z2242⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7732 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z751 80),Z4672,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5730 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z6933,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3451,(R Z7841 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z5068 u78 78),Z1111,Z1111⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R Z7286 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z345 87),Z4104,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1287,(R Z5237 u96 96),Z1287,Z1287⟩,⟨(R (R Z2100 u72 72) u120 120),Z6454,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u60 Z2949 60),(R Z7601 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4514 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 (R u84 Z1447 84) 91),(R Z5497 u126 126),(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u107 Z2277 107),(R Z6722 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3258,(R Z7758 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5760 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2496 49),(R Z6983 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3767,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1134,(R Z5119 u78 78),Z1134,Z1134⟩,⟨Z1992,Z6174,Z1992,Z1992⟩,⟨(R u56 Z2748 56),(R Z7444 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4160 u78 78),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1327,(R Z5270 u96 96),Z1327,Z1327⟩,⟨Z2198,Z6518,Z2198,Z2198⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7654 u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4567 u96 96),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1509,(R Z5612 u96 96),Z1509,Z1509⟩,⟨(R u109 Z2322 109),(R Z6809 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R (R Z7781 u30 30) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z924 84),Z4960,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u107 Z1828 107),Z5789,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z7025,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z4982,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1850,Z5796,Z1850,Z1850⟩,⟨(R u49 Z2523 49),(R Z7044 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3827,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1139,(R Z5126 u78 78),Z1139,Z1139⟩,⟨Z2017,Z6194,Z2017,Z2017⟩,⟨Z2779,(R Z7455 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),(R Z4170 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1338,Z5279,Z1338,Z1338⟩,⟨Z2204,(R Z6534 u30 30),Z2204,Z2204⟩,⟨(R u107 Z3042 107),(R (R Z7659 u30 30) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4572 u96 96),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1516,(R Z5623 u126 126),Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z6824,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3333,(R (R Z7786 u30 30) u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),(R Z5015 u96 96),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨Z1881,Z5838,Z1881,Z1881⟩,⟨(R u113 Z2555 113),(R Z7166 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u87 Z1189 87),(R Z5157 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,Z6322,Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R (R Z7503 u30 30) u83 83),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z480,(R Z4248 u126 126),Z480,Z480⟩,⟨Z1354,(R Z5433 u96 96),Z1354,Z1354⟩,⟨(R u107 Z2229 107),(R Z6588 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R Z7687 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4632,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1610 91),(R Z5709 u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6869,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3397,(R Z7822 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1083 87),Z5046,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1939,(R Z5996 u30 30),Z1939,Z1939⟩,⟨Z2628,Z7255,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),(R Z4052 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1260,(R (R Z5181 u78 78) u126 126),Z1260,Z1260⟩,⟨(R u8 Z2067 8),Z6406,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7569 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4430 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 (R Z1410 u83 83) 91),(R Z5472 u96 96),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u43 Z2247 43),(R Z6672 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3235 u64 64),(R Z7737 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z762,Z4689,Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5738,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2477 80),(R Z6945 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3458,(R Z7848 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1123,(R (R Z5092 u78 78) u96 96),Z1123,Z1123⟩,⟨Z1981,Z6094,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R (R Z7410 u64 64) u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4124 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1305,(R Z5245 u126 126),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6470,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2962 60),(R Z7622 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R Z1491 u30 30),(R Z5598 u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2306 45),Z6742,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R Z7769 u30 30),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5767 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R Z7000 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1026 84),(R Z4989 u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1858,(R Z5805 u126 126),Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R Z7109 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,(R Z5141 u78 78),Z1143,Z1143⟩,⟨Z2022,Z6222,Z2022,Z2022⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7459 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4186 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1342,Z5286,Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z6554,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 Z3067 60),(R Z7672 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4588 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1567 u96 96) u126 126),Z5631,(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 Z2331 45),Z6842,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R (R Z7790 u30 30) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z1042,Z5022,Z1042,Z1042⟩,⟨Z1885,Z5846,Z1885,Z1885⟩,⟨Z2575,Z7196,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z259 8),Z3877,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u87 (R Z1196 u83 83) 87),(R (R Z5163 u78 78) u126 126),(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨(R u56 Z2055 56),Z6338,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2841 56),(R (R Z7531 u30 30) u83 83),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z488,(R Z4330 u96 96),Z488,Z488⟩,⟨Z1358,(R Z5441 u126 126),Z1358,Z1358⟩,⟨(R u107 Z2234 107),(R (R Z6597 u30 30) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3151 109),(R Z7698 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4647,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1614,(R (R Z5715 u96 96) u126 126),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3417,Z7833,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,(R Z5060 u78 78),Z1098,Z1098⟩,⟨Z1959,Z6008,Z1959,Z1959⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7260 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4082 u96 96),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1278 u27 27),(R (R Z5192 u78 78) u126 126),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2077,Z6422,Z2077,Z2077⟩,⟨(R u113 Z2921 113),(R Z7588 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4444,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1425,Z5480,Z1425,Z1425⟩,⟨(R u43 Z2251 43),Z6694,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3239,Z7742,Z3239,Z3239⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),Z4706,(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96)⟩,⟨Z1742,Z5746,Z1742,Z1742⟩,⟨(R u80 Z2481 80),Z6967,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z5096 u78 78),Z1127,Z1127⟩,⟨Z1985,Z6110,Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R Z7422 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4138 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1311,Z5260,Z1311,Z1311⟩,⟨Z2175,(R Z6490 u64 64),Z2175,Z2175⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7634 u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4554 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1496,Z5603,Z1496,Z1496⟩,⟨(R u45 Z2311 45),Z6762,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R Z7773 u30 30),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z906 u20 20),Z4926,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1784,(R Z5773 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2511 113),(R Z7004 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),Z5004,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1866,Z5817,Z1866,Z1866⟩,⟨(R u49 Z2531 49),(R Z7138 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3859,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1147,(R Z5147 u78 78),Z1147,Z1147⟩,⟨Z2041,Z6298,Z2041,Z2041⟩,⟨(R u56 Z2789 56),Z7475,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z469,(R Z4214 u96 96),Z469,Z469⟩,⟨Z1346,Z5293,Z1346,Z1346⟩,⟨(R u43 Z2221 43),(R Z6568 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7676,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4604,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z5637,Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z6850 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,(R Z7794 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1065 u23 23),Z5030,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1889,(R Z5862 u126 126),Z1889,Z1889⟩,⟨(R u49 Z2590 49),(R Z7229 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u87 (R Z1200 u83 83) 87),(R Z5167 u78 78),(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R Z6350 u83 83),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u56 Z2847 56),(R (R Z7535 u30 30) u83 83),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z500,Z4339,Z500,Z500⟩,⟨(R u91 Z1390 91),(R Z5462 u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2239 107),Z6630,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7703 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4652,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5723 u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6895,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7837,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5065 u78 78),Z1105,Z1105⟩,⟨Z1967,Z6050,Z1967,Z1967⟩,⟨Z2681,Z7280,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z342 87),Z4092,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1283 91),Z5216,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R Z2097 u72 72),Z6438,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2942,(R Z7598 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R Z4462 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1434 u20 20) u27 27),Z5488,(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u107 Z2272 107),(R Z6712 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3246,Z7754,Z3246,Z3246⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u96 96),(R Z4904 u78 78),(R (R u80 (R Z828 u72 72) 80) u96 96),(R (R u80 (R Z828 u72 72) 80) u96 96)⟩,⟨Z1768,(R Z5755 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2492 49),Z6976,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3763,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1131,(R Z5116 u78 78),Z1131,Z1131⟩,⟨Z1989,Z6130,Z1989,Z1989⟩,⟨(R u56 Z2736 56),(R Z7435 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4150 u78 78) u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1321,Z5267,Z1321,Z1321⟩,⟨Z2195,Z6506,Z2195,Z2195⟩,⟨(R Z2997 u126 126),Z7648,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4564 u96 96),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1500,(R Z5609 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R Z6792 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R Z7778 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z921 84),Z4936,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1818 107),(R (R Z5781 u96 96) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1034 84),Z5011,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1875,(R Z5826 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R Z7142 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1182 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2047,(R Z6314 u30 30),Z2047,Z2047⟩,⟨Z2827,Z7483,Z2827,Z2827⟩⟩,⟨⟨Z474,Z4231,Z474,Z474⟩,⟨Z1350,Z5302,Z1350,Z1350⟩,⟨(R u43 Z2225 43),(R Z6581 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3111 45),(R Z7681 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z663 109),Z4625,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,(R Z5645 u126 126),Z1588,Z1588⟩,⟨(R u45 Z2339 45),(R Z6854 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3392,(R Z7814 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1072 87),(R Z5040 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1924 109),Z5978,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z7242,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3885,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5173 u78 78),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 Z2063 56),(R (R Z6368 u30 30) u83 83),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2856 56),(R Z7555 u83 83),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4362 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1399 91),(R Z5466 u96 96),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u43 Z2243 43),Z6658,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3211,(R Z7733 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z752 80),Z4673,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5731,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6934,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3452,(R Z7842 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z5071 u78 78) u126 126),Z1114,Z1114⟩,⟨Z1975,Z6078,Z1975,Z1975⟩,⟨(R u49 Z2700 49),(R Z7289 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4114 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1292 91),Z5238,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6458 u30 30),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u60 Z2957 60),(R Z7602 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4516 u96 96),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u84 Z1453 84),Z5498,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2294 u124 124),Z6724,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3260,Z7759,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4911 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z5761 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2497 49),(R Z6991 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3496⟩⟩,⟨⟨⟨Z176,Z3773,Z176,Z176⟩,⟨Z1135,(R Z5120 u78 78),Z1135,Z1135⟩,⟨Z1993,(R Z6178 u83 83),Z1993,Z1993⟩,⟨(R u56 Z2749 56),Z7447,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4162 u78 78),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1330 u30 30),(R Z5271 u96 96),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2200,Z6522,Z2200,Z2200⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7655 u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4568 u96 96),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1510,(R (R Z5615 u96 96) u126 126),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z6812,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R Z7782 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z925 84),(R Z4964 u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1833,Z5790,Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z7026 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4983,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1852,(R Z5800 u126 126),Z1852,Z1852⟩,⟨(R u49 Z2524 49),(R Z7073 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3828,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1140,(R (R Z5138 u78 78) u96 96),Z1140,Z1140⟩,⟨Z2018,(R Z6198 u30 30),Z2018,Z2018⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7456 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4172 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1339,Z5280,Z1339,Z1339⟩,⟨Z2205,(R Z6536 u30 30),Z2205,Z2205⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7666 u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z611,(R (R Z4582 u96 96) u126 126),Z611,Z611⟩,⟨Z1518,Z5624,Z1518,Z1518⟩,⟨(R u109 Z2328 109),(R Z6830 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R Z7787 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R Z5016 u96 96),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1882,(R Z5841 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2556 113),(R Z7169 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3874,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u87 Z1190 87),(R Z5158 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2052 56),Z6326,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u87 Z2832 87),(R (R Z7511 u64 64) u83 83),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z483,Z4252,Z483,Z483⟩,⟨Z1355,Z5435,Z1355,Z1355⟩,⟨(R u107 Z2230 107),(R Z6590 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R Z7688 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4642 u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1611 91),(R Z5710 u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6870,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3399,(R Z7826 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1093,(R Z5049 u126 126),Z1093,Z1093⟩,⟨Z1943,Z6005,Z1943,Z1943⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7256 u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4056,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1273,(R Z5182 u78 78),Z1273,Z1273⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6410,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7574,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z512,(R Z4432 u96 96),Z512,Z512⟩,⟨(R u91 (R Z1411 u83 83) 91),Z5473,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6678,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3236 u64 64),(R Z7738 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z764,Z4691,Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5741 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2478,(R (R Z6950 u30 30) u83 83),Z2478,Z2478⟩,⟨Z3460,(R Z7850 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1124,(R Z5093 u78 78),Z1124,Z1124⟩,⟨Z1982,(R Z6098 u64 64),Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z7411,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4130 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1307,Z5246,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6474,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R Z7626 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z573,(R Z4545 u126 126),Z573,Z573⟩,⟨Z1493,Z5599,Z1493,Z1493⟩,⟨(R u45 Z2308 45),Z6754,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),(R Z7770 u30 30),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩,⟨⟨Z883,(R (R Z4919 u78 78) u126 126),Z883,Z883⟩,⟨Z1780,(R Z5768 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R Z7001 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),Z4990,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1859,Z5806,Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z7112,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1144,(R Z5142 u78 78),Z1144,Z1144⟩,⟨Z2028,(R Z6230 u64 64),Z2028,Z2028⟩,⟨(R Z2785 u126 126),(R (R Z7460 u30 30) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨Z1343,(R Z5290 u126 126),Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z6558,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7673,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4592,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z5632,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2332 45),Z6846,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R Z7791 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1062,Z5023,Z1062,Z1062⟩,⟨Z1886,(R Z5852 u126 126),Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R Z7201 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3878,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u87 (R Z1197 u83 83) 87),(R Z5164 u78 78),(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨(R u8 Z2056 8),Z6342,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u56 Z2843 56),(R (R Z7532 u30 30) u83 83),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z489,(R Z4332 u96 96),Z489,Z489⟩,⟨Z1359,Z5442,Z1359,Z1359⟩,⟨(R u107 Z2235 107),(R (R Z6598 u30 30) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3153 u126 126),(R Z7699 u30 30),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z724,Z4648,Z724,Z724⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5716 u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6880 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3418,Z7834,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1099,(R Z5062 u78 78),Z1099,Z1099⟩,⟨Z1962,Z6014,Z1962,Z1962⟩,⟨(R u84 Z2664 84),(R Z7261 u30 30),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4084 u96 96),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1279,Z5209,Z1279,Z1279⟩,⟨Z2080,Z6426,Z2080,Z2080⟩,⟨(R u113 Z2924 113),Z7591,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4448,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1426 60),Z5482,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6698 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3241,(R Z7747 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),Z4708,(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨Z1754,(R Z5752 u126 126),Z1754,Z1754⟩,⟨Z2482,(R Z6970 u64 64),Z2482,Z2482⟩,Z3465⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3760,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1128,(R Z5097 u78 78),Z1128,Z1128⟩,⟨Z1986,(R Z6114 u83 83),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z7425 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4140 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1315,Z5261,Z1315,Z1315⟩,⟨Z2176,(R Z6492 u64 64),Z2176,Z2176⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7643 u30 30),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4556 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1497,(R Z5606 u126 126),Z1497,Z1497⟩,⟨(R u45 Z2312 45),(R Z6784 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R (R Z7775 u30 30) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z907 u20 20),(R Z4927 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u43 Z1789 43),(R Z5774 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z7005 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),Z5005,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1867,Z5818,Z1867,Z1867⟩,⟨(R u49 Z2532 49),(R Z7139 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1176 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2043,Z6306,Z2043,Z2043⟩,⟨(R u56 Z2792 56),Z7477,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z470,(R Z4216 u96 96),Z470,Z470⟩,⟨Z1347,(R Z5296 u126 126),Z1347,Z1347⟩,⟨(R u43 Z2222 43),(R Z6574 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7677 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4616 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z5638,Z1575,Z1575⟩,⟨(R u45 Z2336 45),(R Z6851 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,(R (R Z7795 u30 30) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1068 u23 23),(R Z5034 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1890,(R Z5868 u126 126),Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z7232,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z272,Z3882,Z272,Z272⟩,⟨Z1201,(R (R Z5170 u78 78) u126 126),Z1201,Z1201⟩,⟨Z2060,(R Z6358 u83 83),Z2060,Z2060⟩,⟨(R u56 Z2850 56),(R (R Z7536 u30 30) u83 83),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z501,Z4340,Z501,Z501⟩,⟨(R u91 Z1392 91),Z5463,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2240 107),Z6638,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7704 u30 30) u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4656,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,Z5724,Z1630,Z1630⟩,⟨Z2435,(R Z6908 u30 30),Z2435,Z2435⟩,⟨Z3437,Z7838,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z1107,(R Z5066 u78 78),Z1107,Z1107⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7281,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4096,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1284 91),(R Z5220 u126 126),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6442,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2946,(R Z7599 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R Z4464 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 (R u84 Z1441 84) 91),(R Z5492 u126 126),(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u107 Z2273 107),Z6713,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3248,Z7755,Z3248,Z3248⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),(R Z4906 u78 78),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96)⟩,⟨Z1769,(R Z5756 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2493 49),Z6978,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3764,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1132,(R (R Z5117 u78 78) u96 96),Z1132,Z1132⟩,⟨Z1990,(R Z6134 u30 30),Z1990,Z1990⟩,⟨Z2744,Z7438,Z2744,Z2744⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4152 u78 78) u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1322,(R Z5268 u96 96),Z1322,Z1322⟩,⟨Z2196,Z6510,Z2196,Z2196⟩,⟨(R (R Z2998 u124 124) u126 126),Z7650,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z594,(R Z4565 u96 96),Z594,Z594⟩,⟨Z1501,(R Z5610 u96 96),Z1501,Z1501⟩,⟨(R u109 Z2317 109),(R (R Z6797 u30 30) u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R Z7779 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z922 84),(R Z4956 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1819 107),(R Z5782 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z7015 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1035 84),(R Z5012 u96 96),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1876,Z5827,Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R Z7143 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1183 87),(R (R Z5152 u78 78) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2048,(R Z6315 u30 30),Z2048,Z2048⟩,⟨(R u87 Z2828 87),(R Z7485 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z475,Z4232,Z475,Z475⟩,⟨Z1351,(R Z5305 u126 126),Z1351,Z1351⟩,⟨(R u107 Z2226 107),(R Z6582 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3113 45),Z7682,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4626,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5646,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2356 109),(R (R Z6855 u30 30) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,Z7818,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z5041,Z1076,Z1076⟩,⟨(R u109 Z1925 109),Z5986,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),(R Z7247 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3886,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5176 u78 78) u126 126),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u8 Z2064 8),(R Z6390 u83 83),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u56 Z2859 56),(R (R Z7556 u64 64) u83 83),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4364 u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 (R Z1407 u83 83) 91),(R Z5467 u96 96),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u43 Z2244 43),Z6662,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3226,(R Z7734 u30 30),Z3226,Z3226⟩⟩,⟨⟨(R u80 Z753 80),Z4675,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5732,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6937 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3454,Z7843,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u30 30),(R Z5072 u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1976,Z6085,Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z7291 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4116 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1293 91),Z5239,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6460 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2958 60),(R Z7603 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4528,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,(R Z5501 u126 126),Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z6725,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3261,(R Z7762 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R Z5762 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R Z6992 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3774,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1136,(R Z5121 u78 78),Z1136,Z1136⟩,⟨Z1994,Z6182,Z1994,Z1994⟩,⟨(R u56 Z2750 56),(R Z7452 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z406,(R Z4164 u78 78),Z406,Z406⟩,⟨(R Z1333 u30 30),(R Z5272 u96 96),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2201,Z6526,Z2201,Z2201⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7656 u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4569 u96 96),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1513,(R Z5616 u96 96),Z1513,Z1513⟩,⟨(R u109 Z2324 109),(R Z6820 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,(R Z7783 u30 30),Z3326,Z3326⟩⟩,⟨⟨Z926,Z4965,Z926,Z926⟩,⟨Z1837,Z5791,Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z7030 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z960 u20 20) u27 27),Z4984,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1853,Z5801,Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R (R Z7086 u30 30) u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3829,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1141,(R Z5139 u78 78),Z1141,Z1141⟩,⟨Z2020,(R Z6200 u30 30),Z2020,Z2020⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7457 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4182 u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1340,(R Z5283 u126 126),Z1340,Z1340⟩,⟨Z2206,Z6546,Z2206,Z2206⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7667,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z615,(R (R Z4584 u96 96) u126 126),Z615,Z615⟩,⟨Z1550,Z5626,Z1550,Z1550⟩,⟨Z2329,Z6833,Z2329,Z2329⟩,⟨Z3339,(R Z7788 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R Z1040 u83 83) 84),(R (R Z5019 u96 96) u126 126),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨Z1883,Z5842,Z1883,Z1883⟩,⟨(R u113 Z2557 113),(R Z7172 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3875,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u87 Z1194 87),(R Z5159 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2053 8),Z6330,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2833 87),(R (R Z7513 u30 30) u83 83),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z484,Z4319,Z484,Z484⟩,⟨Z1356,Z5437,Z1356,Z1356⟩,⟨(R u107 Z2232 107),(R Z6594 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3147 109),Z7691,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4644 u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1612 87),(R Z5711 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6871,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3412,(R Z7829 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5056 u126 126),Z1095,Z1095⟩,⟨Z1955,Z6006,Z1955,Z1955⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7258 u30 30),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z300,Z4069,Z300,Z300⟩,⟨(R Z1275 u27 27),(R (R Z5185 u78 78) u126 126),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z6414 u30 30),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨Z2893,(R Z7577 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z516 43),Z4436,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5474,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u43 Z2249 43),(R Z6686 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3237,(R Z7739 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z776,Z4692,Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5742,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u80 Z2479 80),Z6959,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3462,(R Z7851 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R Z5094 u78 78),Z1125,Z1125⟩,⟨Z1983,(R Z6100 u64 64),Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z7414 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4132 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1309,(R Z5258 u96 96),Z1309,Z1309⟩,⟨Z2155,Z6476,Z2155,Z2155⟩,⟨Z2982,(R Z7629 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z579,(R Z4548 u126 126),Z579,Z579⟩,⟨Z1494,Z5601,Z1494,Z1494⟩,⟨(R u45 Z2309 45),(R Z6755 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7771 u30 30),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4920 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1781,(R Z5769 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R Z7002 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3608,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1028 84),(R Z5002 u96 96),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1862,Z5810,Z1862,Z1862⟩,⟨(R u49 Z2529 49),(R Z7117 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1145,(R Z5143 u78 78),Z1145,Z1145⟩,⟨Z2032,(R Z6232 u64 64),Z2032,Z2032⟩,⟨(R (R Z2786 u120 120) u126 126),Z7468,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨Z1344,Z5291,Z1344,Z1344⟩,⟨(R u43 Z2216 43),Z6562,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7674,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4596,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z5633,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2333 45),(R Z6848 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R Z7792 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1063 u23 23),(R Z5027 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1887,(R Z5855 u126 126),Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R (R Z7206 u30 30) u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3879,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u87 Z1198 87),(R Z5165 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u56 Z2057 56),(R Z6346 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2844 56),(R (R Z7533 u30 30) u83 83),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z495,Z4337,Z495,Z495⟩,⟨(R u91 Z1387 91),(R Z5454 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2237 107),(R (R Z6600 u30 30) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3179 u64 64),(R Z7700 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4649,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5719,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6889,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,Z7835,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R (R Z5063 u78 78) u96 96),Z1101,Z1101⟩,⟨Z1964,Z6018,Z1964,Z1964⟩,⟨(R u84 Z2670 84),(R Z7263 u30 30),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u87 Z340 87),Z4088,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1280 u27 27),Z5211,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2086,Z6430,Z2086,Z2086⟩,⟨(R u113 Z2928 113),(R Z7596 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4452,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1429 60),(R Z5486 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2269 107),(R Z6706 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3242,Z7748,Z3242,Z3242⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R Z4729 u126 126),(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1755,(R Z5753 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6972,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z1129,(R (R Z5100 u78 78) u126 126),Z1129,Z1129⟩,⟨Z1987,Z6118,Z1987,Z1987⟩,⟨Z2731,Z7430,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z369 8),(R Z4146 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2177,Z6494,Z2177,Z2177⟩,⟨(R (R Z2995 u124 124) u126 126),Z7646,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4560 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1498,Z5607,Z1498,Z1498⟩,⟨(R u109 Z2314 109),Z6786,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R Z7776 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z908,Z4931,Z908,Z908⟩,⟨(R u43 Z1801 43),(R (R Z5777 u96 96) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2513 113),(R Z7006 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1032 84),Z5006,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1869,(R Z5821 u126 126),Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z7140 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1177 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2044,Z6310,Z2044,Z2044⟩,⟨(R u56 Z2793 56),(R Z7478 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z471,Z4228,Z471,Z471⟩,⟨Z1348,Z5298,Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R Z6578 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,Z7678,Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),Z4620,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,(R Z5641 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2337 45),(R Z6852 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3378,(R (R Z7796 u30 30) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1070 87),Z5035,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1892 45),Z5962,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z7237 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3883,Z283,Z283⟩,⟨(R u8 Z1215 8),(R Z5171 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u56 Z2061 56),(R Z6362 u83 83),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2852 56),(R (R Z7537 u30 30) u83 83),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z505,Z4348,Z505,Z505⟩,⟨(R u91 Z1393 91),(R Z5464 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2241 107),(R Z6650 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3183 u30 30),(R Z7722 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z750,(R Z4668 u126 126),Z750,Z750⟩,⟨(R (R Z1647 u30 30) u64 64),Z5726,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6916 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3439,(R Z7839 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨Z1108,(R Z5067 u78 78),Z1108,Z1108⟩,⟨Z1972,(R Z6066 u30 30),Z1972,Z1972⟩,⟨(R u49 Z2688 49),(R Z7282 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,Z4100,Z344,Z344⟩,⟨Z1286,Z5236,Z1286,Z1286⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6446 u64 64),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u60 Z2947 60),(R Z7600 u30 30),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4468,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1442 91),Z5494,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2275 107),Z6719,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3252,Z7757,Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z5759 u96 96) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6981 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3765,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1133,(R Z5118 u78 78),Z1133,Z1133⟩,⟨Z1991,Z6162,Z1991,Z1991⟩,⟨(R u56 Z2745 56),(R Z7443 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4156 u78 78),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1323,(R Z5269 u96 96),Z1323,Z1323⟩,⟨Z2197,Z6514,Z2197,Z2197⟩,⟨Z2999,(R Z7653 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z596 80),(R Z4566 u96 96),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1507,(R Z5611 u96 96),Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z6800 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,(R Z7780 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z923 84),Z4957,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u107 Z1827 107),(R (R Z5788 u96 96) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z7023,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1036 u83 83) 84),(R Z5013 u96 96),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨Z1879,Z5831,Z1879,Z1879⟩,⟨(R u113 Z2553 113),(R (R Z7144 u30 30) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1184 87),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2049,(R Z6316 u30 30),Z2049,Z2049⟩,⟨(R u87 Z2829 87),(R Z7488 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z477,Z4236,Z477,Z477⟩,⟨Z1352,(R Z5312 u126 126),Z1352,Z1352⟩,⟨(R u107 Z2227 107),(R Z6584 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3115 45),(R Z7684 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4627,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5652 u126 126),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2357 109),Z6857,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3394,Z7819,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z5990,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z7248 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3970,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z5177 u78 78),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R Z6394 u83 83),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7560 u64 64) u83 83),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z509,Z4368,Z509,Z509⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z5468 u96 96),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6666,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3232 u64 64),(R Z7735 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4676,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5736 u126 126),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6939,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3455,(R Z7845 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1121 u30 30),(R Z5089 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1979,Z6086,Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z7292 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4120,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 Z1296 91),Z5241,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6466,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2959 60),(R (R Z7604 u30 30) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4530,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1477,Z5502,Z1477,Z1477⟩,⟨(R u45 Z2300 45),Z6736,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3262,(R Z7765 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1775,(R Z5763 u96 96),Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6995,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1137,(R Z5122 u78 78),Z1137,Z1137⟩,⟨Z1995,Z6186,Z1995,Z1995⟩,⟨Z2754,(R Z7453 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),(R Z4166 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1334,(R (R Z5275 u96 96) u126 126),Z1334,Z1334⟩,⟨Z2202,(R Z6530 u64 64),Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z7657 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z605,(R Z4570 u96 96),Z605,Z605⟩,⟨Z1514,Z5617,Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z6822,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,(R Z7784 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z934,Z4980,Z934,Z934⟩,⟨Z1841,(R Z5794 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R Z7033 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3560⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37780 ok37780)
