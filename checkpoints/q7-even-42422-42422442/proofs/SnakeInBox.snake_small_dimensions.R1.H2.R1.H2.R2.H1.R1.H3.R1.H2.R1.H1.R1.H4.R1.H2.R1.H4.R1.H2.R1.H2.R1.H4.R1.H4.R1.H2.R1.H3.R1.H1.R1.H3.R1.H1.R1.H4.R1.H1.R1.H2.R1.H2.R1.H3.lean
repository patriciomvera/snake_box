import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s28999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 7822347315643144585246) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 1044923083607834632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 16375873652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1006739467) (lf 94568939159596) (lf 1006739467) (lf 1006739467)) (node (lf 12819194023) (lf 9371810775139363586092) (lf 12819194023) (lf 12819194023)) (node (lf 1827033) (lf 6493992581253686394892) (lf 1827033) (lf 1827033)) (node (lf 2023667) (lf 129753513033766) (lf 2023667) (lf 2023667))) (node (node (lf 3422724115) (lf 1144030862041055267) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544570687510) (lf 1008911876090331200) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 778271) (lf 765699907515662356) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1098976173398360114) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615255) (lf 1008889885857775640) (lf 88521357615255) (lf 88521357615255)) (node (lf 1614019) (lf 116009483894820) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 855774099891798052) (lf 6912794663) (lf 6912794663)) (lf 3342661))) (node (node (node (lf 1597587) (lf 116561319460899) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 774711499985092648) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 765686707202113544) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 846773497975144484) (lf 17114734831) (lf 17114734831))) (node (node (lf 5167489029) (lf 116561319460916) (lf 5167489029) (lf 5167489029)) (node (lf 62126769446957) (lf 9371954890327439704108) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385241) (lf 7010528436916257636364) (lf 5973385241) (lf 5973385241)) (node (lf 1040507) (lf 1062942977796014122) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235077) (lf 7379409281792660979736) (lf 117108257235077) (lf 117108257235077)) (node (lf 172631513350186) (lf 9372026958916594040896) (lf 172631513350186) (lf 172631513350186)) (node (lf 1013431976446263456) (lf 9002749779680795328532) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 1540152) (lf 3522845) (lf 3522845))) (node (node (lf 15100813465) (lf 9298239960631389061144) (lf 15100813465) (lf 15100813465)) (node (lf 1026937276495052932) (lf 14966620196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960348811304) (lf 11141382182) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 1080947480969371672) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 8265006128515753967656) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670280) (lf 1044938476770623496) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 1098968476816965668) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171591) (lf 1008911880586788928) (lf 1171591) (lf 1171591)) (node (lf 1974449) (lf 1135017065582231604) (lf 1974449) (lf 1974449)) (node (lf 1007699) (lf 97865930522636) (lf 1007699) (lf 1007699)) (node (lf 139104664527037) (lf 8707664940288851722288) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 711652314142883974) (lf 774702702281457688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823350956063) (lf 1144037459110920268) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 9002803822876323872788) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 13154877508) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044026257412) (lf 7600833264370896437278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485861384) (lf 14161428530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 1044931881311469616) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539291))) (node (node (node (lf 40134926082057) (lf 954870333990141982) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 9371954888128416448552) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002018649834406084) (lf 81373255860236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 129753378816036) (lf 16846315699) (lf 16846315699))) (node (node (lf 11879424137) (lf 116561319460940) (lf 11879424137) (lf 11879424137)) (node (lf 64325255864371) (lf 1144030862041055284) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321749) (lf 129751768203276) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443547838) (lf 12617908272) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 972861642219094152) (lf 1143997876691959832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047669808) (lf 9372026976508780085344) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 8707718968091217477652) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 129755526299716) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241189) (lf 864777994974527518) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 1062963868517163088) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 114361827065936) (lf 68727060930661) (lf 68727060930661)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 8855392005370522796062) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 6493992579054663139336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399366828) (lf 8560036937906308562980) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9597722763) (lf 1008913530458210348) (lf 9597722763) (lf 9597722763)) (node (lf 16040583339) (lf 9298059827641410191404) (lf 16040583339) (lf 16040583339)) (node (lf 2023635) (lf 7010501415318493364236) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 846773498377797674) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1135030262339436640) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 8265069192104676802624) (lf 3825639449) (lf 3825639449)) (node (lf 1826975) (lf 855771900063236116) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 12617924658) (lf 3293455) (lf 3293455))) (node (node (lf 8191075032088930599054) (lf 7822347312344609701912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 114359947386960) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1071946882005975076) (lf 15638257863) (lf 15638257863)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 89620398637080) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9297933724652820332584) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292552) (lf 846773496096096264) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17114718439) (lf 8707655926492527198244) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988677) (lf 131954482479156) (lf 11610988677) (lf 11610988677)) (node (lf 1369155862660481064) (lf 900825483422728244) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 15101272277) (lf 9002776796880513089548) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 936852087995236394) (lf 17114816755) (lf 17114816755))) (node (node (lf 954846693886673028) (lf 8264852997332330070040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12886450348) (lf 8265096218100487585864) (lf 12886450348) (lf 12886450348)) (node (lf 942183) (lf 7010510426915794632724) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 1062977062656868408) (lf 3473695) (lf 3473695))) (node (node (lf 303139) (lf 756691602306826270) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 1004400585250062384) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 103365502828586) (lf 132506789404841) (lf 132506789404841)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 1144021517937393688) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 900812289551695912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 107761266884616) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 936852087592583204) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695887) (lf 1135012670153392192) (lf 1695887) (lf 1695887)) (node (lf 16174686381) (lf 123151745384500) (lf 16174686381) (lf 16174686381)) (node (lf 2056413) (lf 1098955282677432332) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 103365904629808) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10330428896601853558792) (lf 8264916047727113371672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341855) (lf 8855392031758801862734) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 7010564470111323176980) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 13960183888) (lf 3309867) (lf 3309867))) (node (node (lf 8412490009117514285188) (lf 9297933719155262193694) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 1728568) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 11812470832) (lf 7181262891) (lf 7181262891)) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 1134996726899245086) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 94563100688428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 792721504743063564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 8707628905994274553894) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14027202701) (lf 139651063988300) (lf 14027202701) (lf 14027202701)) (node (lf 31339638464533) (lf 1135039055815114804) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820749) (lf 765699907113009166) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 8781505959779352690736) (lf 3162371) (lf 3162371))) (node (node (lf 10671579275) (lf 7822284261949826400280) (lf 10671579275) (lf 10671579275)) (node (lf 106115691323553) (lf 950349690724188172) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 8707908119275567382548) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174537) (lf 8855301933377975222302) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 6272523563778688778248) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 1062957274937262148) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 9298167906335885885470) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092016033906830) (lf 8560027915313891016712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 765702100364902436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403045515) (lf 1144021519279570988) (lf 10403045515) (lf 10403045515)) (node (lf 16040386703) (lf 1144008871808434220) (lf 16040386703) (lf 16040386703)) (node (lf 1826967) (lf 90169349013516) (lf 1826967) (lf 1826967)) (node (lf 16510779608) (lf 8707655929791062081578) (lf 16510779608) (lf 16510779608))) (node (node (lf 5704425491) (lf 1135039060579942512) (lf 5704425491) (lf 5704425491)) (node (lf 35737953542185) (lf 8265096213702441074752) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348696) (lf 1098966279941685268) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408153) (lf 8707908135768241799218) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140077751713934) (lf 9371873814539030609944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 950356289404665892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 792724804620124198) (lf 15503777959) (lf 15503777959)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 900827138058944536) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1008898681950601256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 7010564463514253410312) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 846774597486788644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794823) (lf 138551552344116) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879686313) (lf 1008911876090232884) (lf 11879686313) (lf 11879686313)) (node (lf 15101272265) (lf 846773496364531724) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 12617859114) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080579607) (lf 6346436649659320827928) (lf 2080579607) (lf 2080579607)) (node (lf 16912982188) (lf 9372081006510169096264) (lf 16912982188) (lf 16912982188)) (node (lf 1925349) (lf 9002776801278559600660) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 15838576696) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 8264898036627138740254) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 122608164405296) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 1098971778305130538) (lf 132506789388489) (lf 132506789388489)) (lf 3408215))) (node (node (node (lf 2617368583) (lf 89620801290270) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 8855337967672552390696) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 846754804666581004) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 1098981674178215972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879440525) (lf 109964249628744) (lf 11879440525) (lf 11879440525)) (node (lf 434227) (lf 954876376337989684) (lf 434227) (lf 434227)) (node (lf 1728715) (lf 1044938477039058956) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1071953475719856176) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560971784) (lf 864774695634239512) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 9372081009808703979598) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 855765297222058004) (lf 7315726437) (lf 7315726437)) (node (lf 3244337) (lf 1071986466303623276) (lf 3244337) (lf 3244337))) (node (node (lf 10847144904496058220550) (lf 86866519293982) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560226109437932765320) (lf 129754989428819) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1062947379332612146) (lf 15906726059) (lf 15906726059)) (lf 3539297))) (node (node (node (lf 11342520455) (lf 774711505823563816) (lf 11342520455) (lf 11342520455)) (node (lf 12819243179) (lf 1144008871808237612) (lf 12819243179) (lf 12819243179)) (node (lf 729111) (lf 855771899526365196) (lf 729111) (lf 729111)) (node (lf 16980549861) (lf 96768163708966) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202721) (lf 1135020368882270286) (lf 14027202721) (lf 14027202721)) (node (lf 11363446580124630417428) (lf 7600959383852160712768) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 761933) (lf 90169483231246) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 8707746005082144538672) (lf 3350935) (lf 3350935))) (node (node (lf 19059671060) (lf 9371810764144247308312) (lf 19059671060) (lf 19059671060)) (node (lf 106115624304800) (lf 122608164110348) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676901) (lf 129752305074196) (lf 15906676901) (lf 15906676901)) (lf 3506497)) (node (node (lf 26940786647049) (lf 8265042151815214858270) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 720654014831771656) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1062977066146562152) (lf 139104396091627) (lf 139104396091627)) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957384) (lf 9372080983420424912926) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62127843434573) (lf 846767998537875464) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 9002776810074652622884) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 10939367476) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 9298113870836938735660) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9076798002143725928598) (lf 6494019602851450667020) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 8707664936990316838954) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 6198817661073102192664) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710483300376) (lf 8855446067257749012544) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1013431976714764496) (lf 6567779561946705330196) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391773) (lf 129754318340146) (lf 3391773) (lf 3391773))) (node (node (lf 12953329823) (lf 9371900836136794882072) (lf 12953329823) (lf 12953329823)) (node (lf 1026937276696404162) (lf 950363985986175012) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282160193960349040712) (lf 855775199403425830) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 954870333587488792) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 7379562412976084877352) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353737) (lf 9127264264) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 97867541135396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480971) (lf 107215269232704) (lf 10671480971) (lf 10671480971)) (node (lf 1450153) (lf 109956263641140) (lf 1450153) (lf 1450153)) (node (lf 14564270233) (lf 8707655913298387664908) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 9003074050948594499626) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671562903) (lf 8264898033328603856920) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 1135023662652096588) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 7010555462912068419604) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 1071961177536184382) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 774706000816341022) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 14966718512) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145161) (lf 103365905481776) (lf 16175145161) (lf 16175145161)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 8855364989270316662824) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 6493920523659648335884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085497268139327664) (lf 107763145932836) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14026924169) (lf 1144024267454660680) (lf 14026924169) (lf 14026924169)) (node (lf 133052920774802) (lf 1144027563506122804) (lf 133052920774802) (lf 133052920774802)) (node (lf 1663131) (lf 8707718963693170966540) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 882808892869345328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119307280490633) (lf 954846689523826712) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047669808) (lf 9298239993616737894484) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 936852086518841364) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 114361960628286) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 1080950779504132126) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1827004) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 129753110380600) (lf 16846250155) (lf 16846250155)) (lf 3457383))) (node (node (node (lf 13490135177) (lf 1080956277062393896) (lf 13490135177) (lf 13490135177)) (node (lf 16040468647) (lf 7822284272944942678060) (lf 16040468647) (lf 16040468647)) (node (lf 581655) (lf 1062937482385784844) (lf 581655) (lf 581655)) (node (lf 1135041812513980628) (lf 1044938478783889446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 936845490254889100) (lf 1080980469741125716) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 7986470969) (lf 9298059838636526469184) (lf 7986470969) (lf 7986470969)) (node (lf 16980353237) (lf 12617629710) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 130853695766576) (lf 3227913) (lf 3227913))) (node (node (lf 1288081172555022350) (lf 9298059816646293913624) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1597507) (lf 116009215361044) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 792723705108496420) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 57727112224777) (lf 1008893184392658974) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 765699906710355976) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1071986464424575084) (lf 132507057823917) (lf 132507057823917)) (lf 3228021))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 8265069173412979130398) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465358) (lf 1062937482117349384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 6494001601647080685604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885787659) (lf 864785697394393132) (lf 2885787659) (lf 2885787659)) (node (lf 11476983951) (lf 900814488574951468) (lf 11476983951) (lf 11476983951)) (node (lf 1777863) (lf 6567779557548658819084) (lf 1777863) (lf 1777863)) (node (lf 2089207) (lf 130853024677926) (lf 2089207) (lf 2089207))) (node (node (lf 10109185075051545919507) (lf 1144030862041055299) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 11437512784544570589206) (lf 1080969471202000960) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1843423) (lf 792721505279934484) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 11945836594) (lf 3244301) (lf 3244301))) (node (node (lf 88521357615247) (lf 1080947480969445400) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 882795697656070180) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 734173610880778264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 7822194198753371848744) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 846770197561163784) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 7010555471708161441828) (lf 16175194319) (lf 16175194319))) (node (node (lf 5167751181) (lf 123156241842228) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446953) (lf 9298239971626505338924) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288969) (lf 7231889365801174908940) (lf 6510288969) (lf 6510288969)) (node (lf 17114833147) (lf 11408965674) (lf 17114833147) (lf 17114833147))) (node (node (lf 83572884127876) (lf 711652309108768792) (lf 83572884127876) (lf 83572884127876)) (node (lf 172631513251882) (lf 9372081002112122585152) (lf 172631513251882) (lf 172631513251882)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1062953972912341048) (lf 3359007) (lf 3359007))) (node (node (lf 123708011454617) (lf 9372026936926361485336) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 122608164356138) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 792727003643379754) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 1080971123154092056) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511147) (lf 8855301938875533361192) (lf 103915728511147) (lf 103915728511147)) (node (lf 696403) (lf 12617580552) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 11006312484) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706439) (lf 1008913531800387648) (lf 13892706439) (lf 13892706439)) (node (lf 11879686313) (lf 1144024264971190324) (lf 11879686313) (lf 11879686313)) (node (lf 1007691) (lf 103363488710668) (lf 1007691) (lf 1007691)) (node (lf 139104664395965) (lf 8781451916583824146480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 7084324427007554584600) (lf 1253401) (lf 1253401)) (node (lf 516127) (lf 1144046255204073548) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 96766955749396) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 1044949475376562256) (lf 3162411) (lf 3162411))) (node (node (lf 95119098552453) (lf 7822194193255813709854) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147973) (lf 14966734898) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1062946279820984368) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 1008895937332641822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6936768500368374268044) (lf 9372080988917983051816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117540287063797563540) (lf 738678309214519308) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 14026907785) (lf 123158389325900) (lf 14026907785) (lf 14026907785)) (node (lf 29140480991253) (lf 1080987063388209204) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321741) (lf 134149814779916) (lf 6510321741) (lf 6510321741)) (node (lf 1148555359906676926) (lf 7231979457584931782704) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972865490711134344) (lf 7379562404179991855128) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 175926222979120) (lf 9372081019704308629600) (lf 175926222979120) (lf 175926222979120)) (node (lf 6778560549) (lf 104463537258516) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 129756331606096) (lf 3391803) (lf 3391803))) (node (node (lf 31339370061863) (lf 7600923336363444011038) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053955576127045770) (lf 13959323728) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722662989) (lf 127555966599272) (lf 62129722662989) (lf 62129722662989)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 9298113863140357341214) (lf 128104984289447) (lf 128104984289447)) (node (lf 8191291231262545068174) (lf 738665109437841416) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 1080958479508570156) (lf 10403029131) (lf 10403029131)) (node (lf 16040419471) (lf 9371846803936382615596) (lf 16040419471) (lf 16040419471)) (node (lf 1728663) (lf 7231862344203410636812) (lf 1728663) (lf 1728663)) (node (lf 16577896681) (lf 7010555475006696325162) (lf 16577896681) (lf 16577896681))) (node (node (lf 7748434236364146507923) (lf 1135030264486920288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 8855365002464456196160) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 1044923084413141012) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 104465550524466) (lf 3326223) (lf 3326223))) (node (node (lf 8191210140627843104918) (lf 8265069170114444247064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 129757338665068) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257831) (lf 1098968479770247204) (lf 15638257831) (lf 15638257831)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 107212584681496) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9371720700947792756776) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220488) (lf 7010555456314998652936) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 17114718415) (lf 9002803831672416895012) (lf 17114718415) (lf 17114718415))) (node (node (lf 94567463469188) (lf 138546787024931) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369155863667154988) (lf 105558217064500) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14564368585) (lf 93467883945996) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 1044938479052324906) (lf 17114816747) (lf 17114816747))) (node (node (lf 116558232961156) (lf 8855148807692109463576) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 8855392028460266979400) (lf 138551351550124) (lf 138551351550124)) (node (lf 843843) (lf 6494019607249497178132) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 1071984262045827128) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 7084306415907579953182) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 122607358115888) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 882798996190953514) (lf 15638257865) (lf 15638257865)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 756694358199435294) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 7600959370658021179432) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 114358336749576) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1044938478649671716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480967) (lf 1135014321366990912) (lf 10671480967) (lf 10671480967)) (node (lf 12953460905) (lf 131948912148532) (lf 12953460905) (lf 12953460905)) (node (lf 1810587) (lf 9395699724) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 855780690384846896) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10330573011789929414664) (lf 8855211858086892765208) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 9298113889528636407886) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 8707664924895688933396) (lf 1597603) (lf 1597603)) (node (lf 3457325) (lf 1062977068025610344) (lf 3457325) (lf 3457325))) (node (node (lf 1026913085091496068) (lf 9371720695450234617886) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 1826872) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 97867272749106) (lf 16040960235) (lf 16040960235)) (lf 3473761))) (node (node (node (lf 9740205152083657170950) (lf 1135014319085289502) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8707709974640019669132) (lf 954857684640104492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729171) (lf 801728703997820940) (lf 729171) (lf 729171)) (node (lf 16980549875) (lf 792724797640802342) (lf 16980549875) (lf 16980549875))) (node (node (lf 11879587977) (lf 954876383787122766) (lf 11879587977) (lf 11879587977)) (node (lf 64325255864357) (lf 1144046255204073524) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389369941) (lf 792721504877281294) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 9002866888664269963312) (lf 3187075) (lf 3187075))) (node (node (lf 86871821664394) (lf 8265006119719660945432) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115557105825) (lf 1004392886252634124) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241445) (lf 8781695095570539806740) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 57728185999399) (lf 9298023791147809767454) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 6493884492663606050824) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 13154648132) (lf 68726792233005) (lf 68726792233005)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 9371954882630858309662) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 846770199440212004) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476787339) (lf 105564055535668) (lf 11476787339) (lf 11476787339)) (node (lf 16040583311) (lf 9298086849239174463532) (lf 16040583311) (lf 16040583311)) (node (lf 2023623) (lf 6272640659568023879692) (lf 2023623) (lf 2023623)) (node (lf 135256306680024) (lf 9002803834970951778346) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1677893637) (lf 1144046259834699888) (lf 1677893637) (lf 1677893637)) (node (lf 35737953542169) (lf 8855392024062220468288) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348688) (lf 10738630676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 8781695112063214223410) (lf 3424537) (lf 3424537))) (node (node (lf 10805829785) (lf 8265096191712208519192) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115943859833552900) (lf 1004399484933111844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 801732003874881574) (lf 1908841) (lf 1908841)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 107212584878104) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 1080956277062271016) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 97865662087176) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 7010564478907416199204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1215988393071165446) (lf 139648916504628) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953460909) (lf 1080969471201902644) (lf 12953460909) (lf 12953460909)) (node (lf 1843417) (lf 7010555458514021908492) (lf 1843417) (lf 1843417)) (node (lf 1711436586065756252) (lf 104465013653546) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 204823) (lf 756688303771942936) (lf 204823) (lf 204823)) (node (lf 138551351550124) (lf 954876376337989708) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990885) (lf 6567833605142233874452) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 16375513144) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 8855193846986918133790) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 950363986791481392) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 11409817642) (lf 132506789388457) (lf 132506789388457)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 107212987334686) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511141) (lf 9371846801737359360040) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327135043605) (lf 720657313635139596) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 12617809956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14026924173) (lf 927851487487967304) (lf 14026924173) (lf 14026924173)) (node (lf 942131) (lf 1008919572671742004) (lf 942131) (lf 942131)) (node (lf 2056403) (lf 1062952875548573708) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 1098975073886732336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88520954929301) (lf 900803493190074392) (lf 88520954929301) (lf 88520954929301)) (node (lf 139650863194270) (lf 8855446078252865290324) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852597349) (lf 1062930883168108564) (lf 7852597349) (lf 7852597349)) (node (lf 3309873) (lf 15839232108) (lf 3309873) (lf 3309873))) (node (node (lf 11342766215) (lf 927828389891833886) (lf 11342766215) (lf 11342766215)) (node (lf 8560262138234951729288) (lf 1540179) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 11946688562) (lf 16846282987) (lf 16846282987)) (lf 3162467))) (node (node (node (lf 10268778629) (lf 864783498371137576) (lf 10268778629) (lf 10268778629)) (node (lf 11879669903) (lf 7379562415175108132908) (lf 11879669903) (lf 11879669903)) (node (lf 680007) (lf 882793497290637324) (lf 680007) (lf 680007)) (node (lf 16980549845) (lf 801731996895559718) (lf 16980549845) (lf 16980549845))) (node (node (lf 792721504878035080) (lf 1144027568137027662) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 4228325427) (lf 7822320312737077985344) (lf 4228325427) (lf 4228325427)) (node (lf 1024093) (lf 846770197963816974) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567))) (node (node (lf 19059671052) (lf 7822320290746845429784) (lf 19059671052) (lf 19059671052)) (node (lf 869299194305052832) (lf 950363984375562252) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443547845) (lf 134150351650836) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 57727649128485) (lf 9298059819944828796958) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 720657313366704136) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1071984265401319528) (lf 132507057873069) (lf 132507057873069)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 1044931881915941000) (lf 774711498374479912) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750412361) (lf 7010510420318724866056) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 93469494558756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 13086851124) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 9371900847131911159852) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1777753) (lf 6567806579146423091212) (lf 1777753) (lf 1777753)) (node (lf 8523849851) (lf 9002812842170206535722) (lf 8523849851) (lf 8523849851))) (node (node (lf 5704425477) (lf 6346391613663047041048) (lf 5704425477) (lf 5704425477)) (node (lf 4228276267) (lf 9298167925027583557696) (lf 4228276267) (lf 4228276267)) (node (lf 8302034753247350751392) (lf 738671706507608084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440925) (lf 134152364916786) (lf 3440925) (lf 3440925))) (node (node (lf 15100813471) (lf 8855446045267516456984) (lf 15100813471) (lf 15100813471)) (node (lf 954873085387358340) (lf 1004407181514620964) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282160193960349040680) (lf 1044926383753330726) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 1008895936929988632) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 864783492532666408) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206729) (lf 855787292420718600) (lf 15101206729) (lf 15101206729)) (node (lf 62129856716849) (lf 855774093315080228) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171595) (lf 927848738507571264) (lf 1171595) (lf 1171595)) (node (lf 16174686377) (lf 954873077803057204) (lf 16174686377) (lf 16174686377)) (node (lf 1777817) (lf 9002803818478277361676) (lf 1777817) (lf 1777817)) (node (lf 139105067245757) (lf 129753781469226) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893319) (lf 8855193843688383250456) (lf 10268893319) (lf 10268893319)) (node (lf 8523358271) (lf 1144030862041055308) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 8560081965106489327636) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 12752224318) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 7084324430306089467934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877828) (lf 103366039068722) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145129) (lf 855780696961564720) (lf 16175145129) (lf 16175145129)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 107212987531294) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 9371900844932887904296) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726246480931749908) (lf 846758103201513484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679219) (lf 114360215797796) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879587983) (lf 1144024269602144328) (lf 11879587983) (lf 11879587983)) (node (lf 133052920774802) (lf 1008922871206674484) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056347) (lf 104463000387596) (lf 2056347) (lf 2056347)) (node (lf 140204578889967) (lf 936852088397889584) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 720660063086346376) (lf 1008889885857579032) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441187619047669808) (lf 9372026969911710318676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 1062952876085444628) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 127556100358206) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663461) (lf 1134993975837884446) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231115) (lf 14161526846) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 134151156957240) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 13490266249) (lf 1134999476013858856) (lf 13490266249) (lf 13490266249)) (node (lf 12819243151) (lf 8265006130714777223212) (lf 12819243151) (lf 12819243151)) (node (lf 974871) (lf 1098966279404814348) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 12617826342) (lf 2023543) (lf 2023543))) (node (node (lf 936845490254889096) (lf 1080980471888609364) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 4228276263) (lf 9371846814931498893376) (lf 4228276263) (lf 4228276263)) (node (lf 794719) (lf 104463134605326) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 134152230699056) (lf 3293449) (lf 3293449))) (node (node (lf 1288081174635470870) (lf 9371846792941266337816) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 87970863112212) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 801730904363253796) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 31339370061833) (lf 1080950779504328734) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806735) (lf 792721504474628104) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 1099008062188847212) (lf 139104396091565) (lf 139104396091565)) (lf 3277173))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 9371873817837565493278) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 10738532360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399415980) (lf 747687701855387684) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5033271307) (lf 878307491996762156) (lf 5033271307) (lf 5033271307)) (node (lf 16040419495) (lf 8265042159511796252716) (lf 16040419495) (lf 16040419495)) (node (lf 2023641) (lf 738667308461096972) (lf 2023641) (lf 2023641)) (node (lf 2023655) (lf 6567833617236861780010) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 1144030866671910996) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1135012667535753280) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 801728704534691860) (lf 1827023) (lf 1827023)) (node (lf 3162383) (lf 855787295239290930) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282395) (lf 1134990677303197720) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 122607358967856) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 936838893184614436) (lf 16040927463) (lf 16040927463)) (lf 3375433))) (node (node (node (lf 1089541) (lf 878288798956634136) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 8264916056523206393896) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192781) (lf 8707628889501600137224) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 7674638258362913259556) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887797121270128132100) (lf 123158389325876) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369129474381414440) (lf 9372026947921477763116) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6510288921) (lf 8560054939110678544396) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 855787294702420010) (lf 16980599027) (lf 16980599027))) (node (node (lf 954846693886673028) (lf 7600770210677578252312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414197357364789290) (lf 954873077803089992) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 876645) (lf 6567788569145960087572) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 12751192120) (lf 3408159) (lf 3408159))) (node (node (lf 15101075617) (lf 9372080980121890029592) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 1004407181917274154) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 801734202898137130) (lf 16175145191) (lf 16175145191)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 1134996726496591896) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 9298023796645367906344) (lf 130304007577771) (lf 130304007577771)) (node (lf 942163) (lf 8707718961494147710984) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 855787294299766820) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302671) (lf 1080969474624847936) (lf 1302671) (lf 1302671)) (node (lf 132503030833321) (lf 113254932774964) (lf 132503030833321) (lf 132503030833321)) (node (lf 12765696389844770111562) (lf 855760899175546892) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104127525053) (lf 9002812845468741419056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31337759285257) (lf 774702703892070424) (lf 31337759285257) (lf 31337759285257)) (node (lf 1040447) (lf 1144052852273938508) (lf 1040447) (lf 1040447)) (node (lf 1925283) (lf 801722101290909716) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 1062963873886077008) (lf 3195179) (lf 3195179))) (node (node (lf 774711505958748292) (lf 8264916051025648255006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107132035269) (lf 116011227922488) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 1071953479075741744) (lf 7315742763) (lf 7315742763)) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 1008913529518686238) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 864785690750517292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406036) (lf 747685508469276684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 6494019617145101828134) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11879587981) (lf 131954482479180) (lf 11879587981) (lf 11879587981)) (node (lf 64324987412517) (lf 1135030259721961524) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389402717) (lf 738678309348737038) (lf 8389402717) (lf 8389402717)) (node (lf 1148553160883421374) (lf 8560145030894435418160) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 972865490711117960) (lf 864774696439644184) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691421873) (lf 9372081028500401651824) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906709733) (lf 107762072190996) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 129757942218856) (lf 3506491) (lf 3506491))) (node (node (lf 26940786663433) (lf 7822284265248361283614) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 720652915320127496) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 1540256) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 9371900839435329765406) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 846766899026231304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856929871) (lf 6494019616045590200356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11476770955) (lf 1080971124496269356) (lf 11476770955) (lf 11476770955)) (node (lf 12819161231) (lf 1008900880974053420) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 8707601870102859120652) (lf 1827015) (lf 1827015)) (node (lf 135256306680024) (lf 7231916403891613597738) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1220629) (lf 1144037461594194016) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 9298086860234290741312) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 1062937482922655764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391763) (lf 107764085456946) (lf 3391763) (lf 3391763))) (node (node (lf 8191210140627843104910) (lf 8855364980474223640600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926090784102505085681668) (lf 1310803) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 11007164452) (lf 16040911015) (lf 16040911015)) (lf 3539273))) (node (node (node (lf 4630585349) (lf 864780748853870616) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 864783491727261736) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 8560081958509419560968) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 96768029491236) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1171471) (lf 138549404860468) (lf 1171471) (lf 1171471)) (node (lf 1369155863667154984) (lf 927847081589604404) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1777877) (lf 6567833600744187363340) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 1062952877561839658) (lf 2072701) (lf 2072701))) (node (node (lf 116558434312324) (lf 9297870665461944008728) (lf 116558434312324) (lf 116558434312324)) (node (lf 16913006781) (lf 9298113886230101524552) (lf 16913006781) (lf 16913006781)) (node (lf 106994141370981130044981282) (lf 6567806583544469602324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 15570108472) (lf 3522847) (lf 3522847))) (node (node (lf 352291) (lf 7379454321087469649950) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 103365904850992) (lf 13490512007) (lf 13490512007)) (node (lf 15638257833) (lf 1044928582776586282) (lf 15638257833) (lf 15638257833)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 878294296917508126) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059277) (lf 7822320299542938452008) (lf 103915460059277) (lf 103915460059277)) (node (lf 1990867) (lf 127552476479496) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 1062952877159186468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892837519) (lf 1144019869408149568) (lf 13892837519) (lf 13892837519)) (node (lf 16174686377) (lf 138546787221556) (lf 16174686377) (lf 16174686377)) (node (lf 1827019) (lf 882808890453426188) (lf 1827019) (lf 1827019)) (node (lf 1139548160517701820) (lf 1044931877552980016) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10330573028832560988180) (lf 9297933715856727310360) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 9371900865823608832078) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 9002812830075578630164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 1071984267280367720) (lf 3178801) (lf 3178801))) (node (node (lf 1026915284114751620) (lf 864777994169122846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769540) (lf 114361826435152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 855781796473192498) (lf 16846266603) (lf 16846266603)) (lf 3490145))) (node (node (node (lf 9740205152083657170948) (lf 1144003926154002462) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8707709976289488437388) (lf 1008900880973856812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 729159) (lf 87970325921804) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 846773498109362214) (lf 16443662549) (lf 16443662549))) (node (node (lf 14027071625) (lf 1008919579315667022) (lf 14027071625) (lf 14027071625)) (node (lf 64325255864341) (lf 1144052852273938484) (lf 64325255864341) (lf 64325255864341)) (node (lf 761941) (lf 10738581518) (lf 761941) (lf 761941)) (node (lf 3252619) (lf 104465416306736) (lf 3252619) (lf 3252619))) (node (node (lf 19059081228) (lf 8855301930079440338968) (lf 19059081228) (lf 19059081228)) (node (lf 869299194305052832) (lf 116007872430092) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443613413) (lf 8781713109969049321492) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 57727112241161) (lf 9371810767442782191646) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 7231754255613330292744) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 1044949473497514064) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 9298239963929923944478) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523156041) (lf 6494001586253917896712) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666995278) (lf 7010528450110397169700) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624270987) (lf 107215269134388) (lf 13624270987) (lf 13624270987)) (node (lf 855780697633505422) (lf 8265096202707324796972) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1630359) (lf 6494001588452941152268) (lf 1630359) (lf 1630359)) (node (lf 16510681304) (lf 96768432144426) (lf 16510681304) (lf 16510681304))) (node (node (lf 3556974613) (lf 1144052854756982908) (lf 3556974613) (lf 3556974613)) (node (lf 31339638497305) (lf 9298113881832055013440) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457315920) (lf 6272631656766815633428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 8781713126461723738162) (lf 3522841) (lf 3522841))) (node (node (lf 106113677910169) (lf 8855392002071987912728) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 116011094540324) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243881) (lf 91270202982438) (lf 62129454243881) (lf 62129454243881)) (lf 3490125))) (node (node (node (lf 2483200005) (lf 927848735823216664) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 1134999473396023336) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 103363220275208) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946225) (lf 8707664933691781955620) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1216014781350232070) (lf 139651063988276) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1450157) (lf 1135012667535654964) (lf 1450157) (lf 1450157)) (node (lf 15101272217) (lf 7231916387398939181068) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065690716) (lf 8707746001783609655338) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 253975) (lf 7084306412609045069848) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 1008922871206674508) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 792714902036152340) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 882809993186279486) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 9297915704756752678942) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1004407182319927344) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 801737501433020464) (lf 15638241481) (lf 15638241481)) (lf 3473751))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 954855485617045544) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 6051198665889813790732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919390896) (lf 8707718976887310499876) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805698697) (lf 954873085252239432) (lf 10805698697) (lf 10805698697)) (node (lf 12013813906) (lf 1080977167783411764) (lf 12013813906) (lf 12013813906)) (node (lf 1728667) (lf 1071960074803331084) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 11811618864) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84122774184073) (lf 83567984410648) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 9298167936022699835476) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1098959680723943444) (lf 7047258181) (lf 7047258181)) (node (lf 3375413) (lf 15973449838) (lf 3375413) (lf 3375413))) (node (node (lf 15503532199) (lf 954849988058710046) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769480) (lf 1728700) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 104464342564920) (lf 16040943819) (lf 16040943819)) (lf 3228003))) (node (node (node (lf 11342520453) (lf 878307491728326696) (lf 11342520453) (lf 11342520453)) (node (lf 16040468651) (lf 864785691555921964) (lf 16040468651) (lf 16040468651)) (node (lf 679959) (lf 936836692819181580) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 1044926379994841126) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836692953890952) (lf 1008922875703066708) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 3825623079) (lf 8265042170506912530496) (lf 3825623079) (lf 3825623079)) (node (lf 15101305045) (lf 846773496498749454) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 9003074054247129382960) (lf 3178761) (lf 3178761))) (node (node (lf 156136825323532) (lf 8265042148516679974936) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115624206496) (lf 1004407179904008204) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547813) (lf 747687708834709540) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 31338833158153) (lf 9371846796239801221150) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 738678308946083848) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1099005863165591656) (lf 139104127639725) (lf 139104127639725)) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7084324435803647606824) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 8560036922513145774088) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 6567833613938326896676) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 113262784528436) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8855446056262632734764) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 765688906225369100) (lf 6510288981) (lf 6510288981)) (node (lf 8389615731) (lf 97867943788586) (lf 8389615731) (lf 8389615731))) (node (node (lf 5704687637) (lf 711652307498156056) (lf 5704687637) (lf 5704687637)) (node (lf 8254906411) (lf 9371954901322555981888) (lf 8254906411) (lf 8254906411)) (node (lf 1013431976714764448) (lf 846766899831537684) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473693) (lf 127555966140472) (lf 3473693) (lf 3473693))) (node (node (lf 123708011454623) (lf 9298167903037351002136) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026930679425286276) (lf 1062965521542905892) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 1062940782262845478) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 7600923341861002149928) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 882808890184990728) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 1044925280483213348) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 954868685058244672) (lf 13892706443) (lf 13892706443)) (node (lf 1581233) (lf 1008916274136809524) (lf 1581233) (lf 1581233)) (node (lf 1007709) (lf 96766418878476) (lf 1007709) (lf 1007709)) (node (lf 139105067180221) (lf 801737494453698608) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546515) (lf 9297915701458217795608) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 1080987063388209228) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 8707655917696434176020) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 936856487249707076) (lf 3227943) (lf 3227943))) (node (node (lf 88255274378863047984037892) (lf 7379472335485979164702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135164195684672269221896) (lf 950363986925699122) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 882802294725836848) (lf 132506789159081) (lf 132506789159081)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 927848736225869854) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 8855446054063609479208) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330671253) (lf 8707529812508821061644) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 127554355527716) (lf 16443662515) (lf 16443662515))) (node (node (lf 14027071631) (lf 113262784528460) (lf 14027071631) (lf 14027071631)) (node (lf 31339638579237) (lf 1080980466318344244) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956932425629850) (lf 114358605185036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204578824383) (lf 1044938479454978096) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7969714099905612644488) (lf 1080947480969248792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028280) (lf 9372081013107238862932) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 1098981673104474132) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 129755123646526) (lf 3424567) (lf 3424567))) (node (node (lf 31338833174565) (lf 1144001175226843166) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181295691) (lf 14966833214) (lf 7181295691) (lf 7181295691)) (node (lf 9224444023324234301610) (lf 1310776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625))) (node (node (node (lf 110512261243017) (lf 1135014319756378152) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583345) (lf 8855301941074556616748) (lf 16040583345) (lf 16040583345)) (node (lf 103367511432038938879508502) (lf 10738565132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800679) (lf 104464745218086) (lf 8523800679) (lf 8523800679))) (node (node (lf 936845490254872712) (lf 1135023665269669972) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 11437260579666500304918) (lf 927847081589702720) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 778319) (lf 738678309751390228) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 855781789896474674) (lf 3326217) (lf 3326217))) (node (node (lf 1288081174635470862) (lf 927825091357147160) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 581699) (lf 122606285127700) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 90170691354660) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 57728186064937) (lf 1134993975838081054) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028197556239) (lf 103364831543304) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 15839002732) (lf 139104127590573) (lf 139104127590573)) (lf 3342709))))) (node (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 8265096195010743402526) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 6125057697579801018376) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598572) (lf 846768000416923684) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2885804043) (lf 1008900885470511148) (lf 2885804043) (lf 2885804043)) (node (lf 12819193999) (lf 8855337969871575646252) (lf 12819193999) (lf 12819193999)) (node (lf 1777815) (lf 846766899294666764) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 792726996664057898) (lf 17114783987) (lf 17114783987))) (node (node (lf 10403094675) (lf 1080987068958376032) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 1144019866924712000) (lf 3825639465) (lf 3825639465)) (node (lf 2089183) (lf 87970862792724) (lf 2089183) (lf 2089183)) (node (lf 3244303) (lf 1098981675117740082) (lf 3244303) (lf 3244303))) (node (node (lf 105014166282391) (lf 1143997876692156440) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 12617777235) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1062939682751217700) (lf 16577798375) (lf 16577798375)) (lf 3408201))) (node (node (node (lf 872488965) (lf 878296495538143256) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 8855211866882985787432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 792708304966385672) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943823) (lf 8560081973902582349860) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988683) (lf 131952334995508) (lf 11610988683) (lf 11610988683)) (node (lf 11216124835161333661736) (lf 9372080991117006307372) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973286937) (lf 8707628891700623392780) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 882808892466692138) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558434312338) (lf 7822131139562495524888) (lf 116558434312338) (lf 116558434312338)) (node (lf 139101174472877) (lf 1144024264971223112) (lf 139101174472877) (lf 139101174472877)) (node (lf 876647) (lf 747678905762365460) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 13153894456) (lf 3440927) (lf 3440927))) (node (node (lf 1008911880453079192) (lf 6346436652957855711262) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 14161362986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 93469226237994) (lf 132506789404873) (lf 132506789404873)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 1135014318682636312) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 9371810772940340330536) (lf 103915460059301) (lf 103915460059301)) (node (lf 679955) (lf 104462731952136) (lf 679955) (lf 679955)) (node (lf 132507192107217) (lf 882808892064038948) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892837519) (lf 1080971125838446656) (lf 13892837519) (lf 13892837519)) (node (lf 12953460909) (lf 116553870311476) (lf 12953460909) (lf 12953460909)) (node (lf 1810635) (lf 1062926485121597452) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 97868346441776) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 48932092846089) (lf 7822194189957278826520) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523341855) (lf 8265096221399022469198) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 846774596413046804) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 1071971073140834384) (lf 3244331) (lf 3244331))) (node (node (lf 1026915284316102818) (lf 8855211861385427648542) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912455598217) (lf 129757338239032) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 1098975076840013872) (lf 7449960491) (lf 7449960491)) (lf 3408225))) (node (node (node (lf 9740205152082650513412) (lf 1080971123556745246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 900814488306352172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9002984002601856041108) (lf 765699906978791436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798452) (lf 846770199574429734) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14027071629) (lf 138551552344140) (lf 14027071629) (lf 14027071629)) (node (lf 64324987412501) (lf 1144037459110920244) (lf 64324987412501) (lf 64324987412501)) (node (lf 794717) (lf 747685508603494414) (lf 794717) (lf 794717)) (node (lf 9408965512754617893054) (lf 8707718983484380266544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579283) (lf 7600923333064909127704) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421857) (lf 103363220496392) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443580645) (lf 8707800032884510294036) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 130857722298476) (lf 3522875) (lf 3522875))) (node (node (lf 57727649128487) (lf 8265006123018195828766) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 6124949611188743929864) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930605) (lf 12751994942) (lf 68727060930605) (lf 68727060930605)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 8855446048566051340318) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125265038) (lf 7231862342004387381256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856897103) (lf 6567806592340562624548) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13624254603) (lf 1144008874291871788) (lf 13624254603) (lf 13624254603)) (node (lf 16040583335) (lf 1135001672419475500) (lf 16040583335) (lf 16040583335)) (node (lf 2023647) (lf 9002749775282748817420) (lf 2023647) (lf 2023647)) (node (lf 16510779624) (lf 8560081977201117233194) (lf 16510779624) (lf 16510779624))) (node (node (lf 1677893651) (lf 1144037463741677664) (lf 1677893651) (lf 1677893651)) (node (lf 3825541145) (lf 9371873836529263165504) (lf 3825541145) (lf 3825541145)) (node (lf 12986944728738600517712) (lf 1071944682177413140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 114361155321906) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627843072142) (lf 9298086838244058185752) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 1826976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 765703206855852070) (lf 16577781927) (lf 16577781927)) (lf 3375437))) (node (node (node (lf 1409392645) (lf 878307490654584856) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 954855485616848936) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595529) (lf 96766150443016) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 801730897383931940) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794827) (lf 138546787147828) (lf 43432789794827) (lf 43432789794827)) (node (lf 11216124835161333661736) (lf 954868679756480564) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14564368537) (lf 792710503989641228) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347548) (lf 1071960076816597034) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 9371657641756916432920) (lf 1237015) (lf 1237015)) (node (lf 138551351550124) (lf 9371900862525073948744) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892581) (lf 8707628896098669903892) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 1071986461069115448) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 756691603917439006) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 116011094638640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 1062942981286101034) (lf 16175145189) (lf 16175145189)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 878296495940796446) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 8265042157312772997160) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728659) (lf 129751499767816) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 1071960076413943844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9597722761) (lf 1144021520621748288) (lf 9597722761) (lf 9597722761)) (node (lf 16174817457) (lf 139646433067060) (lf 16174817457) (lf 16174817457)) (node (lf 2056415) (lf 936852085981970444) (lf 2056415) (lf 2056415)) (node (lf 1139544861982818492) (lf 1062946276330897456) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10330573028832560988168) (lf 9371720692151699734552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200686117023) (lf 9298167932724164952142) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 97866467393556) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 15570796648) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 900806791724957726) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 127557510332520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 1044932980823097394) (lf 15906726091) (lf 15906726091)) (lf 3514795))) (node (node (node (lf 10268778631) (lf 1144021518340046878) (lf 10268778631) (lf 10268778631)) (node (lf 11879669927) (lf 1135001672419278892) (lf 11879669927) (lf 11879669927)) (node (lf 974937) (lf 103364831576076) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 8560081975002093977638) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14027202697) (lf 1080977173353726030) (lf 14027202697) (lf 14027202697)) (node (lf 64324987297813) (lf 900825483691229248) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369933) (lf 846766899428884494) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 7674728336952530599984) (lf 3293443) (lf 3293443))) (node (node (lf 156136825323532) (lf 9298023787849274884120) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115624304816) (lf 122604942196748) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 9003074038853966594068) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 31339370061861) (lf 7822320294045380313118) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 8559919828922833928200) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 13959954512) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957412) (lf 9372026940224896368670) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750412365) (lf 747672308692598792) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 8707628904894762926116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476885643) (lf 109964249595956) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 8855392013067104190508) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023575) (lf 8560036924712169029644) (lf 2023575) (lf 2023575)) (node (lf 16376463576) (lf 846774597889441834) (lf 16376463576) (lf 16376463576))) (node (node (lf 5704458261) (lf 1144052856904466556) (lf 5704458261) (lf 5704458261)) (node (lf 35737953443865) (lf 9371900858127027437632) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890896033) (lf 6493992585651732906004) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 9003074055346641010738) (lf 3375389) (lf 3375389))) (node (node (lf 123705863954585) (lf 9298113859841822457880) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 122608164306980) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 103365234393126) (lf 62129453998121) (lf 62129453998121)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 954852741401444376) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 1144006672784982056) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948559) (lf 1044909887320424456) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913489) (lf 9002812838871671652388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1216014782356905990) (lf 900827140743299136) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953460905) (lf 1144019866924613684) (lf 12953460905) (lf 12953460905)) (node (lf 1777865) (lf 8560081960708442816524) (lf 1777865) (lf 1777865)) (node (lf 1711436585663037532) (lf 8707908131370195288106) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268893331) (lf 7822176175558769311768) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 1080980466318344268) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 846773496901402644) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 1044939579771912254) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 9371702681051725103134) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 14161412144) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 96767761121328) (lf 15638241449) (lf 15638241449)) (lf 3490135))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 1144006672785178664) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762089264516544363790356) (lf 6272559594774731063308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367650955440) (lf 104464611000356) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879440521) (lf 1135017070347386952) (lf 11879440521) (lf 11879440521)) (node (lf 16241811618) (lf 1135020364117164084) (lf 16241811618) (lf 16241811618)) (node (lf 2056395) (lf 12617613324) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 855787295105073200) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88520954929289) (lf 927825091356950552) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356228145) (lf 9371954912317672259668) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 9932570644) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 16376103028) (lf 3424565) (lf 3424565))) (node (node (lf 1035920284480454790) (lf 1008893184392462366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 1540191) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 127554087092280) (lf 16040943787) (lf 16040943787)) (lf 3309923))) (node (node (node (lf 11342651529) (lf 1008913530189774888) (lf 11342651529) (lf 11342651529)) (node (lf 11879637135) (lf 7600923344060025405484) (lf 11879637135) (lf 11879637135)) (node (lf 974919) (lf 1044923083876270092) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 11140530214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 936845489046913160) (lf 1008922877850550356) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 4228325415) (lf 8855337980866691924032) (lf 4228325415) (lf 4228325415)) (node (lf 16980386013) (lf 1062952875682791438) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 129754184122416) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 8855337958876459368472) (lf 1302559) (lf 1302559)) (node (lf 106115489988768) (lf 103363623149582) (lf 106115489988768) (lf 106115489988768)) (node (lf 15369543845) (lf 765702107344224292) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 57728185999397) (lf 954849988058906654) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 747685508200841224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 15570567272) (lf 139104396091621) (lf 139104396091621)) (lf 3195253)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 10994736873683535806474) (lf 7379472340983537303592) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 6494019600652427411464) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 792723698129174564) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5167489035) (lf 116559171977268) (lf 5167489035) (lf 5167489035)) (node (lf 62125695672361) (lf 9298167914032467279916) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973385289) (lf 846770197829599244) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 103365501976618) (lf 1024123) (lf 1024123))) (node (node (lf 117108257235091) (lf 7084261376612771282968) (lf 117108257235091) (lf 117108257235091)) (node (lf 172631513350194) (lf 9298239982621621616704) (lf 172631513350194) (lf 172631513350194)) (node (lf 1013431976714698912) (lf 8707601874500905631764) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 129754989428792) (lf 3490077) (lf 3490077))) (node (node (lf 12953329817) (lf 9371954879332323426328) (lf 12953329817) (lf 12953329817)) (node (lf 8412670170696942895236) (lf 1062972118612672548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 1098969579281874982) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 1080947480969109528) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 7822284270745919422504) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16175079633) (lf 936852085713534984) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695729) (lf 1062939679261130788) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480967) (lf 954870336271843392) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 1080973869248479284) (lf 16174817457) (lf 16174817457)) (node (lf 680011) (lf 8707664920497642422284) (lf 680011) (lf 680011)) (node (lf 139104664527069) (lf 8560090987698906873904) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546503) (lf 9371702677753190219800) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 1135030259721961548) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 8781442893991406600212) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 1044942878306795588) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 774706002426953758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877768) (lf 1062972119552196658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638012073) (lf 936845490254381104) (lf 15638012073) (lf 15638012073)) (lf 3490139))) (node (node (node (lf 1122313) (lf 954852741804097566) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 9002677717688710758412) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 9003074047650059616292) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805682313) (lf 116559171977292) (lf 10805682313) (lf 10805682313)) (node (lf 31339638579221) (lf 1135023662652096564) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810525) (lf 9003074034455920082956) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 1062952877964492848) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 972865490711134356) (lf 1134990677303001112) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 175926223028272) (lf 9298240000213807661152) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 12617678868) (lf 7852564549) (lf 7852564549)) (node (lf 3326265) (lf 130854635290686) (lf 3326265) (lf 3326265))) (node (node (lf 22542605918217) (lf 7379562407478526738462) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772278987) (lf 13154017348) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 104466222415934) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 7379454317793297612932) (lf 1144021519011135528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040468623) (lf 9298023798844391161900) (lf 16040468623) (lf 16040468623)) (node (lf 1777875) (lf 6272631652368769122316) (lf 1777875) (lf 1777875)) (node (lf 1040503) (lf 127554489745446) (lf 1040503) (lf 1040503))) (node (node (lf 1543675923) (lf 1135023667417153620) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544570687526) (lf 954868679756578880) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1040479) (lf 747685509006147604) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 1062947375842525234) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777367054) (lf 954846689524023320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 1004392886789505044) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 103365100175396) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 57727649128457) (lf 1144001175227039774) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465414) (lf 936836692550746120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 15973220462) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x423e2b48f60a11b0cd41af508b8a0e0d44844c6210dc9421e28383510dc1421627b86caa10704c419c90250e4620543b59081861a0d7280ec5af203941fe39188150ed60d7a378c5850aca1bc2810c4710a2121c6810887120fe14cc32e81c714363c2472982dd1e4141fe810887105ae286c83ec2d11e1141ee336867520f31894314854ca0ef188436f461b8d06141c33586710d46186a83ac1172047110c81150738d3e1aca838c2d11e09186e36f86178c2e186c2a6506f89f63dc43e288150e463dba836c4bb02bd40a627f9028a0d720543e250298a221f1440a8723102640a2800c4ff200141a6281904aa0cf05a405c8188a0cb0b4418f502f8942110c8175063a05a1162830cf7120bf0d7482ec7cd0f9e1dc282dc4b70b721a521f4c3e9098941663e29057902a204a82ac5b90cb1414e34d905189fe19fc19f86d4a09f13fc33f83490da940868108a230ce60cc2826c4a50a21412e25684f50a39412636a9047902620543b5835ca00313948009035101211bc40587c70a21411634f90438a0204d41688343063e1d8c405872502f5410633f833f206940c62819026a057202c40450258a020ce40bd480d901a1e9c22c50218cc640ac81890252042289281ec7ab0f9e203c3595021a07a12cc276844320421164250849f1262287c0d1903f8876148281ec4b309da110c08681171262068c0af815b0a42125c02f841314421a542c983cb143e127c1c4845520770f043c3c7a510161e1a812c4ed0886198c24e902508b2047450d5025893a409451584ed0f4a202c3e384ff0a2140e608681171262407e25d901ea06313b422186630a06289424e903120451e9e40087a6a06314244d38491090240ac8128a2b021a045c498815f06ce0d1c5ee502ba04a28ac50e902b134e142450e902514560cfc818502b868240aa81bc4ed088640da818d02b134e13b422186630cfe40d45148a1b206204745129037893a11647cc8f70a06b13fc34d90010daa40ce404880b102d40c625984ed0886198c8078a1b032e04741828931094204cc817c459029a40b63d2880b0e2140ae27f84ed0886198c50d811d02e21c6438d880b10021c943d3817b08e21162814c17b08f61b52812c6830a0e13b42218663204a28a435d8a1b06521b8408e8335069e0d9c4d38501204e289424e84591ede1e944058724a04f12cc80750258d5a0cc2811c45920431e9c400871b02e1407e0ca813902bd3e467c88808a03b1a0c28385a50a9a1aac30b86dea037112433a85d30a99406633186b2a02f19ac338854ca02b3dc4809cf9302e140464058718a01f13dc28e500d892e1a42805c33d20133dec1ae90078e46401640a876aa007141c34186e0a0031a6c3594fff9ef63ff60b88ffb8e463fe640a87168c13140c3044739895a1a420dec03903791646033873910061bd22c7c5910b1e126202ec1b30b2201727fbc04101553fd62b286029fe706d4046824d044d3fc62e8808d04a2089a7d6c2a51f5a1cc27f7c6c10ada181a7f6ca650616286a7f5c49702c13ec60db8fb09fd3171c7f3c087043d3f9627a84649fc712dc2df86929fc33dac0554fdf9f6e1cba3bfc7c30efd3f76084804102453f6e1bd84530721322e3988fad054d1ff60db8c8a8de319142e0405d80ba075a2eac0490ba91a5e37887fc8d1f1a3c24286969fb31d443efc7ff0fbd1c0640287008dd31ba40024fd78e72200c7eac74d05493f4e2b886008ff315e431c859a8fd31fe43ff87e89fa31b1435e8f6a8fef1fdc40287dc8e2b3efc15646f38362011c0e646cf8de61c52364c6c909921b3a1d0c38107413f3e02e84988ff716142e047ef8fde1fea7e6c5ed054e3f2e7d687e69f9306c4021825b03891bae2e281ad0dd51d0e3a188030eed3f1e3808fad900a1d3a375c08307e61baa3f2c1b11f591bae2f787e50dd61d0c10f47eb8de21faa7e2c8030e711cf60d8804b0aee072a376c6ed0e793f0e2e685cf09b93f061538fbf8e72200c3a64faf83623eba7dec73b0e8b20143a246ff9f6e1bfa7ddc381009615dc1ce4fb9895a119a7dbc8030e853ed62e886028ef71ffc3bd4fb38362012c2bb81c88e671fa42edc7ff0e6507062ae8035038102662ed8099044d3ec608482db8cba0b6a7d7c5750cba0b6c00581cc8fab1bb43ea852c9f5b0b5416b800b0a660732304c4f50952146a130c2610c0b181429886089f5706b402881d09f5320543914fa7809e15ec0e8478b8fe61e2a7d2c503096210ec28d4c1183ce076c6084fa38a0612cc28e4f8f8a0a3e3a7d0c5d30c593e7e7be819107af05a401143d187ae120c1e845d58702117c2b983a08ba717542e984dc9f3b12e40b04f9b8972058a7ccc7c70b47202c3d245a18b46148c2d0409b82d2026a7cbc4ed08ae05bc7cac7a710021c6a7c9c7191f23202c3e34f8f8752103a7c6c3a90a0610b42054f8b982a309c0f58c2c9f131c8c40a870e9f0f12ec0b14f858daa059639587cf1039056e0b2848702b53e0e04b82269f0317142f64f7f8af2171c30a4f7d827a059c0c84f7b8a023dd22fec5f50bfa15327bcc305066e0b441804f778926121403e83d29eeb0cf47b74f738c6e18cc7a54f7189f6127427085109edf04d40bd4f6d894a14327b5c08b011e1372645c10905b1303e0d481bc97db303c018802b17d9303e6458027181d) (ReplayFast.packedGroup 6 0x12cc8b2c4f722811bbe1f484650dde29f44a184a509ce13ec187813322161c4c40087c922523db28b1c4fb22c24082377c6ef1502452635191438a0e1a0c83b46ef8d42250c25284e709f60d14187867f0266442c3878713102a200440987c90db23db430582c10ddd11968a491430a0e1a8c34186df08ca29ec27b8f6f065219c436691578b96180a7b7c4bb0d2111968a186a320060d444dd84fb0d46400c19a84bb1ede1c8c40a8464a2872a048ab9149228629f28b0c7c522b32054409914f8d4213fc1a2914ea287457c4dd813909ce1a8425d819322864564539807902c5457e273915d8d420d1c814d02922b711c42378f84a2b313fc28687c5102a204c8a7c67f0da945264418885229e45228abca7b204f140c0d09026a29f12ec341861b0d214526540914f13760d1c350911f0e4a202c3b19148a2ab05c438b9153902a1d848a8c6a1068a41928a7c4bb110622148a6c1930272142416080c50312059c0b490ed02ba3fdc079514b8a0e187c36f84930192269a85ac509075210c485a5149a0ca29928a3c44308ad451628484f7096a065c28e51438272064c2848335018a063a230c461072a180a8a0c503087e14621adc33d06b53fb61888fec86b742dc1ad513fa0221db289ec3a5077d44ee40a8723223d44e625690d4a26f0cf4892513589da408a899c30b05460d82898c6950b121262897c6830d2144b608e817088cb139c38b87c51ee229e4224867308c944ae280911f1ede2a0419a9002a253109453a5127823a408a377c4130cae16e453a842114e5001600287c30ddd44962738a1d8a022872891c1310299448685b87c488cb13e4232511f8a020d247b7446582e20434232511d8f8e202c38c81728f571f3c3d547978e1e054640a8796829305442388148a0c7198c3398a6514f2045422184ed0942418c0a8511b897a05c288cc10d023a435454a5117a1961dba86ac44921a94456238846f06054036243900ca2271a142d2868ca223126434685b9075d443e09990cea21b0e54230510b829a442608a8a64a05f198c3398a711536045481750d58ce64352515c4a114553e2e73782011f15441e2fb854ca20b1f343e7877106c5440e19c8131200f0d748039024a20340ac3b650ff89e604544989099029943f635083471f0b13fc7c2504989fe4122512c4fb09ca1a6c51250fb8e2e05ca87cc71f0f9e203a7c2cf8502f540e62839038a1ef401c1b050f5821a05c2857c0ad215d43ce40590f18e3205c2877c0791f35288e2818a22a1db01cc0378022a1d70b3c1bb50e98d3e40f2873c301063e43963ad90db90161d8a3acc8150eb1431631286868f5f20543d7847c8d0f1a1c344854ca13b140c21c84b10a311dce3ba8772a097206c3cec7f30f3940e635186e09457045c0a64a298a020d248624a258daa41642884a23887e147a50dc33706b9143625184270a19269e21b840e90e31a6c82743e9a13a28ac27f83e9143621c4512819d134e0d247b7872b0f9e2074350904e944316bc870854c926304540b84871a1b624c484e8a2b09fe43944d3902121b624c4098909d145613fc81c447988f2052a1f4d0db1262427451584ff10e2269c8738a250a0612cc825851d204e288c26f8a290886045c2508a210d360d247b787230e4a205440587170f461eec0b783e908ad439e86d893110e2269c098909d1456438e27f84e7209a40e63e288150e460d240bd4871943621c428490e5144a12cc825851d0d22288c26f903902e21c64405881721c5439650d90db1262139c84e8a2b09fe41343e288151026438c3e3880b0e3221c434884ad144640e40b850e3a13a28ac27f867b0d420d1436a50e18be21a9c36350df8ad6071a7fcc1711ff2204a86dd09d145613fc86d89a70692437c51490c58d3643147b750df9436067c84e8a2b09fe436c4d3887109761a441a4848f1ede1c8c40a8717092e057c813810d144a43762738170a1b7286c84e8a2b032a43661a2834b1bcd435627c8464a18f20544099050a043139c8264fe58ed61dc440a87cf0e461f34810817a943f11247f24a1da09a04c43e8817b0e5b1dd43964a1b943a286c498830d21a9286e50f8a251436287484e8a2b032e431c4d34a1f943a42745158a1f1262435e18690be943f21c42738a1d0d1e427451584ff21ae269c7bd8723102a1f142898a1f1441435e0c98a1aa1ab427451590bf1439286e50e8ddd060a286a869c0790b814346400875ca19f139c252904d029a43363e490cb90021c4a864c6850d021532863c6a11ef643160b2904ea187202c40486b4a1831a6c82350bf8d42411e19f904720a14016802881286b71dac1ad50a389fe139c8514a278a0e0d3c0c584db0dc1287e2128421144e16e450f506ba0d61c8a85ec4a509f63e240bd50bb8d561aa42a650b98082048c00c80aa9f7311247dc50b7902a1c8c7bd50b5818e102a859c44908c942c627284fb0ed61f14403835f0a26190435a50af813a03ca856c5e50d6d42ae2248460a1531f3c3e6509d90e21a0c84e8690a14f172c3228ff4a14b042416a50a3894a417c28850a18942045c848871910161c4484fc133029942462769090a13b12ec25684b31262288c84a8a24a13705c484cd0110e21425e0988ffd02f53e267c4814ca12b13847b887c710161c64848509382624092848c11702e1)) (q (ReplayFast.packedGroup 6 0xe041cc439f87020e7a7c1c1b51f05042e227810a838f06c40e341c9836207220e2c1b10389075e0d981d68a3f140c28f451d8a06147228dc5030a351466281851888d3112423444638892118a233c44908cd0f8e1c283e287370e041cd439d87020e72205c505081514862818520875f0e0c1d74227836a089a206c505081910262828408881f141420744118a0a1042373c5070dcd1b7e28386de8dc7141c37142d9836e0b6216ac1b705a90b5e0db82d6831f14240c741898a1206220c5c50903150636284818c8dc3141c37046e58a0e1b9285ec6a320053fc60da8ff0813306d404c4f7d8a123df2847d12914f92886348868f22261a0451041918a120642844c507066a422283bc3ab0931313e53e8a7f14ea18142f28c4ea0cf17947b1505d875210c41ea504d8c0a40fe2f28dfc9edb04cc25284fb029e43347b6502f896e408e2dc868ca043112433b910c9fdb19dc33786169eeb17c43434dfb82be056c24b805f0d26164c1e04a9b94ca0c5c1f48333060e3c8254bd0db0e492a460af8163023e43b2288c50920cd115e53c8a9b12860c5c22b8511096e29fc548819b137637ec33186910d062a5a6fdc4a1022e13cc8114a9b8a2206845484a9794522a02406c66510191c8e391881521f52a4622b85110e33140c25b903e8a2329e41f48a7b0a22250c08b871389f60c3c8874511862e29fc53c845714f6127427d84f30a221f1440a87230e26043438c8193137601e47ce812f068605ea542c4f320e51c6603c815a8e2729ec24e8a7f09e613ec28887c710161c643d2445794f20c5c53f84f307d229cc22b84bb0966250c53d811700c213ec38947a589e605c222bca7914e60c5c53f84f307d22a144a181171122018424f844308ae1e94405871115212a1653c8a8503422a5a3e6c6650f992a5e53c83e9062e2a1454b8dfb14e62a5c53e859715351e563e787949bf729fc3318a7d14e62234347868514ea18142e085e50712423a406c44309e62032552c7ab101d2a6e53e8a7314f229fc4428a750c0a17941c48df11bf637a42b38398952f0684281843f0a411c4e82687c910021c4c548c30f02912a2e2b585c0950b29ec27d8a73093e0c5c53f84f30a221f1c405871902e20474532494b8d3613cc3594891871229d2406c6b3023a2032446c6630d21222e3c383ba901313ec81040bf8bca3d4a05cc0b9017e008a3e6c4f3224d1e2627d851086b7202c40486b2862f0fa4232888b06b61e2425684b3096e0c5a395c501026205ea1adc88b06b61a8c395846507d2400c19a87cd093612b425b830b09ce13ec44682a306b24174288488d92962a5c8b88a868f9b1a8c801833509ce13ec185888d06b21db43b8880b0f9e1c643e68171021a43548108f71128d223618586a320060cd4151894b06a2271c09890bd021a045c86a8a96911712ec3c448878362437a3c4c35b0d46400c28386830dbe09f423283e906521e241518ee08f131cac1ad888b111a1bbe35185070d061b7c3128629202e1a421adc46507d20d6c3c4849b095a12cc25b86ef062d1e261f48465061611941ad83e90e561e2485f8aa515420a8c443833706b1221e807876b102a1c8c7bd819b13951e2618584fb15222a944a782a3220a40823aec10d21650d6e23283e906161194395875d07d21e245528aa1054645141ad89ca8f1342fc232475d897611941f4830b0eb91d8e35386a50a991d7627384650e560fa45488aa505460d8c3b6877110161f3c38c87cd02e23dc4086875c8e5711941f4872b0902121424d84bb095a12cc25b83170dde1a8c83b475590021e2218bca85152a2524030831722dd1bbe3aa83170dde253a3aaca9122e51cae8a4846507d21cac3aa876322d6222444385b9087a0b0432c86570bee17c430e888f8a9a405c340868c8ec70c2c2738a91129e223c44885b9026640bc889868d0d0210f416091690cb21864883475b8bee442a3aac72b22d611941f48a9b15162a84536833b223219fc8a882d10ec61d8440588150eda1d6c3aa835905fe0bc60ed82f095373fb41f44a8b89ce2a445388a8b1ffe45e44e54a8b821a04743aed0d515351cae23283e90e560c2c545875d08ca0fa48b28f74a137202c08690f09eeb0cec1858a85129201848b78a9521aa04340a4871310021dbc1ae4a8b89ce2a44545894f22e6018486a810d21352a4619d91748e5711941f4830b07d21194548872b0ebb4594550472b87d21194548914d22ca0cec27f89c50e563dd414e90f68e57271419d86a109fe0d4c33f8f75026a1c94393872b101620043e787630eba207419083030db208740e7860b052d453623283e915224514443888922992a46185833709ce13ec8bb91751516272c251917b08422a428bdd1210a1d45de8bb84a30dde45e6448888f229945de54591758d421bbc23790488e431dd43905173929e2a2c54d917180c245be27681172137426c0a4516b89ee42728b4c43d0582195c32a85b1221717c42a650c78d46418a409c81509fe204c36a500f8a06403a831c50720ed1bbe27384fb0d42144486387c488cb1bbc53d850309ee12cc28c843b22d21bbc53d8503096613dc232894307d229cc030910b0d461a0c36f916b20c645b618a8a64a2d71b1c34685650ff5442e1f48a7308ca2a044a184a7061e04cc88591590e1d45a63778a7b22cf) (ReplayFast.packedGroup 6 0xeb453d908f059a29d4210841714e629dc03d83e122d3032407d43e1817e29ec53a842114e6104c1d6807b211e16f41e8841714ee0b340d390b5018e0f8407b8045015505e60988178a2cb1af426e514d89ce1e243e28fa902f1423e53d908f017d44ae03d912aa0b341643c4512b896e449e2df905ca15f168c3e387888f530e248a383f50f261ea26f7d1470b461f1c287488b89d20e2444591469287100485783f6817f37bc4a1843f14ea02fc8188605224d44a60838188a24f29f4818903f14fd446609e8022a2231a6c36a4943928629ea809d0130779443e88d86b2a21b0314079510b86a242f2884c34302f5441e2b9839c9bdf02fc6f751058966148287dcc8b181d43de2ab8c0e9f33143c7cc8458821704f4085447989e2045c515838908f11eee00287baa1e315a41ce50d58c620ffa816d02d0295433e04680aaa15b1d4c15250978bae089a826c04b0aee07327f6c6a30dbd313e7f686de8f5b0f6c1ff43bd89ce435205fc3bd075a1eb44a18a7b09ea10ec21f8a7514fa313c3398a7f0c0a0ccc05f4c4f895a1a3c85590b30b6e3562548d12b223e1a8c54049439522250c25284e721aa1f24865904d189d41d62df868ea0cf139c3318673215a29fa826c13312853db61fa84c30d691eb64a18f6d14f612943d64f6d87820ef2627cc4f02991eb64a181330f593566024839c8f5b0ef44a187ad21aa2a443e490cb029a250c627c30914c92a4688489428f5b12b42738a9114f50ef64a18a79094213b408b8d59077a03b453a8f6d0a1e29ec0cd843b137629cc0988389029611e68169146877b35644a18a79022e13b425083ad14ea313c03d8a730712451c3d487ad0f161b3c23c83bc9ab3250c53c811709da1284221805f14ea313c7b6850f14f6066c21d8435137629cc53b850102620e241d291470f461eb47d487af0d9e35645154f6d94ea250c53c811709da12841d687c70b46451c22c8f6d0712198c539901b896e16fc1e984930d25313e4a1811709da12841d6901b228e1e8c3d685a31f521c843e3850f14f6066c4dd813102f205bc056809d189d406e1c383891fca29ca7f3c61107fd3f962df83d09edb29e44a18387228e04645324dfb8ad20e626acc2f90e55313e15c80f6878312b454843ad8782115c25683ad14f6119627a851c875b11944a183e914fe13cc1d68a7300c2313c2098d58989f0f041d68a7308ae182453d8c4b0782115c3048a7b07d2250c1d68a7300c2119453f84f31ab10f064a183ad14e60fa4030846514fe13cc1e08413189e10fc53d8d59861e3db2627c3c101da250c1d68a7307d201842328c4e87830eb45398457095a0f045488a7b1897108453a43c19ab2250c1d68a73094e0fa4030846514fe13cc22b84ad189603540758a9114f643543e4875521963e9c2c983bf07820e8c1d2838714ee37ec263840a9f4f196432b85cb0c0e15b43474dfb895a37ec2314f9f8ade0e72625c061189535661d68a7314fa356423283331e913e5e01d803f08c535662118a74875b119453f83ad1ab210f453e904d14e935661d68457095a0fa43048a7b1ab216e46fb8def14ea105c53b83a9079a3ecc6c681f3058237226fdc10d22da05226acc45714fa182453d91291bdd0eb62328a7f09e6115c2568943075a104c21e8431087629f453b8a7514f60f6c2f290d50f8e40443c8902b07ea0e1c35a86b72236198c608c10d08cd0eb622b84ad08ca250c54881a70a1230442dc83ad01d6195c32c85cb0c0e15b42b7868d09260f321d6c5b9095a2a4453d8449110a0f541e8905d092a124c1d583ad14ee444453a84170baa299419981151ab1304622b84ad152229ec2328a7f14fa44a453a860520cd2a4627a8518934f177c35a48158cfe1b4a405c4190bca0fd41ff81510f1d201625d8dfa900719b480d4801895e2a42230c44908c11ffe27691268fe713ec86747f18a02425a3f6c4ed20e91f9e27d8fe48fc714247cf47d988863e5a3ebc4f312611bae11a86ea8fa714144d341bd8ac606f23e7c1ab1fcd1f0e0f28c108eeb07b47d341c1835207020bec50102f9145627d851483a306ac0e8421f835a087a1c7c37b071d0e461bd8390871b0dec1c6439386f60e4a200c4fd08011166221845888ab110c22a445b8886116a289c4fb0a251b5627f86d482f314040bc417f8a0205fa369c4ff0da51b6627f86d8880b13f420243ff89fa0ffa201c4fd080506fe0d481be837706a40dd47678eea1d9a3dbc7cf0f6d1e0e3e787828e3f1f3c38f46f98ffe1be23bcc8050ef11cc640287308f6b20143f345838fe6160a3c9c7f30f251d2e3f9874a8f6320043d8475790021d5a3d9c80b0f65040e40581028f23202c3c84769902a1ed23b0c8150ec10e9e3b483a68f831da43f847bf8ed21f8a3d0c7690f411e063b487808e131f0c38446fb8f861bea296c8030a591ba640186e88f7b200c3f6470590061c122c1c7d90b0514b63e9852c8f771f5c29644c58f8213123dcc7bd09891ede3df84c48f6b1ee426247b38f76131223ec7b508f91ec63d9847c8f071edc23e470d8f6211f21d3c783074d040e38681028a1b13ec28650df826a05ee280817aa1ab1294287c4fb0a1d433600c82d8a17f04e40c546d789fe1b5a810c4f9204142960db90a49fd306b47f442db836e0b6a0e6c1b10399072e0d881ca8733))) (q (q (ReplayFast.packedGroup 6 0x8e475651f584663b7a8f9c22d190d47c602391ef8aea07328f6c3431b9947ae2fd82649f1304c47c4872a8b1316242c38498a3d31e441fb48838ace220a8f3cf571e120b9472951e58cfe204e409850ea3c715c412f81cca3c30e248a351df876e37aa8eec13321cb0b441a2867f22a2439418047458e8a1d3a4a3c4f302e510be1d4842f07a91c4e03e8713034a251a8ebc30921fd251e4a391d6a3b704543f9508b8d06422a8eccfb7043d053608a814c8e2701f40d287129027204c3e2412da0d646da093c12d0016049a8e7c1170fe546b625b85b9079940e65428ffda0561c927fcc80f0e3e1f5a54dc7690e2d2a5633f8a9a94f7127c3d44949a35a1c5a441c5650d911c4e03e8a9511061c4c53d8949022e271455084ed1ff2453a53dcf710f8a415c4e29095229e253a4e2c34f21791c4e27687131292271408b8ffd23111c4e2768f710f8e1f242d190cb2072246c08b81330e2611643f9814b07d2198c53d89bd137626fa81ccf710f8a42547d4911f20721a0c4a74a95952a01f48e791d78332270a8e7ca9500fa473c0cc891aa3ab1a6c40651cf952a01f48e781991389473e8e7807ca3a7045c8e651cf822e20243e3901103321e944e44fd38ba23f4a54ad1cf128f251c54a91d1868644928e7d1c9232225228e6c7a523973e4c40451c9822e13b41a187f0a38f10cc3118656a38b131c28c51c385be0c7a0a6c3090299470689d87c4a37f00fc1d051bd870a13728ddc6210dc946e68a98788a36f138428751b58c3e10228d9c1650dad46c609890fd8cfe43f28d7c34d0c561b928d6cfa9231146ae37086e5225e1a5435586a90b0a159c2a651919ee2454e1a187c5221f3ea486f5039a23e253c81c9075866a437a833c0430399074e0e98214a03715b42e5854c9f3b0d343704f778c561b9a53fc5bf0d2929ee02f81451f3a406a53cc2b706dd29d62c5800703ad29ce0f88ed49107220c4a384a51529220e250849d129111963c0873688af42cc85586c702423e7a05fc389023a1f6203ec0bf08ae01f444184b508c929961d7849888af220c05f807d096a29e48078a7f14ea115c53d8a65066619947ab85d51e820e2453985bf1eee1a52810c3891ec129ee4418a7aa03304746af4a9b826a43f2548c795103929ee05f919f08ad221634f8768910701f40d080be875b15cc1cc4317863e1d9c408407d862e02fc1d68883110a29ec03e4a81a1521e2253dc4f90ce6312a03eca7f14f6139403e8a7309461e243e3902b15360c5c05f83ad095e16ec5488a810d364064347407d953602fc03e83170b7a29ec27283ad095e46448ca810d02e240443e3851320b6104c24983d494fb0ea4204431794f602fc1d684e720ce299453e84af0ce644bc540831714e614348a987c4862f02fc1d684af20ce19cc83a8317024240842df807d039a1a4c10d849709263e6c07883d4a0eb0eb489c906794fa02fc1d68a7b14fe1394833810d024229941998a9b20ea29cc28687c7202240ac8d58663221d46ae790868f1eae16dc17581cd1ca546a63e390112056443a83ac4af0b7e41d434a845f1eed469e26183f6a0cf29ec53e8a7f09ca0eb48d38a730a1a1f1c8158a750c0a17948338f691ae23cc41768a64a34f2a6c53d8a7d14fe13941d6907514ea109483391a5901e468e85485129eeb17dc7ba50af87b61da26f7c49702bd312e25d8a2091230e943d64805897611562dd8694875b22441d68a7b100a11524ddc4e1093a10841c48dee8187030c0114805821a29cc53c84e1093a201433184590b461f1c625850e900b45e422b4755a15e116222aca79075a29cc53a838914f6138424e84210a1e1f1c2d184550cc61f243aa89bb100a02fa1adc69b06b526ee4dd8a7a95231a0c34a49bb94f23dc43e28fa9017e064c4dd91a3152229fa8d1c49d0f9a29928d0d06b0a1d467e03b815aa2131a8c84dc6830dbd224653d83ad14e629f4213909b14f2138428687c70b4612743e48755112244228cec07702c5442605f914708aa04343318804a13729e41d68a7314f6127453e842709c2143c3e3909b017e115c03b9108a337120c24a8160a33319fc88848158c222052884c0bf14f229ec24e8193137629f41d68a73084e138428787c51f5246540979108a32f16dc2a65195897605828c9c5770741464625c8495087a0f528c7c49702c51f2e3ce87caa31b04e40b1518b882e1eb21d6ca7b14f2115c05f807d09c212742df87890f8e168c1d6810d08b2451c3318387203546261a190de9f3b0e1c8a343ad875a3e72312c6290c4a405a8c3c79d10361b5a81dc38909d240ec8a35185868e1caa8c1c0450739460627f81330cfe1e0c40e86d2a2ff188c204517d87fe412c369517b892e062a8bcc5bb0d1d40b68168458875b12dc24a849707a60eb4349517789d604643328458a2eb19cc8555087895619d41ca90aa8f171a8c843447d89261a521dfc47d0f160efa8b9c019024545c6315840c8f0f1e1c22a475d8cc61d72203c5d3080e0f8a8b7c3a90815444e88987630d950eb633183aca2db0e942005127807e0e6a7d3c48703210f862b68692875b0e1c22a40bf87c202fc20983ad14ef13dc8b543ad94ee0eb416680bf082616ec7d34a7794ea0f8405f83ad14fa108c20c8a7314ee12c403d9126a2d712cc28c508f819210321f0c0bf0826) (ReplayFast.packedGroup 6 0x4c5c3e18e0903e230721e9c381070612e41e95229a4523e6a667cccf1d514c9619382c706ed4c8e16e9321a63e3a8411c8e86a63f08ac1198ece91a7104c8d688d191a2105c21088d291a3237420d88d0a63b138c20b83db23d246da98dc381070601e425c83cea63332bc663822f19394c5e60a8c2d1c4e077c73751ad87020e0c8d6531584222e2a989c4ad08c54c461de8f93126104b6096817a848b0914301530f823a13b47ff530d897644ba445d2a30bfe173436f47a9874a13c42538389022e451c44587a302a21ea2985c4f508c50e7e22f839ea32f16b48cb47ed89421fb2984c4b30d6f1a0c8d546b18d6212f435b5307a382144a5cbcbb1172e2e8a982ca47069226aa981c0450ade0e82444c61d0c321532427c28f0431209e413884f224a22227dfc0511f7d1dd60d58774972f08ac5cb528980864a22980c49d24912e2e2b58b85808607225c1cb83171608e45c252ff975608ec5e352fb96e24bec5cb52fd83e608dc1f452fb846e2ec297cc56b042600f40e452ef841a4bba97bc5c125eb14e430152b9845a4ae2979c58b03ad4bc619b8345068627b2375c55b0dd54bbe2c592ed80ae075a975c5c5043d4ba62e185eea5cf1d1415552e5809a019a971c0ed0cad4b86026806282cb059436c4af389462bca96ac04f25a94b7e043821ea5bb171c10f52db8c7215e42ce52d980a24b5296bc05103a14b562be81d0a5a7171c95952d18b8e4b02967c0510af60742966c4e702dd4b2e3e291b7893a46da964c67f093a2892963ca41147a105c51d52c58b3a4b0e3df8740a583021c959d2b305493f7e7ef821ea57f12d428e42ff89761a5217ec2ff08f60bf295ec22b257700ac60752b981064ad295bc031181d4ad62e382a925671d1410f52b180a24ac27e3c2a91f8e0292958c57b1f7f0aa47df81d0a55f148c29385eea55b1e0437e52ab8106087a8eec30923b948561a592148fe7045418a87f291c31484077837691bf238446f8022a55312d40d1815ea42b066490a52a785d20b7c70e52a5a54a0ba416f8e34a54b38fc1718efea547172c2ff5175895a13e48ba43e18aca0f82950c4a30836143a920c1070122008a3e5c4a324810ffe20f8611253e1b4c23784770a1e1f2c1ff529f903620743ce90a907fe11b4287529d8c223f9c33f9186a53712bc039812102b9417e273905f0f114a66251842710254a5e6588e21047a3b7a6fcc03f0ad20f241ce4df38ba215c412586029b8b37e46e2863f1be54a561249293808602aa00dc00d003602aa930c56f0ae61b2260acc1503e6079c0ff8c06982b49840fc81e118294a469488ee0a4c3498460452919ca608dc66b528f9d56392c1158edc99a3392c66882371db94a0e9418e52999f39241188ccea4fb4a3c93e8c9f0466321a93ec23524f94a3e6698e4d04623ab2946c1e103ce3882945c01d001e02aa944c57103914a1e8c488609f3312747cc5285832a062a096c49d02594a0e66b82311d614a060d1900ea4ff15d40e3527d847a384a93dc5d71fe549e61688f029cfb3c2c17a8e7c998b3c8c8f18cc4a4ef3bb41798ec69df73b1c76a82e105be0b7477d8d4323e238b288ed11d0a1d49d60d881b51c35397e6478e5f047638aa939c2e51ae549c67168c9104763982937c31b1b6549b66ee926b85ba3632934cea305ba386a933c0990bae49967c184dc9d673acc7aeceed045608bc1168e571eba478c66d526385f639da930c1ed1c05497e6ea82dd1b01497610781c4a4b70d0c7854e379c6e496c760822b1c69496e11782331c393c0600c812a9c6f3a6474282391c1d3536855812a9a333c046a68e3705da34626a6c2eb05d23532780cf011a8a0bbc7175259a4b2320c1158caca4b308c41168e1ca4af326c74282371c1d49562b881c6a4a70104095525189e2028c0ba524f89f217dc33b86c68d131b8c372868921754936271850ea497011c0258462a49347043c4524788360ef2343c6cd0d0e1b2a922d2450bce17945345245959a17a453751e9a3d21f1a921c5a90c3a195a920c4e50a1d2a461ed861107ee2a44369523ba15648ec859523fa1321e9291ed0b32156042491dc049024548e61a18f3aa3670d248d9911ea46f10f42de83d4a46b12ac1ea5233808201142314f75a44a0f5a627c7630d991a1e3518f75189d0f5e05c9225031e063409f83d681831a1c37240bb8176030401151e38086478a918d0bb218b1b8486286e2a45f12943c4522d8f7e1cda915c41f102548460cc9210a453121c24a83d2a3fb01ec8fe52278cfe2892912c167027a062a3aac4e10ea9488e232838e8217059c08552218262476a90fc59d243b019c90dc6fb0fc148663e38808a42f04cc8ed440387b6100a88cc6110dad435609f91189fcf108c1ed83a51fcd1ea621183db21aa1ea290ac0c50319484e8a890db102e453a908c34b241f03140c7517ba2f614742428487144d45ee26584c9069e45ec906c34f0dc1482e30586dea4130d2c0c743bf89fa0e941df5207822e344a902c5e50d3e1ad2901cfa920ae453c8c489dca403150430151ff87c61372782c2d106863c128bbc7b7101d40f681e84588e07176c38150e9894213ac33290e922ed47f62de843d07a147ee243851ca3f30d0c4ee51f3a3e647ec8fc8e88a3f708ac11b8c9ea3f308c465851f39c4247cc70951f78456)) (q (ReplayFast.packedGroup 6 0x50bc94b823719a550be11e82391961321e7268c87252d360e6c58cfd08a6360aa16c58f14c950ae33f8302a85322243295427822a1fc2a12c139032a3e6a857c4fd09c642ba9b2d365130d508e6b98f3305d2398aa10c107024504fe06282b5032203dc7be813f1d694ce606393390336131c265840b283f12540c4541d8272065c0c7541b8016002412382270a820b62a0cc0270aa20fcca0bc3b7071d316e08e8c5aa82b0cf409a907ea8271dcc50d5411887e4412a07c6831009203624f880ca06b11bc81a540d89ce1e22a05c1170fe15026351862b2135501e34191ae8b6b0c141ac45ab8b6a16ac85d515b8d42456c28a540589ca144aa01c4e527c54ce60cd9338812b136404a537d887a4df28f0c49f23c1115e27c8456a053139481448e1834a23828ebc13323ad11e62508478817f127c05f502d894240b23d4c4190f514d2e341934aa80316ac346447d890611f29f7c13527dd4ffe182835ca7fb16e434753fb883e144a9fcc5750cf14fde34d8305208d321e11d8c86a7eb1a1434a506ba0d6144a9f9c56b0de54fc60ea8218a74f113c22682d8a31f4e9c33340bb858202ea578caf1231e2bda578c42715e1438e09890e2a7df19fc7c253ed8b720f4205dc0bb01ed4fae8d1881ca7d316bc347533b88624cea2d8c5b10b4e15328dec44b2379464e8c987c4a7cf176c95b53e58d3e4e7e272939f1f221ad29f1c69f0bce1ad29f0c7790fb946d621b91b4a7b7039c0728658a31f109c9ed4af1883e2bc28c3c611230e1eb2242c485231d116608b8458a7bf045c86e479b801a007c091442388463f9c30883db074a1e6c8be84c10f614f76859846909563eea577c427084a2bba9edc41b1615452e351914aa7b336340ed8da0a7af41249e3835c971f2e3c26e53d59d6a03ca1cfc049073d4f4e150835ea7a308f46e153cf884e14529e6c219042a16cc0e647c18f821d02883c463220e42ca9e5ca810ee13dde19a8f76a793106c096417f826a0cf40bf53c78eda404488d53c58fce0d729e1d1211ee1288e27b8a22a783198c50f53bf83ca4b5299dc3a926754ef626486e0a777205c438405980b2075a9dcc56f0ada42aa9dbc2b500f9418e2649062a76b13cc9da537d892612142de937ca76b17ac9d290f90d694ece3318466a76302b407c53ad80ee4eb29d7d2451bf94eb616680fca757177c98c823504763a1a81ec4eb20794ea640790a90a1928762728a1c952f2a5c19041bf805606fa9d3c52d0fe94e9627880a302e54e163db876486c70a841b151a78bce1ac2357c3f5270a1aba83fd07f02f51e4e38e87210f2620448d34891882a22429d1c43b0c114e8625a851aa73f13943c4539d86aa0cb46f2539b87d605ca9ccd3850d613db62778f6ca72f43e40b95395887a19629c9c2a306c54e461ed8aaca71f3c2c6b182e31cad3c9e1c48f269ffb3ff48c44a1f8952287a9c6c4b1075210b41e745e38bc601141e7538b895248cc9b853898bd20fda9c3c2b100f94e161c3866326594e0e21a8608a07b046481e53818456394a2c8c775009e16429bfc4311f1d4df603d83d4a6f70f6c0a8876908e61eb29bcc04326ad0c5e18b9072a6ef163c0eb4abd87122af28c9d0570dad0e660259192807f0e6c1cc8fbb007e15a410d5375a4c20e628b4c04703950c962189168835f06b40d78324a6e7011c1f245458a6e151430153718952287c883930aa40314cc900536f813213729b6c5d1044d4dae0d881b504c543c61e290f0a6d30adc1b653678ae2072a9b2c999071225ea797cf2f1bb14d8e2ba825517093cbe686814518053ca67678f290c723cba6a5c2dd1a954d8624084dca6bf15b42b78468a6bb14cc2a085fe910b1404442535b882e49321f2c5710399030e1f28768817b02f406153598e7a0f429abc57503954d56393911ea6a71a8c366535181260a6a9a7c1b91ca54d362f9854ca6970d348dd5349869a0dba9a3c2b306dd4d162f586b088c312ac230522f89c648ba9a1cf9702b94d06880835ea41719ec90551a78d6a12f48d3533f8bca1ac2825c2270a620732778c3830896126275ac0a70152008a746ce8d047608b475a4e8d9de208d47464ee388fe122c0af4def890a37ba3c3c4531dc5178e1ea83cf074315a41d043bb902e436c18f406d888613a43d9406b8f0e0eea000c06b000201b21c5c4230bc60e2c1fa44038c221b5c8258402a67b21a443580228f17403c242878aa3f706340c784cb23f545be218916ea6770324315840ea67310d428d8483090e102c26c8188a3c313a48f052b183ce4ac2924c4e7249148162779204829b04cc0a64095898e025281dc49f207509162e88244a57b08b49554f9989c23e628fac1f125790e9e11591f48207111c081437d86fa0e9a99ac50726690e7e2b9839ea50b04e49425295811a4a5292ec03d24b906f6259912e835306a40de530b89524c2a940c4b5250145ee0ce917aa0531a6c1a09028880f068c8344095812a101a405c3db09de202a99bc1930272058c28890eca66b112c1c184bb0d0612621ffc6a107fd4cce1a690bca663129425088f6a65f0af41bb503d8cca40f2552caa508b12a4620c8a9086b70d6c40b532d895213d4855532b870a0e0c21a93298192102a993c68305fd35561a683749a4334646aa82dd1a414c5e26d86cc982b10f498d47c3982a) (ReplayFast.packedGroup 6 0x3f1496b80cf19d13676114803d038931b60808d7704524972601c57b00a252fa1bdc57b009e52fa080c2331b6501a6114927f23e215d48f7906703b20094025803d18da476c60194bb040650646d78d0d1bd253b47978d9d035a020c1bd804f00d21bd437481011f5e3742a0cc2351a0236ac6d68da71b1e0edca0c8145009e1e0437e806898db07641148c530a3a31e46398be52976080c2ad8c7718ca31b41db857b009e051403486f70dfa53de3bc87bf071e17a42ce54f588a637aa7fac64f1fe953ce2bd94be9807300c11a8bf8a43b36cc1188d8c8a9f08a4379854f0ae24872a78d2c30b3d53be37a8fc50ee9487611494bb004e011c0e281d9040652bc11a8df129da36742bd804f243a167aa57cdaf1b5a36ac6c79419076e15eca5754ed9be20edc6f454eba9d6319c1158c62a9d708dc1168d76a7c34f842d051dba3b608ec11a8da2a3b736bc1168dc28a3b31a463c822f18cd12c62588b41159e0cdc18291da89632b3c18284b320622d1480589ff066e0314258898702720624265851c89630d7489f84b0a9d301dc7c351db89ce0d743b587710eb242a4567878908e211bc7bc476f86ba1dbc865909e94fb0c4c8ed44b18fae2b3a216c4b1085a471453e54e78e4a05f2232c46503515396276811706721fc2a71c2cb00ee03ca8a3c117228d538627c91390ce645d436380491f3d537e1a09124a327464c404520b81464c728c5c4fb2316482c3d854dd834a3e8a7cbc0c51eea48cc7cb80f2a9b7472c86e445989da11620b7c4ed022e05baa6cc5bf2985535e259819d0a4153560ce900ea9a713fc276844321221a8454d5013822e139c80954d189f2137287cd0f91295048625a84f70a3219cc8ba9139024243c434754cf82e2533638b901120ae1f1c36a846f0f1140ee3478f6f0b2640eaa65c2bd06e953261a684bb2355531e03b8160a98b04dc83654c3896e0f5202ac13900a945a62ba9168a77b1a0c9de8fa2a82f1554a0b54c19f8a3edc7d585270f9d52fe0e892c30b352fb60168beca4cb15942ff449586a2033437384d709b6104424a8190a3ef4cd4467503b9bde1214086805f2075469e04c85d124c93f7e33986ca9ee7129440487c91ea3432c0a64aa5893e13ac55291a69e2f0b7478b4f4d8b8a52ac0418fde9e8f273c1c489d49dd30b444ec4ee58cca3fb2726cee51dd218c477345618ac235e2706c2351c1915866d1823118d106fe2b081be9c4311ec8034e139c263dcc7a186311e89384e7a38f4d0c7a3d421d3ce1323ee0e9c7444e139c4239341178e12a25304e40b1933701ae44a2a5ec169031152ee1088886a9730bfc2b3930ca96f0c148055359887a16e49ac87c2a96b13b489654b3897629faa58c4e71ffd154e0148553076e114c1c894afa7c2167aa56c25324b952ae2ae823d256d1eb60a890570f5a11dc36954a9884a144a926d03324093e467c8924ca39b04548e654a789e6509a1ddc2d10776453aa52c69f063d528e79283651da9528618690a2a7974f2c1af4a8188de2a02a4fc33b06b9527686d949b902e1b52a4cc69b200901560cb84b500aa5072a4bc313022a525633f833f27ad407680e86a92135015602a818aa9272a14a48c6630379523e27284a5279651caa46c305066e522e34f906521b61db450d51c186224e4a18bc69f062d3fb634f82d1062d189634186251fd9456e8c4869f1f5242c22c3c6cb0d1e1a442c38762a00b0c348234767a00a453a0bfd1c122b50016058800481ff0ce41ed84f10a021da426287b30e2e1cb43b3879902e605c40bf902506422244017809f01fe02c47f48005800a1d2285bd0b70e2d52262b2868ea90f105c92690af0f8952160628190a9070a9c3a886ed25b1520634186e4a8ff4d7c23490b30956460a96fc5c525bd51f61f683b5071d3c1e25a85209ca308a4301442b8c660fec2154e3185c60b9c6c5405b80ba075c02d849883830bbc0e04d5d9aba347472882e71c6135767838d4705ca3572783c2ef05c63c1aa3dc63525d151e66f28de728ef0d946e4547589b60642a39c30d1435427e186909ea8e310ec2588518a8df068495f546d86924a72a35c6a105a2439aa34c13902c64cdc06c946782ce0622861c5e509e61a6c7f390c30f3151960d192bea67310d499c44038832100a937cde724de374aa31d46305d20b8c78154639aae0b746a754619ca6357c1718f08a8bf310c1db8f40a8bb0f7c2084f678c7218fc7b351878832461aa2dc10702d551660d881b30429515e27884f3167d515680887c70a2547a627783db082e17948f485129f4b066c7d25453a55a0e3a513c19502721a0c513405582c6057c02a803b2481514601e944f8ad6072a6ddcdbb05f636d2a26d19f00ee1bcc10a544b889e1124095544986960dd28b2c6c522c9482609c819524114d0e25781212685511e32e82d6a88b04e490840fb827214440c480fb02ce43b2a21c04d2883009c033543f8aa215ec1dc863d0b394a5e2aa8775071e1de439d4c87a52e321a9a8d351044d50f60d187128bb31764113543b85a20c1c73953c189e6404481587a5278241caa1cc717100e1e9454293c1821a4f029f4c6850d02153480b93e8a86f4c4c33c5435848e506c16c8019209550ce0f992b6a8630204052405780ae081403f4e3d9c3e38f40f38e04a85f346c1738e40a52f)))) (q (q (q (ReplayFast.packedGroup 6 0x25341868ddd0336440c4e44dcda4be37326fac78f07ed375e8bb92049b9f04e406281889b8f48141869413102136f6308867f0dad2a0e38c8a829b6b45dc35a4db188661482543c4cb24292a0e818941115122a1c302903f150536b60cd94109b5725345518a9915121ea454943cd8966427421c85b920b613d4347849307990e6e1cd912702b5369e21a87e09b3f492c8f74573836606c410b43cd879a530c2b991be9b3b3f3ca16406b893e0e2420a83a500d5366e0d1834d27793656006879b26e1364e18382d12876364671781db1d7936162dc8d849b1f43747fd817a9b1312743ff4d8589760bfc249868f079a0f543398671237d35de40285bb05764fa42f886190ca535d670282e31ce5342e34285a50d2933ae342868119d3196480d86569817309c60b81db1815339e15f944899cb1d647bc459f89f211248ba867322721a3c39c83810ad201243cd848f0d0a1a04a10854d0ec6167a63dc4f9095a19cc5104c77833e43aa63ac2bf1aa931ce18690a098db4244515d0991455319601694169803067c8ce4bff802e00840a08ef097f739d40f98e6a97f31a0c80e82fe97ef1a0ca64439b80920e6a5fac1a1282110be2dc842e97e345d433984f924c2444a5f2c18f031a125c26d920c95730074010816b23791fde8a887650e3e52d23f7d25524fe1b223bec1150ef91f860d08f068eff13b4a05477d822e29aa3bbc33720e11cee33f8135067a51aa37ec43f07811a1e27c86a30d0d192623790e68c0319b430b459f9f861b1a2ccc5650c8a18022a9c5cb0c92180a2a7c4dd0d463e82080c569230500de0808d8d006e153c11a822f0dfa36f46398229008647bc98a868e80d315ec2ce92c31f5500de0808d8d0aa600dc6f2854f046a08bc11485991b8231dc6eb80690de614cc7e482031b361ff417a8dce80d308a402191ef1bea375c02f83871a16056c0a282ed08a601a22ccc54f046a177c1148599297614722ccc2291b39154e01b854f046a08bc11485530b322fec5f293151801166611492f91b82038463b455382023632294c2f519fd08266f782fe80d33ee44ac4037806e0ecc1db854f046a01a41048be501de31d2104c0e101d22ffa034c03707660edc2a78235045e31a45fd80e31b7d00de6f2854f046a08bc0808209006e35e47e48c68806f08246f285291f92153c6f282090a52156c11a85df045201a40e294ad038e31ec003804717ca14bc62980370eee3f143ba81d718c914a62a782350202318c2948d750aa609e46c4859907da03a46c245998ab616641c74553805a154a2ccc5790c621dfc2cc4529820214a45fa81ed0f0114a6080854f046a2ae2104c54f046a0404294802d0b3e0824631855381c22fd2104c59f041215ec0ec855b046a08bc10785530fdd167e0ec855b046a08bc6bc8bfb040a1fdc6c8857b0aa753c47d545298a9e08d411781010452154c294857b0b3e35e46348d91008608148f78db717f6371c3be82ed05c2419c681873b1b69167e2a9857b0a52153c11a8101045208242cf82031b2a319402191ef1b3e1df417682e120ce33fc6c9873b8a661ff22cfc1010aa615ec2bc8bf68aa707642ad854f046a08bc08082290e761f846bc8c690fee010c3f791ef1b8e154c2cf94191a051f8639d8bf10a9e08d43f0820318ca034467347e182021cec5f88ce504ee35d239dc1d90e76153c0808fab17f21f8437d8c6d25ca0822636c1d90a9e08bc0808d791b2208149728bfa97f307642ad859e97ef35d413c8d88841308245fb820317e90826104820f1ae91cee2ad873b29ee1d025f8c1d90f02153c11a822f02021fbc3fb820f1573038463147f798d2033c67547ef97f62f940688bf08f0315ec1db802d0ab64a5c3ba85e9258916663f085988efb156c01682010efa0e3c2f585e90cce1fdc2d0477d8efa1dfc3f787e10cce179c2d0454f9b4e1e042a781011aee177c1148ab900d236c40e281c7008e00f42b58d0117f248a46d682ed0402319e0a28932957336a40ec87811b56156c2a783b1020235dc2ef8229157201a4a5d94ad040636c46d68bf91b1e15eca57859f0aa6319c3ee8d0100864f8255cc1011aee1e046d5855b0a9e0ec40ec85df0452476c6d1851d008647bc6d890670ad636b431f85a10fba1de401b8d0119d201ec5fc4037806e3f6a3c0c1011aee1bf6114904c8a9f04046bb87810dfa04046bb8ab9042236b41018d8f0af631b42a881d90bbe2fe41db8387045201a46d88f2f008e153c2cf8c6728331f749f0c77919d12ae637e81011aee08a455c94bb1b592ae60808d7704522ae46d2c04703892ae66368bf9020235dc1148fb31b560edc6808de918ce0fcc0e2800b24fe071c6d8853315720b9c16c8da49e5f34045fc8da702b6051417689529bd3010c0e246fd820235dc2ef822923b6147402181c5045204046bb85df23b614740218da323de36c42ac8c6d17f2076437e86f30ad615dc6d68dab076e18fc9f08ce9805a0edc1c88451025600647fb46fd820235dc6368bf91a021bf43c0cfbb1b551bf60ec8229020235dc2ef91db0a3a33a43c086fd1b4e051400083b71b5a36762b5906699d300a411481011aee177c8ed851d008647bc6d885591fb60edc6d6856b039931b60808d770bbe08a497c8dad0aa231b48ed8da30a3a18fc6ce81d9040a363c2bd859b0fb6) (ReplayFast.packedGroup 6 0x422482f83051055424e4188413083e46b4421508988d61a7c419903d882e42bc3e294049143061c1c088a109ca40f4424833b2002198c8a79227102e126c24e9011107243d4233503d8d3e40f438b876120ae0cdc8a79065116940f625d84e502e2043409c819302bd22860c388a1122e211c8a7881d2152139c7dcc1192542235c2898ef188264c6a450c187070245d4450884910721a8419d849d09c24794745c119083e234c42148a1870245d474588ed24262282745c4e102723dc43e3901102e204340c9906c8faf0e0447d9175122110e621c91ac830f061c3eb4e41887a46b2690d1df1bed23ce20f88fa91e3243c83789048faf1f5c63990d711db0e044829175122d20d61c088ec8a430c4c29047d798e61a7c3eb9499291e243a3ebc1430e664014482418782860d540c3883510ba21ac3eb87c710122194399870f10c11f5e1c09011205642443d28a850fae218242ec50702860e0400780210d4645d455c8861024a13dc08b81a71a2520d61c08339106a2174a72912511db242c8ba88f690bb1a0c283814309662ffa41ad0930e4a40aca498339143a424c392902b20220e0484887a5150a23dc3ebc10d0cc63ee20c3cc73030d1c3ea4887ec830f20d4341885d0e1e0c3419b8a1b0ed61db43b090112056061c47f869f09e652944a387d7150a0c8435a82d3010608d42e2855911bb19a48ec87f4830f42f40c3903090bb20d447b933111ba217447f48dda91e23da45dc2d1066e3bf241ac683095a141c778838122ea050c1aa800f0042048c1968463099237940c386e08e670e04007802102464c2a08cc381023222ec399883511ba3a2c1868a1b0eda40443d290911c8123ae250903c91bb1ccc41a8119117623b425288dd11e623ac80d88f091d71ccc41a88ed10121f1c8088733106a0e048488d2091bb23b43998835023222ec46e948f11e123763998835094a046445d885da17a0cd4186905e8e67217439988ed032e237483488ea91bb2374479811911760cfc39988ed032e12d409c8503206223c4778867b2222205c80884eb21ea057a46ec85d113b04e499a485d8e6623b408c88bb0702217444e88eb261604347ff84f111b9227608c88bb10ba4c3c44e501b867e489a399d01b10ba04e499a88f30e66046445d838122ea23c49fb889ca037046445d94b7113939064788d21a2ea23aa477cd191a420b7c1718e408e1f140c2598ef08253084ca284119a036003c2a380210a6a0464476812b025220d494092a90cf24032094d01b11d6046447684b3113a1284874814d11e21c3ca6a8fa92312217208cc0210a8e0b6444e901b11d6003c16888ef106a04a408c908186123512477d08111e6406c4758a27266a2174097834311de04b2840d01b0e67142c47791610e6523be46988ef084a2372838c34b0332532a81fc1171abd406e44e838122ea23c480d921311e6289c822885ca0374074476838122ea23c4256901aa03b0e0400780212616101c091501b906a139444e8381001e008409193b31e5d3a2e1c0810d022e4c2c475473391d646dc476472389ce0dd419a87230e5517b62e1855d0bda1ccc95d4ca1994208dc1188e8a994332cc1158ca09ff7132c98b4fdb8372387a7e7c4f921553e4e004800b02d53de62fc934c953713dc28c41bf85d606fa4b1c80b1536258a405c3a50712202a54dc44309de0f6c27e811715361e92797c809022a46a2739c247209537d6143836e9b57171495e430185a20c1c1804d5389fa0f6c3b48df4993b32bc642822b19392a8e551838122e92fc61688dd2954f40444a34aa3895a2fc254fc02102552a669528d528a730d2c0b4c509018a485490882bd153213540b48487092e016c29c858d044e0a6254cc0c5242a0af414a829b02d2425a549d0a910112a3e0f78e70951304e4a744a6f8d420eea4e4c2cd0b7619624e3c18909b242d23d7c3030f5e26fe0cd9030929b1e7444847af8f5e06944a649bd8b3e1c4a4a6c94d00fa1ebc4de81a1296e25024dec94d210601f24a6c30309ee2534a3889bc929b1ebc0d0891b034a01f4186813306060ec44a689cb0d4626fca7084791385253603e84f7129a271c4e0c4b32281253619f8a77086a26fc94e89c08f5f40c4181474183ba3b32290c459228e157c8c7442f822a4372181c42f060625347b98a6e885f148454f43619f2605b2181c3031392148454f84e722a610ba181c303288a01f2181c3030e822a9a181c52106062a7c5378aa309ce0d8421789c90f8e1f440c990110ee605c48e0810d233e0fa23a0c521153e139c21787d10ee61f1c80887c50ec229bc0b8833b0d42470ca4f442f8976148454f87890a26128c5448079151e109420b8aa3085e2a4a28ac41f06fb44842894361a96e29ba195c78908e24092181c303129a503c1f48a6f06220d541958f208607148454f83030d06422440487d10ee64202181c30d0a422a7c2528aa7026619fc19f837d0a2a1f143e487d10eb2432c3b98303029e0d840e781e500be0a741f485bb04310df65538521153e0c3419f867f0266129427d880923261f143e487d10eb2415c8658773060641440a78361151e079496a804f0afa130420b84210e820df43d745218a422a6403e81a11ce51156259845495330694290c4b3151e504454183b120d2148454c8435071236ac1cd8dea9ce7)) (q (ReplayFast.packedGroup 6 0x36421e9c4bb100a125c600437989ce13cc276883486330c64273837886330c640bf84e1121d0de623a87c527f6046218cc475100e1f140bf811901fe0c0440584e7229e206c3ce841f236e1844287850d253e11c423683db07ba1014317814306f2457c18c852d00f250941e989fc8a5b0e0446a917511ad0c66909914f102e436c1a286a1035e2064868881b0cfe2a149f194a50d6a0c8416985e10cd21fd434b8fb70a5a1d7c3e7942b0b06165418c480ba426229223ac17f20ae11d4270914f121d138608c80ff02fe0c040cf930d144e138433188650d460d0c48594571fda229223ad15902fe18bc08c80ff0602067c1e984750f730af46aa44e18d06426c6aa847784fa1b8223ac41f11d2245c40f90af240a11ac7c843d3833e0e04007853d0a6a45d454f919f1bde056c86982fe86030e044618475119645d445f8443093a13843dc88b7263601e460a841307a622e446385bf07b621d41ff91b723ee233c3e287c9025e42f4351875902a2462c19a889508ee0c023dcc38108ea232c8ba87b91f52415c405918910ad202e09c914f23ed1ee6461841b259622fa23ac8b9118611d434f88c308d6128c85788b7100e305490288c688eb105c272869f08ea215c09c91f7068a479223ad15326b505fe07f811909fa05fc23a81a117ea409c45c88c711960f6c2f2869f0f7241a445f47d7912a484c46747b989de110c6da447582fe5194265818708ea216c6cd8a9511d111d60bf94650996061c940811909fa0f6c23a8d9b103e01b4392881723121f5a23ac40710c2101c6cd8a951209061e1a5928482ff03fc08c818708ea1ccc0bf8861087306745438fa282ff04640c380ff08ea06940bf84e9088604640c380ff08ea202c1ed84b309fa003c010801d002e403c8828439267a045c34f87b90f4e478421d88588873046407f818708ea05fc405800f0e66008409284b3201e45ec40f84e908860f6c27e85430a6a045c26287b90e421e9c8f084390bfe045c27484a1228e05d41f98d70887310e43d288d690170f6c39984b309fa20e4412917b29aa207c424806d068a19fca4d447590ae22e439988bf105e00840078125022e150c29a819b1b5a40c42ff88c7119610642f287a91ace10ec45b418781fe04641c0817f030e45d427b8a77089620bc45f9471087e22dc3d488c688970694818418788961ccc0bb81a528221c640c3880b103e11d4423480b8d3e11d441c884310622124308880a88eb11d441941878966140c0c34833920a244c3d488da88eb0f6c27e91850e4a1ca4036879d11f63f9c46a444b919613f41ed882f0d3e112c39291850e56233c19a86830dc21b948dd84c90c16231c399947112c622fa225c69f00da1ccc45f417f81fe05fa0c3c68317fd05fe0078021003a005c419817f20d2049490388de82ff069445c40ff81fe05fc23a844b030e046427e813510d6238c1ed88e51ef643f4450872491cb402c278830b1ffe21f408681a1233d238e47381350a0613dc55c90fd0d4623a2450c50309ee2ae434c86a300da23b2435c4b30a062ffc3418a95109103fe0bf84b30a0611d4225818701fe2ffc3418a29109103fe0bf84750896046407f81350d3e0ce443588e502f641fc392889d8542404486d902b064221be34f84f3128e1e9435a802f0106029437f92ea90d718bc43740ff8d3e13f41ed80ff00da20863928f7a81ff13bc34f837910d620849da81a10e322e3407f88d490d70e0498587b7821a3ffa0bfc475089605fc3db47e98616402a3dbd4b7114913ae341906288eb05fc0c38119066e13ac3f4889d10d6243c35084fd11c60f6c27888a522a20c143b290e508ea1eda435c89d032e40c440f84fd10d621bc1ed84f11b5a0e04488904120a6198c40b932d00da23ea437cbf511c921ae6d68912903f1a8434f89168fd320f46d6884289d705fc0c3811909fa13ac41e87331072110c276819b206220cc42383db0d3e375a275c62f02fe04642a1853d113a18b4275890f229e207c3b9913310ee17be0c98a8889d7065c8188139113a13ac48b869f09e641b408687a51bfe4044390876d10220d7c2a7c6350d6913ae0cb86111bfd112e0bf818706aa04641c2844b0042007429e8865104a140c19b8bf510ce13ac27b816b1572153c35185ef10dd13ae08c817f030e13ac41245ef86a618447af44eb802e00740078021267a219419b8bf510ce17bc43084eb08861a7c3f4920510b51fa627e88070ed20f6c42d45ef87024cb433184f31fda214a0bfc11911423a2c2f7838102fe21ac8ba88611ee21f1482b87e910ce23c443790bd066a214c182906091e30cec6de47e9a2921f5e8a7886e82ff04644508e8b0bde0e040bf87e90d064cd409790251f521f147b884e71f72144c8ba90c711e505fe19c811911423a2c2f7817f22ba107c46984e10fad1fa619c850b0702245c8ba88f08bdf1fa409a85ee8fd33bc43f4916110dd3bc699a812f0d0613942f787e90f8e40ac83986631edd1fa627292a10a263bc442c45ef89ca1a7c19c9007204a41fc3928fa921b640ac3e290b1063e0c8435a90731ee2144c32d82e10b8a08bc2ac84170cd21fa42f74e8b9142061c08c88251d16139489092a12126144a745c1871142209419c8381108e3a2c8ba8839026a04b2450c1870232228444e90892216211a844c89d066e) (ReplayFast.packedGroup 6 0x36d44ec8ad515962afc280918907b61c94394901121b61ecc3ce8947274a0c845d68b7716ce22440408061256936d619c89d89b27069c6f24d9185be357a63fcc7f1cf10576876815c8c2f1aa4264861726be19626c0c0831f8d359e7fc8a8480430084007838102464c4a6aac79b28c1062e09c819703151d7627986990992404481581710eba1aca68cc35519bb1aa416b86a3065a41f2658c73d0aea50da650c047289d327636e8f3a991b1d843b54c7f83f2381a638c6a106762a061ae904915021dc2635c1272031318e34f938506412f3e0e4800926d92e565ca81f3179d315e0f392ce986f085c0fb83e8985b0abc3a887df0b35309e26984890dbd1bfe37f80a4983b1bec8564c178aea1a4a60ac55703c215ec2ce4c0b81de038c133490b876e242a5fdc11715b92fb623f936097cb15f496c87c18f8218525cec229045e1bcc62b4a9f9dbe32c411a8e8895134eac98c822d1d412a1e9d58ece94ff29fc11b823b045a385a53fca7b191a08ac6534a7b845e08e463f4a27846e08ec5ce496385d63c5a489c5c725aa3ef410f4911993a244470f822d1c21244611b82311d0d1586a758560921700b494b48678072219a3aac02725c113a624e875480d713a4035473b860a1cea483c19f29c52416250914691ef156ca3e48f38d0652e2477c23728650e4e2b1839291d308bc96f48e784963f4a0dfc1f5037d2396a0d8e728b33172c2cc48e380be2fb222cc4a108b1015e01e805691c3139ca2b44d1a656005a04ac4d10129095612a931491bf097c944442389fe108a27ec4fd26f5115e257845691b712cc47048d789d229ea46ac4a3279d01ee03d923691a713d49c548d1808e048a1c9c039072522fe1a68683144e12eca40862b002e46ac0db81b310a20d0c73e8f24916f40e48c448a1832a0dd2180c4e70601225e09c929b1ee921d619a887515ce21fc8378ae090ff44e40868877826a363a43ad28120d225843bf8ae090d7045c4b048678ac6488c0d4485d808a4c0c91a8f9e8e07217438194aa90bb00c41f880a490b708e411d8c6290b307940f18c0a8e8338fc11d8c8483d707ac3a08f8b03fa07ec60e474183d6305c73581ff1ce907ae0f5874103ca079c61b474183d6309c0f68ecc83d7078c0f581e9185907de0fb87411c7a078c0f58e2683ef21645fd81ef03ee39ba42cce051c0607f4704474183b607843a044d59c6249cc69142fb838e07142988009044d0a6e2ae92ba849f34346e882e31b0d00d601a834b04e60dd20c6cdc5031a18d431c8df0831b370c3188dc0806b0d2c01a8509031a132c26a84db24ce0af414d424399ba3d8c11e8e5a806b368401a82470696489442c40359b422174121824f048e0934114834b244a0b5401a8c6b05f631c201ad22505aa0d5442d81dd006a1cc43a782a51b75216e6db885b1bb111d6171847490bb090c1278247049a08a467f8d0306aa314c6868cfd10b715740ed8fad256d00d601a81bb29564a9242ccd8105f60b546bd44958c561252424d20510dd210e25d8195231920f6095802302762002324c2d1068604d418494271f1212f4324483389ce3cba3aac1170ea9101609c840480db0f6c27e806c90630694a084825834a1c620b2c3490cfe059488f481f86a24ef240dc19b1f45206628987c52276233a286c4a3112205442864813833e0dd2405c30d239d1f3e21f8f068ebf454c2894697a0661ad2334c4f90702003c010812308c514b60c981390a5916560c98583827243ba296c351241d10160c9920e82ff1a7c27e83db1bad04967588ee1045e3d4a08cd30b23e24cb207fc4b714fd005e00b817f023210141bc80ff1092243c09293111169049620d841f11b6390448940ff802e03fc092800f0042048c2964125823205fc00b80ff001e008409285830b2a20e41a786830a0e2ffc41284b7026a0d0c9e488308b2b05fc00b80ff0232003c01081250b06165408b8669069f0d3c0cc80c517c919a6341850717fe4a1c25b8fa911aa1f14923459582fe005c07f800f004204942c1817f002e03fc341850706f20d3437084db242a2ffc25b817120221f1c46883bc8b0720f447b81170b06355c179834d1ac5160e010854705b2353a29ec2d11a9d14b63418507070212b423184c9241a2ffa270c8ef1a320b84172942e81ff101407f88cf002e03fc417817f118604641bc84e1116e12dc40487c7202240ac29688cb217a0cd4892835110b914b61c087a5150a043408b866308ce22fa270c41b26222252202c01702fe03fc08c83810d421014461882f094a19fc1a283792456489c46388cb11a645d4270450d8f8a4d6a270d013117d1016202916309c205fc838886489c346c4202446d8332339a202c017242620aa1eec34d268d0f4e6508e231c2a08b46444319a7d6453a180d1a102f5005e08c80ff02fe0c040cf94cb0632046407f817f0602101423682cf07a6003c29a81cb002e0d3445a40178a7a005c0eb80210a8e0b64168834d10fe0f74a1d447585d2372a236c34d1225101619a840502fe046407f83010632067c25d846d08ea01e460a8f9b231a056c0978867021a363a236c11902fe0de420283350cfe1a84251846c88eb484c44b446d8836204a202c17f023203fc18083190a8e008429e8017120e0b3c1e982d903ae21dc0078535114a072c6c943dd860e))) (q (q (ReplayFast.packedGroup 6 0x520431490bb072a03fc3f880210d56208c571909515b9208e09384f31052198c411811715b6129430b8ac690531fb45428adb1526203a411cd5f1a2605c41b590110d1e355c6a187c70ad616dc4048d2303de28c2355c4c5005e1a0c8d7834d29020e5407f869912b2255c4ad8443093a521c4aa40c18d521aac83c80c0898b0e544118829005e131444f883b212a228a41dd17b23922142262c02f0d0646bc1ca882310521e6c01084c9095a4c4c26288a311521a52411c395005e008426d8699107647348219215104520ee010802f072a229c41d48a9803e14fc00a84d30992141c8bd851902820f1453248a780420e543cd88a7099212b485986631acd229e0d88537036e1aa4351867909c120ee41d917b208a208a44ac4c91f460d9c40d488da9ba256a434cdc906ce3b8218dc31b24d1211ea518e5705ba3c2a415c4f3272e2a1240dc4b30a0e1a0c5ff9308900712a491d47f1a69600ba3afc11505a2420236ec03921f5192608a8648872b00840178395033e13cc35486dc8ebb390c16f8e388dbb4c343318ddd150a0b5c4078dd30e3e0b7c0b84617884a3e449024395917e00be66e8395099251bc0178893112a0e5401086991562185c19a86dd06a227348c487252022436c81583210e5a2fe4559472da806212236dcc7f1831185e1ca86a3065a37940c9802f0d460cb491c89cc8b5712743e645698bca2c621caccdd004200bc4a883951562425455784ad098b1d7490c4395805e254434184b3072a2abc44687ec872b12cc26485191f4600bc34186a3065a008427983950d461a640cd843f086a2734559888b15562ab428091890bca0f6c3968bd10989153e08e811512d1147e004917289fb129c8eb4487895a0e5624386750d19043e184927881ff12b431480170d061aa426d84c90a0e41e4401839521650086087802f0d4603fc4f5834d00425202243c5690ace42aa07fc0ff0d32410a087cb770043043c351802101fe0b4435482d7108a211c36d86dd0a0e13f40938997090e047449683431a9113f626d84c9095a1ce434a85851005121e08786a3004203fc16886a905ae211442386db0dba136c0938997023a35146a482f71a4a46ac1488fa6821f043c27e86dd01fe1aa435184db0992141c942930d264e23cc2c28679090e147c401890910d206c416b82d1068604d477e8d8f05d238ca28fc381266a054c98944878dba1a8c243410f80421b7401786a309b625bc08789eb032642fa087c0ff0d460cb436e86a9021d13f601086dd01fe00bc35486a3099213f4196896f010a043c4f544fd80421b7435184c928ca211c4229308821f0b5c7824021821e1a8c010802f1636147c07f86a30db6182c34c91af169e2cfc27884fd0e2e24c21cac52f09a6132491d90ab002604141ca8a648043153c8348143034a13240de8021005e1a8c464907a8a9f1a8c07f86dd005e153c46488cb2611153e08a86a322f6153c3248a0a8a9f1284a5a8f510e35147e07f810f005e1324209851f22d604543518b1b03321924508451f8a9e1884209810f0d46132428f8b5f08322cfa2a7c10f0d46153c3158b4e8a9f104c264916a821f3dcc07fc6a3005e2ad426d80ff242a276a07fc10f0d4600bc55a84d7099203fc560854f12be04c4253834329ba2b94180842708362ba456b91b50c3e124c372454f8d4600bc55a819f021e121e1b88375058e0cc207fc4c928e20d0c351802f156a2b9407f810f0d464d1c1818ddf033e257c395872520224e9456640ff8d46139c08788ad116200bc55a86a90d32132419882c7090e257c3958131094a1dfc3f8872506022b7c086901121b6104c2558173064242cc04e821d0d06520407f85ab210e32c430b92a304cd121e1638812821f1a8c017834d156900be3518355065a3464017810f15ca139c2a789db0672121c36e91250fce3d544af835f10362ba431d875e90371a8c45688b117f1153e3518351080a257c089c4a5061a0cdc82f410f8992206c68c802f0d461a6426489db0672153c57483390a0222bc455946f28e2257c560877f0e562b7c39287290782404486d87910f3a104c21a8321159a2b5c27883db11220e94307817102e61ecc200838b0b8e043c0898081088a02c43dd454f93b62fd44af86fd0efe2b7a243c6a306aa0cb45d6402f805e1a8c1aa832d1b6902160cb92be805f0cdc04286a306aa0cb464e8f5517ae2f4c34c802e810b121c264946f1a3213cc42988510d460d541968337193a3d54243869913ae37940428bf913b1021641585131e921f1c078902b0a9e3b82017c4f3201650547bd8fff06161c94808902b0f6605cc35a808507d600bc31a823b1f8d20ae319863b26821ad2243c8a71a321a8c1aa832d0d521aac19b848706160c3449988291056465c6f28c9d034e0d4484582b91e723cdc4ae86391dad121e68c88a7066e121c4ad905f1436418424d876d0eba2562243cd19114e136ca4781332206275c6368351290a2b6c50d84870eba1db2453c8a9114d36d61a88bad866e3cea5bbc35129012d9e13a8eb09153132425985191f461a8c1aa832d0d5603c477088a91eaa0cdc64e48a98c5e18d431c8f5324ca3d3a453c4b31a321324453914112b9229e25984c91f4634643518355065a1a645b3908b114e22a41a8930896cf1464279914101ba10ec21a80f101da) (ReplayFast.packedGroup 6 0xc6e63f822f1a3d06e60dc874b06d60d9c3ae831b1c6e2f045e18a930d8a22ba0dcc74b037207641b58367064e0d543568efb063638e47818e9d05d63c6c3608b6d0b8a15747e686411e1e3d340738cc086370c6c72b831b05ba3c923f9c7f3136e2daa3a5c327033e15043a5851f0eb91d2e19385410e961d7254cc239254a352c54c475da8c61d74691474b864e067c2a087650d821aec361809906d622fc1b3812708921d2c69284dc96db3cc452bc2dd1e3126f611c8cbf05ba331a3a5c5410a121d2c5d089b7936e08e45df82dd178d26de5d582dd17511fce97f87f3173e08ec5c947f385ba08f45df476589c2049c28f84f926da1764363474b8a82484c4e582d124b51c764a494b4847f0d1c6a341b9917e1d9411f81b9146e06644ee819f034a2584573871d0b3e2b8238ec4a50262045c9ef871b2196052c0fd912283731d9445f81b9033e24fc08a81a529b629820dcc19f0e3a1d941938355037244e438941b9917e06e43a587f3023a44e44cc47f38372348a3a5c1151a351c760cf859f024d07de2c7858903ed08fe3b2836b117e0c9c11f89bc85c71c743a58d3505c63af23a5c2e905ba34ca38ece1f254e345a18ac7f3139508fe0cf823f0332272c49789b7062a3f6a11fc1a5033e295c3f993a501461c745b6874b01ce42e45cd81b9047e387c18a899e973724fc08a8d351a2e0bac2cf87ed14b508fe0dc8e1f1c4a08fc18a8421084a177c4bd905513451fce550894f0fe60fa252bc98714ae2d043f9c1310fe52db66408caf05ba0bac1748cad19763ec462c49bd833e06943b288bf033227745739153101225823c3c36717362e641b5832719120f4c6a08d668ecb0d9c3b283451cad1d96909832706aa1ab43b287af14da457c4dc819513791d9690986a106d60d9c62286c50d822db4610819913520d1c3b2822b17663bac5da88af28fe34e451793030f0d1d967f8809d0d821b141b38321174e2e943b288af0e3e51fc0b984ed145d30866228b6d1fe230ac0f7822b03e2037c6104c2b96da2f240fa836b06ce0d1406f8c2a96db311435e86c506d60c9c6598b6d122207bc5dbce95046232f25b6cb6d16df2edc5dc91a696db07bc11b8b6f16da469a659d2130d420dac1b3819913520d1c1e98c67843a351a622d21306d631141a38d151966319c0f78ef719b308f465e4cb386d6484c6228d15068e32cc63381f501be30ba659c1ef18cf06644d44c4586d60d9c1938cd9196631b40cf80df217235bc11c81ef188a319c6b04d6f985634e40fa8c669967359c11e8ee698db31b46594d1980123c02648c08d1fed2f2e6488e2d045a386a457c6bd064e22ba5e4c36b064e2f247218ed5179608ac68c8ea31a831b1435e91a6993b08741158c9c9a63169480b4d159a323b5262ac23b1c7d2dfe17582ed1a2e2dfc62a91a7045a345262fc2e91a8208dc11c822b18be35bc7f88d309b6f508c6db82eb05da348a6dbcd5705de390a6dac5310a6643341134d67846e08ec72a4d47952e46226a1c66b0ce216eca144d258332516a68dc3151a35346679882391c8533762ba906699b33b2c79182391c7532e677d8ea3045608bc1168e431e62478c6654cb1840e221a2a0c2d705aa150400c8226993b32341748d2b046634f2646d31f1d0d31fe6978d2b0472345246bc3db11ad31b666c82391911306614e9271047208dc6704bff8a3e50848ff4bd19bfa0dac77b4a5f82621294180435b89e60d6a50ed22505aa49ba43dc84b10f628d2042d28509960212370c68300421b824d7c19f00e6056a45bd24d229d212e45b89b10d3e212c4d5884d135113962729205084a4692426c33720ca32349ff484b943a24644d789b7109a212c5fb49af89ca13ec34f867f068a444418c9227299a205c23589470f660f9c4d74a1d9ee626a249cc68300423e7245bc939116e1a7c8218bd0916f4c3433188b692730d0c49c83430d3e410c50e8932927324e4a538a3090fb1a7c1a18f7b0e4a436c190902b2022212243dc9b514be3dcc821893d0d42298c43d94b7148921ee43e887b17ed2f465148a36897312e482e4bad833e01dc165944d042a15ac10c465f85ae511c32f8f6e9153446c35a461b8c3622a25a7ca7f1c523a441188cb89527330471c82311d39287e273901491770c1445d490985ba0b8473148f386ca42f245fc367217922c67c1936e8a3b476c28e4703847a1c0a457cf6b1fed22b645688af1d8a0b7471548af85d60b8470e48ad9da6387c1728ebc91570ce49e248a9896e1a0c81148a78912174c864489fa32e1a3a44ad32d1ab2287a41dc11d296a3e548f048298c624ba2411c55b00660e3a40dc55703f2303a3afc52f25e91d160f685908de7020c0ef8231122516460138590893312b424c46ab8ad608442e046a9802e48c431646298ae2097437944c5845e23a43a282a882db139ca2a816c872b033c62140ff886a423a010c4db005e4854017834d098a1a0c8d78395290203fc09386ab0c520084354869905ae206c27981710e2e3ea48c4875f124e16ac494481b822a047482189268d5718a4262802f069a0e54010917b0d561a0ca408895235e03fc0938d5f022a1fc682289268d5700bc31484c5072a1144093811d22f61aa444a82d705a2351a314c4c5005e0d341ca862922f6206a314c4c5005e1a0c8d78017069a)) (q (ReplayFast.packedGroup 6 0x226490989ca88b311643648127032a11b49038f7313a911b60ca8ce688b3139c25282cf0cc62ec42eb86550826143c3e387c90b46432c22c846d176705344ea4bb197462ecc0da8f83242a2ec25d9c2cf0cc6045c7cc84130caa2e8c14584e7022e04cc816805f01ee02341134bb1859e27dc4308d310cb2194c9ca84371757182c4f7850d14012ea60da89f897470c9c2fd86c9036a0b3c1b78289044619543298437002e34c25bfc4f90d4a19bc3654b7d9cce08ac736474b87061d2c00b4a2b836e35544404a038452047462d8d1d25fa34da4fcc623002e22224f8c131145605ba3d1c4590f463ea43958a0313f201ac4f84b7b88420c025bcc5a90ec52dd65ba81e703ca2fba5bacbe703fe325a5b8cbeb192a07b465b4b4f81da04a432c4ac581ee0a2c32a4a9f845a335a4dbcbb1174608b45b84911953e24444db822d19a526de7568911847608bc64f4875a3c621d41f248af803222ba18dcc7f193a0c6c68b43fd94fe244411484e1136e4e9c5bf83fc94430bb46c549b785d6317a4d7c44929a1226e1f48dc91b42226c0f388871bed226e9ec8dc8913329b4538915f137122367e481c510eb00f407947879c362e7c716474b886e102a36cd33319ce484c4cf8649142511ee006801f02550ff64db8e2a863b1d2c446423f8976342c80b93e91edd05f636286c1189500d60ca831d059e08fc43a86a1006a0c9c0be885110a624741fe87170ec212ec4098335064208745d083d9143a1b143608a2087fb4e944e8417d832a0c7451180350f0e08fc2738949274a05cc4aa8875068e0c743508195064e028c44c889b02fa31ec563417d81460274167881302fa03e49d6828716e905f624e844309ce13fc20984370a1e04b456287c508f63ea482b87690db20ff40be4787935e1c948088b7a863b08fc43a8035032a0c9c18e92810f0e0af4392901121b62de45a78b7ba74a2b225bcc6a115c62764273834721ba05cc190810d013a08748cf8b7587b215823c3c03510ea08fc18e928116ea1e1c5714b75857a00d443a823f063a2d3c9408035135d2d3e43a86a1006a0654273915f1b920a7c4d4919f06ea043419a94ce935f46244eb431d923a457c4ad84f7063921d69998874920b004c003812a90eb00d40ca89dd10ea08fc4b0928115ce277432f8135068647b46c78dd5021a0bd40ad8def1b324bbc17f48f39d7a38bc11c8efe911b323470f47f5895e2e9a3c3d15f13b1199e68c945a87b307146d289ae863b142c940888c847f050c01a8195206208fc479859f117e0f6211fc31d043a050c01a8195064e1ab45a78127047e13b408b87ed02e2340c38d87a7120a157c5ba8cfd0f0e0bec68281d90cb60dd45db866705020a245f987f519fe343c7e292d496eb08dc11c8c531fe234325a7c099089213e48ba9139209a147ca2d936d0bb21c8e5c184dc847f2754999823f15c10c760ca9031006a0c9c18e87230ac21474826862922ea2d3c08b933307b12d3e6808d03045a314a391c31d032a40c40a18035064e23cc2cf812707b2045c3f68d0118a6198c118868f297633f218ec195006e37f40a1859f024e02740ca9031006a1b048f193030e460d94479831d07b3275456d915f15c10c7604e8195064e110c276811702de2de45bd8d091a022df438b8fd1063a1da41ec88af02d64592391c723022e360c681822b1a011c8e4ea872315b5287601b8b4f143a370a5a7c0371b5d28761158d86847f1a8411f48a1864e2e9c24084490d7647bc7c984dc90b7228442d8d87046e31e2450cd7927a231a201ac8a1032a167c0938b4f06ca28741378034969f0654a2448a1832a0d2c4504a7f94fe2d3a450c8430272063c06b88a0950f033400b48bf824e481a0cac19f117e0d145d98bab117e2ea4093832706aa1c4c0ca836b06ce2dd46a88a87022e1a846a3819913a92dd65d98ba9024e0c9c0ca87e506ce2dd45da8145176e306c17a8c30976f00f497c91ef0d1d2ed66a482f51a512dd65d983671752049c5ba81451ac52dd6193819516ea0d9c6234bb3975622fc193835517521c4c1b583670d420d147ae8d47033224725d5d213117d2dae08a8d56917f22fc5d4832716d62e9409381950fca0d9c1688d491a8a0d0c1848199125d2dae4b08ae116d606643bf89dc97530c9c0ca904d22e92e9e27c904d1b3e3f3a234c4f908d12e9608e811513312dd601e820503892dce11d8e8495273a4c654823b1d712a26544822d046a34f2544cc59045e3172543cecb045e08b466247879b6a506c0e643d395122a1a0dccd9f2155065645f83270d5a06e41e987af14e229b48af89b9032a458c4a043d395262e941e9809d03720dac45f836716e606644ee91890e4a40440b984bd1eba351a1e9c787046e0f4a5b9c67f174a0dac1b386a11d660874a4e832087a72e941b58367064e0f4c5b98c6d16ea35025d2c1b9117e2db25d0d1790d82350a5cfc22b045e39825cdc22b046e32aa5b7cbb71c592a4e54981b906d622fc1b38eb316db0d145b54a9395261af4362836b064e2dba5a7cb4f16da08f47064b6d990208cc64c4a9395260dac7168e9504662f42549c327152615041b5836724ed1d2e990874a96d706648fc4a93837222fc1b3832717923c941a28a70837306e485281b9288e36da4dbcc8f045a3862457c00b01551d2e708822f1c7d) (ReplayFast.packedGroup 6 0x195c2c98b7d099a305461187db019e3f149678cf28b270a3c85e81691d4a163e52983491359093e0738da883f30b3c04a807f059e0064035809507c6143c1278c2900564a3c0fc8557074e17dc31786570ace13345be80118b1a075c00380110155159e1d883b9076e460c77744cd809e15ec90f424f80320b3c94781f9074e17dc31780df01c6033c1b98657051e2df46d1855719ea093c03483b10766460c76c41f9859e07840fc84cd16f9143e16783e90a1e159c77981e103f239c4266c4cd185d159e16781f303e2076c62684cd1cfd143e1678e5d1c5a07fc0f38c131c16133606f80e306e60a3c32b444d8e2a4b3a1f1c06b059e0ddc226836e812b01ac00c82cf012a47cc1f186730d1d113610b821b051e4b8a1f1c3550e260dda04ac06b00320b3c1aa81b10a1e15d404a89110ca60f8c2b3871287c70b3c03580950a1e194c2ba81cd007a0dcc14980f2812b0b3c1bb82cf00d6143c2ba81cd001200f42f880950d7e1ae40058019033205ac2264095899a0f8c21b8657012a03da226c575039a003c0d8835517da367c389858f089a26dc26e458f9a1615322b3cb7f13f1143e035868e89b70e143a5445989363b82035c2cf08b201ac44180191962419c7708a9f0fca3a7c73382f51d2d126e54f8eb080d70b3c22c8377033206c444183550d5a1ebc38984f916fe0dbc19a8827038e01ac2d4875b0d9901662c5805888b30064167849b23e61ab43d7835506ee0dbc0cc8713066a209c27c8b7f08da0fa422c80d525de0d54434862f055e1d347db8cf91d623fa447494c11d061914740446d89b611b497781dd1daa076c73b41dd83ba2a3a26dce431c5a07ec0f18c1309a74bbc705449b80320b3c1aa83772516037c0a0871309f22dfc22c83e9090311b47218e2d03f6304a236c46d187207bc617446d83ea29ca22cc8830b5208540d9875b189d102605a87090ea50c562928614849f3aa41158eda82833ac49c08ee081270e0c1c28409002d01fe073837680d706c45bc81c6803305040ca809317460b3c1aa807f0e2600649ed86531142321a00cc019012605040ca86c917460b3c07388750ca900660a081950b262e8c1aa807f0e26024c36486630332069400c82cf190e4be4562843d086e0dbc19a824f00d61e8c1848ada80d7264c4c0898b00d625d2127cec9198608ec78f414194462e8c00c82cf02820dda0f5c383070a005c21b917e82831b6405dc03514d901fe33984f917464384113851f227100665d183150032150405d814109f24384113851f27ba01fa0a0c0bb00322e8c2a08195062a0b3c093814106ea0a1c240807f8eca00d403f4141859e050205dc019032a0b3c05d814185120dd205dc2cf00321b0432985a500320b3c36086530ce619ac00c8ba3059e06542b386c10cde049c2368437002e1b0c35d854101320c540da854d0b7649fc112807f006a0b8c42d80ab001605ac1278b8304722e0426e401997460b3c1aa801909f2024c05d81410ca60ddc38980e7190e16ec3f74141803213e404980bb086e1b2430e85d7002e06d480b40bb8d922e8c16783550caa1964145887501ee03e45a785a2803305043668ff1003101fe3ae89408033050436690eb174617dc2ef86cb062a06d4167835501324db4004801d012e006421e84370c9a03b40f593f10392147c5da871325f6137403f895912aa482c4ab407f99a2280c5d78b95126d00665d180990d9a4db404b90eb0022006400e80090d9606d41678355017601fc92181eb8be2405a03fc6cd0bee072403f81d50eb611345bf845909b9075630e85a70cad05065d181b50d4a1a9c2ec80110012006400e808d15a21d6c0a0864d0b6216a403f80ba82832b448758ba3036a176435285f7175200743ad86b909b64854008801902820b6404680090d4e133c2698315059e195c20980ed03aa0a0410c81eb05f6479c49941d589ce4d440ea858f0392126c28787c51f524624948891a95a32e8c2ec801d0d4e06d416786c915a2194c30e901695a31b240da8d3091431b2433586c90aea2ea243ac5d7036a4a2c698477d90b6226a240c8750ca64be494a80f2862b024c18a4459a5f61c4a049cba326da024c00e800900223fc42f885f7036a0b3c864905b08b219342dd807f01ed116634a868f08fe120435c86bf234d10be5688417158d0c5618a84e7094a2e8c1678459032a19bc209850f0f8e40440b8842f006a1df2337c655051649ec07c445988b20b3c33784130caa0a241b7466f89ce12942878a5f0f8e0cd480890bd06e610bc5b645a3990e1c4a18ac45902ee142c5d181b5059e13e42d186c90d9a2dfc9a986770bb227e4004801d011a195432991ef0ec6104c64385a914be22641a483148b472e8c27c845902ee142c16781950a82168c35186a70bb21aec7f9851f27ba216c3ae88988b47065427c809902ee139c252850b036a0b3c363924f0cde228499989f9171e195404b816b0826002c28780ab0f8e216c808842f1131116622c84f90a16168c363866f249e0b3c5d18bb109ce12940da933313f21954209850f0f8e40440b8811508da00d444c4b8f89f206542248b8e976b002404b851f17da441a2d1c2cf17462ec40ca84f909b61a8c35385d90d7648547f9851f27ba216c2d14bb189f23fec36486cd26a6485433b85d9001202340e68c870b47))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53e25f8a5505f62bfc0d28719164a018425381312822441459b8413086a165c5998b8d077e44f43c2878d1f521b3c39582f9029d12fe17d8aff059606941ba833508da2ce4a538ac6897328a459d446d937e27dc17d844b15fd11965638437860a0cdc82f8a1b08e211bc672876a87fb0ff459d843716724fdc563443785f626fc4fb43fd85f627dc0cd83fd0f162ce21fec69f109a2b1a1f1c5b900f212e21ecd15f16750e4e19e915a863712cc275914085f752dc563424f959a2b04a368ad6844b069483441f98d361a5c82741f7a2fa12fc8c041dd8c221a6c27785e507b61eb43c788070d5d076e232839282fb010ca27415580de05520b4d0170d91055651b8933145a5284518406f860a0c2449a405d9aea349a02bc623018e10dc20687d309b2507a00cc8af24a500460088c7700ae0c9c00c82cf0022067c356805d02aa01bc50e8c9110b505660ac831d0472258a0acc2dd05c2397a0aac2cf0022067c1ba805d00ae0c9c9f983d90ca60a3c5d6406f859e067c1ba814306aa18bc03781d900ee2eb410d85b31ab2055472c8e611c5a304c2ad82af005a1d443a786f90f6a018c7c0804d1c360a1c678415582aa0abc3a885db0352312414d8f6082ab3bdc617855d053617b439b8ef90fd60a147c08e9480df0b3c0cf8375066a0fa4240807300de05540ac944b02d205f4a518bb903ba07dc0eb417d82d212040f781db03e639dc9778f2c82d312047218e2d03fa078c2698e5c8177093c0fc405d8d7a17c41938fef0022006422b805726e60434940805d0176429403540bb864e02ec5348a6b1376299a035c31b1e0638e41758f1a80bb0b3c008819f00ae0c9c9b985f11fde006435e84571a32089c7fb856080af05a42f883271fde004435e86c500d600cc1679255044a3fcc02b805d09c205f202ec3270066067c92a803509aa00cc92a819f00ba0bec1158d3305de3b1217dd2551af508960b485f1064e3fbc008803324aa089401a84e1044a05a4193801100660b3c0cf92550a821582112c1690d8a1af40358327002200cc92a85f11fde36dc0bec327110205f20b4c01100660c9c167819f02d2194c112927b05f60a143be431d9906387411d8e34844b0b3c0b4865307c600441938033033e0f641ba815b051e038c53f8c3682d30b3c00883270066221c1f18437002e0c7401a83fd02d2138423681b5063a00d40cf83270066221c35d86c302b63b8c3f988b1044a5314876446d833e038c0ad4169859e0044193803302d10ff62a0805714fd0c761938033110e0c721f1c01100660b3c0cf86590cde0c9c0b4c8870cbe0c7401a81691c6d0c7623683e88067067c8cf4019802210f46c24011859e0044193801923d617ec13480a90d924d5c00882cf064e00642fd82690066039c4e440959b223c22019d325002300440ca8a23006602541f1831d1b1a374ca2390a51c020bbc68943e3817625048b1933314e10c760ca926c8637242472182e51e65093e127831b04622f2a18dcbcb05ca08ac65d424f97960b94654823705ca3a4a0fcd25924ad025600880350066006416780950d82511c53f8e37217205a618e82df06350256008803300320b3c04a812709f2438485c812709f21e6c53f86bd00d617dc8ba90c9009240bc7cf4095802200d40198019059e025402b84e0812b29fc36286bd07f901ae00b84db0a0a031c55c405d9c1e3a6c1778d2c80af22bc16a40338022065400c82cf06aa18bc82687e500ba015c93f8887038a49544468da5007a194c148889b006a01ac0198a9302d2025474282e71a5505a65ba8c9880d72a240358169045e2fac64a8cb5196e2dc43c0416999be0b9c65f406b845a08d476082e71de900ce0358e8d006602547488e8f183e39942ad83b70999025611d8eb71cd2164c612406b994e32945f48c930f02328a02bc011209a01740ca8019059e0dd402b803d008e03f4079806b0c9a0a3410c406b832a07e46898dfd18fa30146ee8deb07e605144a24057802241348fe805d032a006416781cd07ca15ac329865900d6015c06c81950c5e02540fc81691bed07e60ca851c82d333b49588da0812b0654a3b837480d703cc14893cc80bb00440ca82cf00863f2483391e30ad6194c32c80e306ea0a3c9e64011812a004402183e523de1b2201cc84f14f10046167803900ba01ac04a83e303f2093c32b816900221f0a127c2cf01ce35e20fcc2cf012a01fc167805d007201ac04a83e30a1e07e46048019074e17dc2ef928f013a195c2b3824f034a4a2c00d862311122dfc98183d11492293c525931d1499093e1678d7883f30b3c0b4c0df1af10176167801900d602541f1850f251e0e9c2fb803903f20d54317824f181a07fc2c98e0700ba039c6bf405d80ba0b3c32b828f10ba42f40b48e4507a2163a2c9c1ff0e2a1dd2127c2cf251e0d5431780df01c6033c1b9865719de0a3c703928d089907e61d891831c8e0ecc1db8e4901c6303201cc019059e01ac04a83e30a1e0e9c2fb928f03f208ac01c83b123063a9c1d983b71d52038c611403980d602541f1850f03f208ac1678019251e0e9c3178039087a195c1278b7d00ba0a3c1b980df10ba0f42127c1f30aae30543ed8fc5259e33cc0678c230056133201cc06b059e006404a83e30a1e4a3c0fc81f30456155c1d385f70c5e460c7538039049e) (ReplayFast.packedGroup 6 0x4e427dd0f520d913ae265818889af001427684d709d612743c487d10ee6423437044eba82a14b437083350236275a191c72d0d3e0c8a26cc69f06be1dac3b68761202240ac19093e31091135e00284d927861364151829d09ae136c9878a3089b744243158017217a0a3c25d868300ee1a4410a81b10c49135e26c82a1066e135a26cc2a10a5a12ec34184d909b6442431580170d22198c3129037023a214226dc2a10a5a0cdc26a44d98a5a12ec341886310ca0cdc348862509a9135e987906f10fa2b9226ac4ed09a612743c490610f8a1f1c1828761202240ac22589da89a72844a4689d6823752d489f85b4800b001408d84478336207a08dc00509da110c6398447093a1e243e287c70fa21d84808902b0ee6134c19b817102e6286c1af811b06161a0c88584951342263434f83210d6a40f411a8d8089a7442c2388473886e257a238c4ed093a1e243e3902b27c640443e287610895114e18593928897139419b886f0d3e0c82223c00518e6266c223910b1339111e2768683092a262c221817f130111162f28401822e1284276909f0e22404481588a8800b001420090bd066a111449189d10942053488b93fe888b1dfca5b8954880300146398923130a260c1f3d415054221f21efd4b712b50f66099880a822328543e689d8800b0014639811107b229dc21d8921107624721ecc4ed125212743c487c720220e2ea5a891c82234424305811114ee10ec21a83639ef652dc3948957129a254a088d0bd066a52dc837895a813f0c343b7400586c613b4221800518e624b4495892902fe03fc4924005a16e53941ec8005296a257a002c3db274a13b4221817102e6027c00283f10801001608d8111000a0e2c410400587b614042768443108220fc19c869f18c6100403685c5043e0014a7343d9a9ca13b422183df02e60f641f883e708031a7c44283f7900e1ad21ecc4ed29ca0f7c0b883d908e2127c1fb898d267625da1fbc38b0e4a40921efc99d01fe263a1ecd4e509da1f340b88f7b0e4a0e2c4ae40ff8c5603fc26b909a871740ac3c885e5267e114c7b64363893a50343e390110f8a3ea48488f7b125a139449542d39122053a0a8c4f30d3e0cdc0a88a1b109a1dac3b68761202240aca528321128e2a1435a82d30b8a020c2f088dc82a313cc9f1910106c502be1ef85dc814317a4181403f815e00fc00880a0807f028401f826102a20e2c8af84ea8717281c1ec8ada84c3068c3e7415182a228345ae904515c1054601f819f18ea0282058c34b0109028605080afa88a00fa050c0a109d62a54050c03f01424a049998b5716b6053c21284f120d61352050c03f0802098401f81a30e3202846cd8b5a8143068c225814f240a203c3ca880702a217942788d9b141a24044818b4d165e0f6c0bf8419112245b41fb838b088a111c306860f015e02c405087ba880323fc47e8bf716b909860a784f1007e067c15e8261064a10045968b55084211ca200c03f033e0af41308325029e13c42698400864b01e4192440191f223ec20044d3a80e2d5c59793a9240909860a78261168e2d242728b4a84c3053c27884d304c22d54239c5130f8a3ea426d4261802e053c130807909a60af40cf84f109b20f6c2f2920502fe201c407847302a21e544a144d991f210065fb8b5a84c30af40cf8441029e134c278869f04c22d4c59584a31712521a130c3db0bca48140bf880708e62f345f0815104c24ec420044d3882e10645a9444b886a441221cc19d069603348fd403f8872112c01f4439807e10e401f84d3132e249c26c88311329136628e814e89ab462450644d3829e13c42698a0b23121c94808893115bd0f8634183e11115134e01f81a5024e344c08a89d5145200fc0d28719127215021f5c949128d00fe01f84fb029e134c1f58839106e13c4493915f1332462426c8fa909461f144b985130c3610944ca44d389aa0d3c26944d592b21fc44cb403f89f6135401f83eb938a134a01fc03f07d5135601f88090f8a3ea47b984db2666135201fcf73094a053c30b803f15b9143e26384d70d9513ee27d8993029e159c50389c50a1d159e27891890e4a40444988ada89f72d5427d8a07069e143e2878ada89f7411456d448181464e221f5c9971ee62b7a01fc2cf0d3e13ec0a784ef239a20243e390112056251c35a83f107e60fac3d98be3171a2f7c21e80ed007e0e642408a2e8a3b3ff490243a58a3a265a0fbc4a7074a184433f81f68a832b8427e8b2e8a3b28a44cc43699dc20da479d450f932647745ab40959e42357c04a82ed05b63d5a05cd2250172063a282d01120561cb2195c71720223ea43e3832a89d7484c4ea44d589aa457c4ea44dba312282a26cc4e72372249a269c4d309ab2b847b9899889a7458c9098958899b06541ba44bf8042426a25cc76b0ee21d6485491150f1111b650689d527ee282a232d1a30ee110462b58c1687fb52dc56e43bf8822005a17dcceb0d1d0be6186833f2145053e17c83bf13ee0ff44bf901f021a2b1c0a78b3509ce0bec8aa8b3a87fb053c59a82fb22c62cea1ecc34714dd0efe0a78b3507b20bee1df89f705f62ce48228ac685f70efc4fb82fb26662bfa17cc2f915fd0efe17c834f15fd0be60a784651669053e0a783fd15fd053e0a789f722f62cec0ce90d8829f0bec57f814f12fe11b459c8d9b0971)) (q (ReplayFast.packedGroup 6 0x43443b580ed02360d64a15829d047d03b625d8805092e531a017c33701da0aec01787f713ad0aee34b82bb0cde26a215dd1790cc6201424b84bb0b760b3403b85730436058408691f1206e17ec4328d4281db169c076423f839e0a5a0afc11101f6027c0028bf50676057c24e865f06c608fc24e82ba86c70d541a988bb13b908fe98788b3116a28dc19e8f7b026a08fc1858fa9060217c430c876b08260d6414e8654857716ec8bc82bb0cc615cc3ff88b51aed0cee0af833b143216ac4ee433b86c60cec0af4363a61e2bb219dc5ab0bc10a8634286811ef1085ea4c8a108223027c07d800502220a8419d8c7322ce168c10b433b98e6459c1b184788543459c27682a118e624a4350833b299a0e2a150cc73125d085e987895a8223001404f80fb0222085c15094e514521fa449e42a18c2a4304a4c830b1231085e1eb8217067a130c804421794260f341504111842e001407d83d70a1604421ebc50b07b1085e07d809f000a148404f85bb057615cc07d8451022212cc8bc84552282471c6858681002e19e467485750ada145c10b8653051e0f5c6ee4111800a044423845218b760aec2b9815f096645e422a91c7087e342c340801719d103ee07d85208b67168490d80008a43027c6d685b288f71a6c406437f8d360dfa1b1c49d08f64ff41b1447b8cc611ec89a43138626485a261c30d061624fa052c67f2365027e04f84c3204e029400285c90a4231cc54a892a8b93130c4df809e8a43268ca728a16898702940028521098603ec27685c9093a0cfc17845c98cde2b8a2daca95141d14860528005098631cc2d1899a89872d847b887c7202213b48968aea88f316d44cf436392c2261c41d897a854324bc4ff847913e9029604f80a5204e0a82151c3891e810a860528005054603ec7b887c720220a84a5a85dd13b90a869e182a0854703ec0af82a30541057e573930f142503ee2288139032603140c48167032604e425d80fb02be003c09542a3868213b49878135227619fca0a900b1f0a1e3c8d9811b0986184431a863b15a62b248958abd07e90a860768f710fa21dcc3e387910f8a415c24e84ed08a219fc19f866f20a2114c9e591190dae26a426189d30c6a18ec895852107ea2742076c66f13ad029604f80050b6631cc53b9031137e039c21a80f101da03741aa84f728e211441a983371dda311c66d8cfb05460a84026802701021d5437a86f70e0a1c0409380b3016a02946b18363023a184443545b5a9ca284a2d9c00518e616a47b887c520ae453c7b887c7202213b40b8843710d516a64cf8597a426256a290cf4713a10f662da8a1307b224ba26cd21315d1135e18585ec89ab09cc758447b823a21aa238c33f0c2a5394837899c8223526451481110b51112e3b3913288030c2c4da435f8d42453c9098817159a01b456b40fb827212ec836847b225251a406280fa813f001404f835f035e06841aa8353066e0cb46ef437f8616411a1afc09f06be0dfc2004445a4262b92200c1af152a168c508437f86be001404f81af06fe28a42d9437f89da0cec26c8a29054213521afc005013e12ec276837f16c62d947b881af0f8a1f1c3e88a191f5240443b98339204a05c41af812f021a0a8ca638a6286ff001404f81af06fe2d849e18a1686ff0014276858f08e2284a0d7c1932739027e200809f088a06bc4d0837f152a24b21bfc6a12672263c47884b1130906be04f8401088a424419d86a129a61fb438b871b20220dfc3b090570f4e1db4190831f035e172432d84a109da1b541ae867d0a411116a4c8445089512c6036881688971a6c27f84ed088628a4829892b102e4ce43d9898d07b6260a222c33b0d4a22dc4aa4401800a100463989a48803027c002844b000a13b422184450b1e100499c819b132205fc2584445800a5394200819b088a12c204fc09f0b2e135c2d1d1611ee1165e00286af0d36165c19f85a28d5f13b434d833720a622dc26c889d102d027e002844b013e135c4d28f7315d9112e63989a2813f13b434f8337013e13644cf82a11ee242c43e38761202240ac22546a589da199481a91d48d2f276c337c11d0c19185619f809f125911e6099830d08f1183ea4c891c8803285c49784010bca27fa306c305292917b633f93d68bc317741a0906f14522b922eed3c315cd16d69e1833d0efe267a2d9ca0f142e169c50a45b188a222fc48e45a9925224bc80d892c8b4f0cfc964409f822e128404f45a3893a489c830830d1345165e5b0900513350d5e79d83571e41164e879876c8b1f3dec392902b27c621f21ebcdc906ae379a0c7c351031e489400b83d6831f0d4424a80cd092e063a2b3c6e50dc6125ca3a417d84ca05f41344013802604dc532454184ca4de4134402f86164182002c02f0009136e182895a805f0d54017914289af31cc4ce4111893a12844944005800a04448138005022206849ce42fd8c56005c83c427da176426a096c3050acd046e18583051461044600284d70a8214b408890bd066a4424276862b04fa0a4c26d811b1ef604d49878725025a2b548088413083605cc55f809d00f203da08dc4ed13b23ba44d9811d02e20c1408d41118a5a12749e1811085e31e243e287d11f521dcc7bd93ff13b1046e08d87170e361d643ab82f105f9159e1858a328a83135c002852d141e4c3c571451d8326) (ReplayFast.packedGroup 6 0x1dac3b6877120ae404485486d7274a144c30589c308260b242fd865485f3217c43091092296186c5d5415f95b6281c7bd87290f3a057c39d8b5685a713c40a7415f91ea1ab441a91092296186c3058b4705a62ca2096c0ed01f600140af8301025a0be205ec0bd26fd0c2e3db913885f30aec89c810d06b20be2180c2bb22720434180830a863338849eb430185760c0419e9139021a3ffc25e93ee8617275c3068a12859b12b4897415f859a0e2c273814f02be283419f830a859b42f419a82cd0616053c273815e8617053c2738a0913aa109423293fe859b0b3425d86ad106a23d437742cd86fa0e2a096d139021a52c2089c683097e44bc166860081f704b4185834101f60b04076811305e20d54196835307b2050c317832a861703b407d8113025a0c2c17882c106aa0cb41a98337028618bc18c832b83b201dc2dd821b18763cdc2d983b707623eec79a431989ce1f9c1ae83050fd228da185c2f1060352dc57342cd895a19d42d7868c825b03b418580fb02260bc419c84e7059a0be418c832b13b610044da93ff06021dc40e790a90f120b04251812d13e50cae273837f0d360c145404319867e0be2166c4e7095a01dc16685bb0432073c17c833f06020c6418289da863316ec80086630d2619ec9be8a2509460f5c4e7430189720d7217cc43713b9044e1788112842f10548b641138226085c18c411382260c0417c8313a7ee183a180c92f0626277217cc2f912590bc631084be825b01e49ac40fb861603b419583d501f604b4a5b8aeb20522ba2096c12d07ce52dc57683df068244ac180412d895a40a419d94b7159d03ee076830b01f60cac1ea84e7095a0e4ca5b833d1ef60bc47d484a30f8a402c7ff8abf0a2604b408680790b7e104c1b143e7a96e1fa451a43d98fd221ea1c9c0ed06560f541c983d9267652dc1efc4e70a2a2b5a1ecc33d296e0c0656081350946109c18043d7a7ee27d21bfc9dd06fe26a219dc4e706750f561ea843713b10f561ea843713b50f5621b84e513a10eee5148ae68673275c50893f714250cae07684d3065652dc571432b81da134c1f394b715c90a561038294842f085c1dd94df026229f45764217a05244dc0aad4b712c1044e4948217142503ee07680fb0226055489b83ba82ab03b407d811309ce0f5489b895d067222ac195817105da05521eac0ed01f60e4c08943bba96e257a089c0fb022610dc48e40fb81f60c6684183de81f7275c494811501f50c4649584e512450c2e076800506320e2c188837d296e402c1858adf10f640a4a078ae08623053c27389d508da12fc370861f066a0c44500437d86fa44dca5b895886fb2754189892686330014076831909e60e2c0a7837d0b1e0ff20afc15f07f90e2e50394b715b50df650584e514110d8e8cd83d48633282c5aa814f16b2139c0afc42506f9055616f831681f70cdc42693c727fd03b607680fb21ae057c0cd93a3267226fc6d6831909b20cfc0aa85ef2426112c51a4155931e26140aa89788633414c0d7d3c1102d057e00280fb137e03b419f815f0d420eec56f415f800a03b486b815e82ab0cfc94e40fb81da001407d831902aa44e4086833f035e44e419f867f021a165c2f7811b27ad0d6619f81af89ce1a84a674155835e0d6423984e7067e1a6c82093f720a6489c0aa866320ae128c858895307b24df47f14155867e1b441aa90c106fe05521acc99d09b6430218cd0d701d904fe2df8d9c81f7435c07d814f09ce0cfc09f851d0d42533209fc31918e2108420b830b027d03ee35080fa86230e2c9ff415f86fe4fdc51785ef12b104fe4c48937225625ca088c1931b9d03b608880ed033641a2076c0050222111c4df8dad029e2d745ad80ed133217bc52d845306c61db2076c1111b5a00142238b5b137e03b45ae4111800a04fc088815e82cb494c07941118d5a23b41888359095a44e40868165023e064c273817120221f1c3c484a30b0604421c5c41708c90c4635688ed16ae24345a0913909e204341c585ef03262b9c530889706220cd42c9835c871744e40868b4109e2267c0b890110715057e09f81af02bd0d665ab843715c10cee21285130f8e40443c8902b067504fe885813e857712b4339912e827f422c09f42a3899648ea09fc2a306aa0cb40108683018a14b41a884951efa1b9c00b82d505760f5c1ec813f06b2211483d43d9886e25721acc52d0d061254272835887af1ddc4ad435991c20f5c4c042bb8576044c1aa832d06b2371c3bb8ae486b31ddc57142bb82260d6209fc8e107ae005c25684250a261f1c3e890110f2240ac3b982bb108a4e940b884530606043449e90b308ce1a4c7f184cb1bf204fa1ebc985130625f419b869f083e42c428987610f8e1414190413f888204fa1c5c76d28e50d8e815920486b32cfc0768b3c86774cfc33182bb8bca0aec35a430d8816005a15dcf6d22360e1c60842a3800a053c15d81af02260a8a15dcadb291a2d52151c99509ca265a11fc6a7227219cc256844924761e6c082876321921624346415f82be0596089843712c1057e5b1948d15cd05460d981b50529044646c933681f7213456d40ed800a0c340a8409f89d6146a017d3750545001604f811117ea057c08880fb013e0014017834120de00bc27686a106820d541a98f7b026a3ffc0b28d470e4e3ea4086860b043a))) (q (q (ReplayFast.packedGroup 6 0x41a4209803f03ba0c0c541849f23aa29a481d88710cc60d6a0eec1a320d200fc0ee8da706bd07769dd82c710260cd434d81a31f46137c88284b521b640ac4a586b50cc6177c34786910642121410e81291815062e514818a830f28a44af411b8076010408d896115da068c2799069007e2b3c22182611b4e2bac0bf8ad8823700ec020811b080e00fc0d1865f030e2d14168882507362cc41c48f0c830f101c01f946509be19941a18fec823701044d281a5044a1c6401f8127174a4d943328d73075a3592020c041000a03f655a8a29156d03b658281a105324e8c07e4041800a01f402080ed017228a458f81a10e32369c58280fd95f251b458640ed800a28a45fa896e808300144b88bf50082068438c8b0720d22bec58b839b1e4d01060028b23119a25c44678b2109e60c1c52381a1233e53a403b82c3160e043409b813b0bca3ad407680fd015a104c21a843b00822c3c57d88d7162d033633290f9296902e60028a2912dd010658381a105324e8c3048b0f15f6104c1ed811b0f321e44815939907e900ee05c803b019a061c02089d714da0c9c28488a5028604b427c91750ce6498411f86ca830f1ab43d78327025a050c2cf412d828607da066c03b000a010455889bf1399010605c811506120b440ee403b817203340c3803b13ae2b9c53688a3114a0d141a58041146206647ba9225018a001c03a80ec80830c3c792403b817203340c3803b088a2d8a01dc0b9019a061c1ea835506fe0b1c34d88eb007e0d2c0cc9225028604b4091804100764432096c199095a4854265812d07024c4a1ebc3091e410e961848ddc86ff2a84163869f11d600fc2568199121e0d2c90a84cb025907766ab90a51e05061e0a1818703ba069411285b1007d07de01f8127207d07760c381af23ba28620d7c22521d200fa0c3c143033a41a445f803e819b02e406681ae826710740fb40cd800a03344e689eb13da1a6c47589e513c21bf44f4813313c610d41e040cd800a033455a8ab709e61a6c99c8dad155a2aac55984190c2217943d683f6826710640ee40cda426001459180cd21d22c5a066c00516460014099830909ea3e9457d84a721fd02e605c81870b52033405c81af030f061c940914506fd061e259837d29aa0e2a05cc0b9030e0d561aa8aa0830f02e4181800500fa0e9420394650346132c54181871372272c23d89c2874b001403e894f123625040ce9069150611ec01f40b9817206bc2d480cd87ae032e80f81872412210c06680cb074a00ec00b924087af275c1ead21314250e964869213114506be0028ab124262c7205cc0b9056606bc25a81a320d20dd4169803f066a0d2c1d2921313b6274434f914f116e205c4ec806d1b62274a1d2ca191dca27720d7c38b033a0d2c912906905aa10e401f81af03161a6c909895512ae12c48a741af824e25845d2853c8317484c4af40b986fa0dfc0cb8055035e02e41d283350316132c7d143a58d3613cc27f8197027200149098aaf2332110c40b87b31f46132c0c48aab019a4e420aac665129502e61d28197027213d40aa9343066a507454380b8874b00141c9d213112506be0029213156905560d7919880ab001455b8b23119a0b441c98b170cca055419a80548727001455b869f119e23340cb813909ea4d0c05c833507250dfe002837e873b40cc40a4393a0ca1d84a1c438b925e484c48e437f93da484c4e6437d800a2544909897086c731ac01f435d956619945894359827a059ca424355a42629b21a0cf9f04d90cfe1f98f5285a713b41694055a83a2a1c02a433d8aa220a219dc23b14f50ce60408702866f07b4a1f424d849a3242195c02b10350c5e1f98822862700b447b430b8aae23ba182c04521e1085e277879282bb4804364415187f62f9208cd04d023104b606281511f2d046e1ed821681f704e40c9851102b9030606090c481db0b0c9ea4005800a03b407d812d17ea12cc8a084c922861bf48b383050236249ca4c8a0a860b12cc8a084c922861bf41698a0d13320cf4a138ae082ab13cc18b412d81f604b40af8154853306849c1415f89ea51ba0aac0fb025a13d4224850301da0d540af8155206229dc339913922ea0aeca38843501ba03c44018049020e0e74a70852f0d323e841a9833718ce0a620aac30502aa52dc841895e82ab28a48418154860b1ccc27a86830042121ca3886df1b2a0c120afc12d0b3e057a180ce4d1ece3d6a0afc12d01f61ccc27a80ed078251c46ca830102be1a0c01084870dbe0c1683d889482bf24bc0af8a1886030c4c496949713b5057e4ee843b09fa27d2096c0fb02be409c00280ed01f6057c096814f14ee10d427b94711412249c4f78a010266129c1808a0d0cfe108a180c9ef094e44243058bb30f2e22420afc0ed000a057c7bd8fa90ed60cf41fe94b727a621f456f415f941611b44ea86e1060a0cd4a45412da96e420c4ac411ba1060e9207dc0ed01f604b40af811b09ce0c2c89c810d0ce645e415d8301060a0c64a4a886c863345d41c08c7a86030aec89c810d13ba26a419f84d6823744e4086867322f20aec08d8301067a0c6489c810d1ffe13c45a04301a2ea0e044318c7a82bf03ec09680ed000a057a17cc2df1ba5057e0af837d05f24524a5b84e715c2492498384a3085e0f8c55d42f9829e139c4ea830505f2283433f833f06ba) (ReplayFast.packedGroup 6 0x3a475880d103b2080c7a78f490b8e33e473d863702a10f9e2ea8d5e81b7036c6f243e387e63d041e28fba83d307a4790437f8c960dfa1efc0dd1bc90f660fd8f2087af4b740018c0e87ab172c32b43bb98863d04a2f802d0aaa4b9490d92da875b07f4790439d87da219a1cdc2791ea90e061458f5486ff16141098a8a86c70a0c67c435f84520caa11fc083010208fa1adc2611e910cfe6fc8f4082033d247a9865907da0402199c56f230504060808f40864303ac6f2429f81ce3792130c0f11bc9093e04e8f5304da0fcc0fb423f89aa33e210bc3f107e63d241e38f4083f30a2c67c41f79f763d020eec7751885014e2c0805303a106be06f9290833b4bb46214189a8be3d3a0b2cf41067e335a0afc2791cf504b60968b1a814327842f289ea807700ec5af80a1167d04b62b48b00823718fc2a894f28077046c54e85e5151900be002803b045200bc0a180b101720594096812700aa2ac485c815e825b059405c80b1025a00ba0c3c2bd028104b66af8117227200140968aae82eb03946f2415f8452335c0af9373057a4a420afc2291ea61b2411e819c823336e463782371afd02e60b28119005e02c40968225057a02e40cc815f06e504660b280b1005e050c01d800515620154093903f155d0156114811900a9059601780b107ad015625484f5078241a421f80e701e201520afc00506962ac208dc5e70bd62cf2058c03b0452046c05880350651046e0178309005e050c08d812716d5046e01781430b3e02c601d808584520cc2020c23718a900be01d808501620554017895b0082453c40b9011288a0af408d815f146200cc08692511591057e0088ae3053e3b820aac229024300d4198411b816200bc05cc23f13ad02c6909804080ab08a402a4085805e01040029213156100be020803b0172021427b9281016200d41128955007e51c4017895281634a040ba4085810a02c40d19069007e484c41282611b4e0e6c08d824f15d1046e1148605275e2b2c55f85eb204102c60c38229044a20c401f81270c0a03b408e8d70810b021494084b3206253540ca81dd12390216114811b080e00fc27680b10242491404289db13a219fc34d80a31522369c4e94121810a20c44ec40858346441411480850662181432883768163101c01f8229023a02c43178605024202144fe80a30bd2338400c8d70810b068c7d184cb045204e480f8843010a06241988019176e0a1c93e4121845218bc302803f023a19942f38d711ed23cc48f88fb114ae3982058c121016220c450a4121880e00fc08e869b23aa05542378807101e415c38f86d5066a0214418925113f5046e11488310c0a06946fe80ed81da26842f5898281db179c2f48984819b0b7465640b9808200ec08d812104520014066860502ca02e40af8229066600140768b15160a04740518d5b0032334a076c2d303f102e600280cd02ca02e40d780ed163d06be27981f8819b00145fa86fd12a225bc066896882bf28a455a411b808200ec1be902702be001408d89cd13d62794279869b23aa19940aa811d08de127c403880f13be415c3d586d308b60e1c5fa89e90c22278c03c938c823708a419984b3000a2fd426893390c0a05940d780a30236334a0d7c005160a2aac0a78b0315fa1a6c1ce815482cb05942f385e91609059658f85eb1605046e00d88af003203ea065ce4f19aa08c47574055990e47cc9dc8fb4808300ec1148005008201544cf8b1d15ce046c0658197007e04740b28377059629843f7934e82cb2b9c0cb84bb0686197c1688d4f1e063c2c183836514c2300403b8bad026e0a340b24197897619cc5d3865f00d5046e0658005163a00ec1148331265d032e002819f16390156114805501964a040d19069007e046c5768acf104a09842f58ac307361814810411b834644142099069007e4a0408e8831104a369c08d8b65168a2cc45a885e911ad046e08e811b0cca2d0c5528b26819701544b080cb134a05d60ee81952061032e02a819712c213cc065803f174a19940ba872110224d144c341978146261a065c22500ab00144b8902700aa001455b8b2309e6057c58b811d0cca05d43908811268a2c1a02ac00501462c1a020c03b045200140208ae712c22adc4ee92810662236c4214041807600140208a13133e032c58e40418452010402a803f023a065c94083310cbe3c846af8f0905c20b747ab819da3e2394a0cbc4b3125e065ca6a89a4832f24bca6b8413130e046e05185eb042e494202ad069080e06744974041800a25c44f681972062015201dc03b0082046c0d7832114da28a43d741af800a01f45508a71035e1eba08dc03b152a046c01d8041028607dc573835b15da0c9c2cf812c86b70d6c8e4803e86b705dc901943883ef00ec3248040823700ec020811b000a28a40fb810d022a045c55a8355a2722aba190c11503ed046e020803b000a192455b404180820d5408d8041007616a454a8ae705a20c845b183270cbe3c22190d04515cd08fe1dd8ae48237010401d800502362ac4588811d047d046e08d9139021a001411fcb1d03ef062c89d87172235046e0028b1b14522c72020c03b008213dca6e811a83bb167c1b1418b86924fba08dc11b0243409c53b800522ce25b405284350c22259a08dc00512e2001455b81210e3a2c5a020c03b0082046c0c581a3220a)) (q (ReplayFast.packedGroup 6 0x9c7a7863f06720222013cf531dc2335c044823b035600145e98bd703b2014404082a50ea21d342ed86ed0df21c14a5592d700a602cc729852b0afe04d41098c431e42009c3aa82f50dd2051c0a281030e19033e73d8f5301de076473d8ee11e9e18fc0808cf9019e0862080c005089903be0468ee11ea6076407786350c823d547a485d702020d5c77083051e82001419f8e52820308a411340ef9dc209ec044cdf519f100a60fb8ee1000a3d4c00081d91d6204942e2802919ae020c959402983ee049477080051cf63d4c00081d9011207dc01482651cf63b840928069000a3d4c00081d90426310c1b78257020233e41498f54805307dc0928ee1000a39ec7a9800103b200a4044cf4f0c7e03bc19c83cb188500a60fb81251dc239ec7a98001011219047a4802903b2095a044c00503b20a9c13d875119f2176c067808918860a6c9498e5280d3001473d8f53000207640b48f4f0af615440348ee10c7e07e466b823b185907e60b48f4f1ea601a4770863f000a39ec00081d903f2033c2268cf883f305a47a78f5300d23b8431f85511cf600040ec837b188503be7a98ee10c7e001409280ee80d33d4c0b48f4f1cf615ec002800103b201a466b81f9041e394c11e94ab00fa1cbc1358fc5048218c41fa8f54848308f425841f980d2335c73d81691e9e3d4c00081f91886001417b8eb1048201f4051833706b50bde0028235270d07e60348cd7000a3d4c00081f91ca501a60b48f53000203847a785511cf607640688cf905ee01a431e82ae80d315ec034859d1d621f6c13a8fc525b23d5217bcc4307720abe0748f4882d300147a9800103b216fc0fb8ee102d218d47aa82af19ae08ec03e826d04d2084c1458c4319f2009c152874f0e02093ca1842af9ea607dc77081690c823d2400081d906c24a5401482579dc200147a98eb1024a1714960416983ee3b8400085b70b5a16ec0028e7b1ea6076446384b9118a095c66b823b00fa09b413482131566310c027802708da0abc7aa875102d2175c37c8b1f232e4324031847306ba20ca12bc5bf000a16ec57b8ee11cf63d4c0ec827b05ee33e41098f211886095c14580d31eaa3d242e1841b0895095e7708005024a11b412b8f5486c30c147a08ee1000a3d4c00081d91ca608e419fcfad03510bde7a98e7b1dc209ec67c800503b2394c11c807d04ca0e5411c800502020e0213dc00503b209ec729821318863c842628eb1055a1d4437693bf1eaa0bdc1fe427b800a08e42ae82a70ea2176c95d81a9067e310a0fcc23d270d07de15c800083c709ec790411b8e2a4efa06cd4c11fa9035e2518b7a81ab159c590400181ae39ec0008f4f01b2046c7708f530c7e4ac406a8cf88237035c73d80011e9e03647708f53023604940eec23b252a335a08dcee103ce3d4c31f80051ca608e41f4826d054e1d4406786ed18ae33e206ccee11886079c027811b1ea5000606b8e7b0002310c094800118863d4c770832101b2078c1f48e5304da07740718f4883bb0c843208a5d03ba0ec41e4839d1e8107763208a51019e10842008cf88003036477081e31ea60c8400281dd00023d240808f55077e0ec41e28f4103ee335c26b92ad062d07de0008f49000a0c840f183e904923ac42e292c10053034c67c4001809e078c19080050c82297423682af1eaa1d441df86f9085e0ec4033800100520d8440441dd9ea63b8419081e3000a394c7d6829a820318d423640d99dc23d4c31780d91e9e1964329857b0aa2079c601859b19f21f6c7e28fb703ba0a2c0718eb11b56335a06ccee11ea600142dc832103c60fa40fb8c4301b2192c7a4810119ae09a41f8840103f104067a48ee11ea6033c67c8101080107de2dc81e3064218bc2368f550c963d2415787510bb61dec14d831303ee394a0f1c1e31e410ce67e08c5681b33d4c77083210c5e001432a8f552906036467c4321845208ec11c8cd71716394a0bac03d26ad03be7e0877481af05d473d8cd70642136415e8f5301ae394c0028a43056a01f43f785e71489035e002823d006252ac1f48735058e1bec5218a41084e310c06b80ef19f20ce47a44427809e019c213835a89b30c84002817519ae0b24167807d014628ea26bc04f28810c8673d81e90642310a23bc68308ee426a26ac54f12a1134e11993b68987001452144b9800a2c621dfc56b0ff50bf62a3838505fa0efa23ec47d29b10ece1d98f3f077230f21d9c3b3076a3102243c4871e9511e623c8f44896315ec2ab859b245a4ada0efc1df0db5126667b8c51047a33ba243ce4b04663aaa0efc1df03c207b460641df9c9631040ef8e7888f7112424c44799d5208cc7244039840a00e20b4c1b50bae05a2239c66d0e7111c658d8ab121d22c42237d0d5032111b67e093be88cb119462081fb1e3911960ff81fd1869116e00180b4877f0e0c1df445385020dba225c57d0f824b52222c90b1e810cde19b87dd0ef231948268f40885f0ec437c944084f709ec2174439a5de310a21bc04d016910be17b8f3a81ab03546f2442385163ac21e5c0cf19f10d5e124828906ad0dfe1e5837e880319047df82a91f964aba1fec2891e750fde14786a887eb4b5c0fc404ba8f64efc19e855b0ab239ec7a78f411eae081c025935686af3b841ab836f00f9095e17b82931e7505462b882570aa63d5494a88df04aa) (ReplayFast.packedGroup 6 0x34673d8c43035606b40f18f4f043e3d541208cf904e63ac411f80d119ad08fe0f6823f0de6244c729822901463ecc222424183da013c96c82610e7e3d2437d83b90401087e13f8c4303da013c67c82171e920ee4a778200842f03a466b823f188607b402787750b221cfc1d88709041b02d40f4c3f90881078e0d68e7b03c600042b281ad1cf6310c67c820d1eaa09847a481e907f6013c00092d50e7e1c2405a8087048a3ac2106c0010aca06b41598552835b06ac73d8c43000a3b840f281ad041a3d542be81691e923b840f2804f000a0744069820f800211646f99290841b39ec0d581ad18863b84000820d1e9e15ec06a81e5009e00140e8cfd703a10356145814101aa126a106cee103ca013c00280010aca1bc41d881f9183a0806000944100ce335c01588df1ca506b66218ee103ca00140008cf904023d3c2b281ad1eaa4efc0b4873f1f8a3d2437d874d005a0a942e0820584521d7a100cee118860794002800118ae1cfc7e286fb0e9a0a940ee88df03fb3fc40a041dd8452310c66b929128863ecca2f41ad8002172c67c8ee1188615943788585038206b40aec0ef096e172c1d4840b22ae4a8c1e7850f02ba19cc981936a838307940028001005a1bec3a982a50452429a0d5c2b7035607646218e7b000a3b840e08f4902d207747aa41f9800207de114915683bb0a4c1b741c1835603741bb41ada69218b20d5c2b7028905a631d811a805b0ec41e292e5005a3d020a2ccf91dc2076473d8001042a516410c85ad02d2051406c41698ba2092c113801d02d2239a06cc0051d62126c06c419d851a0dca09ec3b30279057680b850e8097172c2b2815d0b1a06cc378843122de12dc07784c7009505f6679823119dd05b62c681b30c560fda0b4c05b202e227a0aec5cb24c9051e2e581b10ae21aa20a2d1e3042904f67a18c3f076e3cf2081c4ad0cda1a32080c13d28cd03be1c183850619038e12585650b762f3a06ac21911bd016e335815c80a715b4a44404ba02e161a014c56526fe4bda000c00100520a14000802904de114c02980010096081c7a78f53005209bc3298ee10c7e0d8c00288c7040e3d3c7aa820503b209bc77081b3077615dc14086891e760d14590404b8052000414080010052014c137836f050a03541248cd7045200147a9826f1dc23d5431a804b1486088c155874f0f6a016c7a781ff067a310c10b824e80b700144638bd917aa06cc2c5856b0b8212dc864805a81ab00147a9826f1dc2077403e404b9ea609bc7708f550c6a00143298655064201f41248cd705561d443a786ed0f6a4bbc62183e30095014e02980cf819e00a4229800080a700a40008285019e3d4c770802900023d5431a80530187001414182811e760d0c1a280d513d1014e7a980cf1dc23d5431a805303b2394c11c80050002194c1068c4319160a6a029ce531ea6033c7708239005200041428f550c6a014c1f4826d013a038c52e84e71dc208e42ae82851eaa170c31a800517a62f5c1538fcd0ea21d3c2ed87b50d3e251c41581c128f61c5c061816c81c73d4c770855d04720a147aa8635000a038a029c0531ca5038e3298655060a1b747a0405380a63b82067c02904de0002028c23d19ad00a60028f5300023ac42e280290c5e01440678ee1024a190431f86351e923d3c7aa837f040e0efc1488c4307620f1467c804d1e82021c47492c10ab600b43a3874903f61dec37c8709062e0e4403289f10165033e02880291d623d4c000839b0c5e171431886331e9e3d242c5827704aa1aac67c8cd707620f1404382351e82087c3a1831680a300a475880051ea60004729823300a23b84132863501c601f2028c2bd1d623d4c729823300520014000807d04d60e6c31982ae80530004014805103b2033c101836f04ae0a3467c40cf80a207640148f531d6200140008e53046615741658ee1019e038e0448f54819f0a9c3a8874d0bb63edc1eb4089851e0dba034c7510bb647d2028ceb1000a3d4c00080511dc20494034829119f223a40448fb71e9e1d341d682a680d301447a98eb11dc2049403485c5035a00145e98f5501123d3c2a88579019e297443c8fcd054e1d443a6874f0fbe1f543de87b50b3a1a747bf947b0946521a067c3ad1dc102260008f531d6202240288ee1024a05f47d983e91e8203bc5c58b851e9e14bc0ff819c80d301440928ee1011200a475880051ea60004067806904d23b8432a80e31e420dbc621828d03f6095c67c40cf9dc23d4c00280691f663d047a98653171603ba028cf531d6200a404480cf00a20acc7908fb31e8204047a7820124ba310a080c25501df1bac66b40cf9ea63ac411482351bd2335a044cf531d620004729823301123b8413283e900a707c40f9805281130af4014405185660fa2014c001005207640288203040e049412b8cf905223d4c7a785511dc207640028f550af230b2028c0291ea63ac40028e53046601f4161826480533ac40028f53000200a4770812500a201a61488cf925ce23a2028c029000a049403e82691e420014770800100a2290c0fe81fb00a710e47a74051853e1952014c0291d6200147a9805119ae08d49db405184aa4d8c3474029800a3ac47a98e53046601f4132800509a63d4a013c4651dba3b241008c28800300040ec8f531cf6001403481f71dc200a40678cd70476)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7a034c00513d5019e259869480c712f40c5405b8942045c0a54059800a2792027c00513bd012e51489e8805b1044833402b96460d1c4f54029870e1e448158f6c800300b406d802d0072310c0028cf9009e3d240008f4f077200a47aa83fb0c6e016a014c27904ea39ec75881ed005500060278f4919f201647aa83fb000200b40258039000a0ad40148b0b1612109457e4059805a000415a90a68097012c06d802c809700b401c8c43000a33e40258e7b04163d3c02c8f55009e3d2431b83b907f6016e57b8f8f16150166016815f0097310c67c804d03b200b40258f4f00b23d5496c82610e7e3d2437d870907720fec22d806680b333e40168c4300b23d245b3802b877215ec02680011f56164439f8cd702a21bec729802b00cd016667c82170059012e6218cf9009a076401680390422394c015804f1e92012c7aa83fb25b21cfc37d870900c602dc0a18de502ee069a025c02d16ce00b41088e530002159401c804b19ae09642a9404f84c200b2025c00504624e1a016c04f1dc200e46218005005a012c73d82911eaa01647a781ff0c72290a02cc02d009e012c02c8e7a809700e4002804f18863b840f28a41148600b41ef8f49083e032451e402d809e3b8401c8c43000a000467c804d00b600b47a781ff148618e47aa85cb050a1634034857111be05b466b849b0c5a0fe4120402d9dc2310c1ec802d1e92016c0278ee1007200140008a43148218ec20f8f55009628f2016c04f0002159402d858b0b8233e47708c4307b2013c7708c43000a000401680890df6237c6f9875309360a9202dcc4319f201340278ee1007200140008e7b03ca290c02d8f4f18ae18e42bd873f1eaa074437d822903ba237c8ab8e530ade00aca2f806680b7310c7708e7b03ca00e4002804f19f221cc02680010aca01fc2e585850de202d414481c102ba1aa2027c04f010e3d247708f4f0c8600e40028c43077211f457b404f80b6076402782071e420a0c7298ee1188600140a08fad005606a40dd81bf1e820ba41f38f56809f00042b280871e92016c0ec8ee10072310c0028e7b02d23d540fc807d0846013c0028001054a07443a8874d0a46149c2ed8fb723ea4af4729825f19ad021e1ef805b80b63d3c7708c4319f201340ec8039000a00040618f550c720eec2bc8b19055a15bc3a8874d0bb61c143de81ab1d62171c043861322be02ca061c145188633e4142858d0002172c02681d900d215c410f83f902da18b202dccf903b23b8401c8c4300b63d5403f820700d202247a4863b0185022600080690ba2159404482510c050226770804d000a335c94882a504821d441fc86f9005a110203fcee119f23d540008565188601340028e7b25b205a42be873f1e92074437d8709045200b47da8eb1010e083202dcc4319f2076402d8e7b040e0a14034ce531dc20014758814125820a94292806880b7161400085cb0aca3b846218cf9009a076403f80ef016a06d4044854d00b6166205ac0011dc2001475880d903c6074429392c080ff3b840008c43009a07640e0807f214e022600280010452094412581d1054a335c729852327ce1d4203fc1d903d2087a01cc2bd01a2310c00280011dc201fc3178039011207c40ff8e531e9e237c322864d19ae3d547a480b519f20a0c758849b0b8e4b9c95540b591be18bc002804d01020fec05a87050e9a0aac071849a811300e403f80d1011233e40ce829100b2037432b4089807201fc3178ee11886001400080891eaa035415687510e9a176c37c870502363d3c1dd81ad1ca600ac19592e5028e07720d6c24b1f65046e02680010aca19347a483fb040202d41d883b501023d048c18cd68113013431780050002191c3228f491e9e0ee410086fb0ea60ab201cc0d1035a076403f862f1dc203446218005000233e40448f4f00723d5432b83bb055a1d442ed86f90236394c015830b25ca335c0a3c3b10665046e21e8fba807333e401c808983b20004322811b1ea901fe77080d1188602247a781ff00fe051c0568291033a3d5431c8a5d0332067c4d9893b041f04c4252914c828f01fc7708c4301123d3c0ff80d1000a000467c81471eaa18e41dd82ad0ade1d442ed80d50357093c00040d59dc2000475880d52572237c66b41479dc201340ff80050b1a0a141478eb1010e06ac77080050002237c0a3820f07f208fa03fc0d1035a3b8462180891e9e07fc0028cf904923d542bc863907760ab43a8874d0fbe1ef403f8f4907720fec18a92da80ff3b840ff80050c720ab43a885db000215bc03f824f8ba237cc301835f1ca501fe77080051d62021c969807f09350926621808900720342120c081047f1024152421f9dc200140008eb1010e02d4382874d054a126c0f1d1e3028100e67708f4f03fe00141428039035705047298fad065502267708c4307b2034462180890356078c0d680d083c73b847aa8f490c7600042b2858b19f20fec08d8a591f1e17020d5c1ab19f206b6146836e835702247aa80010aca162c77080050236170401686fb0ea60a94114820f11be180c2e880d48237081c1b7828101ab3b840028eb102824b42068c0d1057e03443178e7b1886001477081e501aa046c7aa40d59cf6310c0688ee103563d3c2bd81e50c5e013c0028001089a33e406a81d08357079400280010c8a19347aa81691e91) (ReplayFast.packedGroup 6 0x19cc03541979b1a374c1728e00801b001401781691182224c061800d10aa068c27b834321be1c948088197296a22f20d1c16910aa224c82288c8801b05a4449819b0019007e1588056801b41a406181b1003e00340db812b034635720d9c265074e015a0d1c5490a6e40c433c418784aa05a60b48187022e015c01a81b5036206dc03586c103460a741b28847036638e474e82331e3106ce0d982f324c5068e0c38169022e015c01a81b1036e01ac36081b503823bec71b82dd173e49d20c3c26902d3045c02b81b50362061a06bc1690346257408b805701ae2b8c112882515ba2fec55f84a115960e2405187d88347045c02b81eb15d6035c571928103465194783840715d2137c2098add159617ac34d84430146354c6d38ad483d71b84002834d1565035e0b480d7002a27648af933315d505a60028ab282bf0014558411384324fcc10a401d822e015c0af836b0299005e15a8056801f005c08b801d03d6150c29a86032516044c113800e82bf045c0af805682270af400bc005022613440b4837903d6231c45c8425002a215c00b881882270014268811302d2233c46580151452215a007c11700ae003c29a81cd14fd09a608b8330802f502400b425989763fac17f41e1922209a402b41bf84a2433a0d4c26b24fa015a0cbc6a31fbd01f621e93ec80af015c0df802e80af001403e80c71272015c00a81a91132065c2cf41bf800a24e403e41a9800a01f412c901d080e12cc06181bf0352078212cc00504b2030c6f242618612488212cd43d00f907863d786ad03c1095e0028b0081f7001407d4255800a224a127c00510e5059e0b38d0684573634a3c822b1b6507b6313945c837341340dc40519ea60144729414d9b1a37f411e8c7c822f07b4999802f03da031c1938117029907b606b893901620f740f640bd8c160292049c0bd002e10c404941138a96044a124c5ad27e1090609b82da847f492c919826c843f2a545b0421786d23792108c5ad27e9082e0618376840317d42fe90c9280107b606b802e83d342f4017414d889212b427c867322ea44e45bf86690d961b2491d879b009217f42678f9f020a05320f3c015005d078628580b882db01240ee4113802e03240f640d79272015a014c6b10cc60434014846680af139c02b811322be2d1448a89170686462409a87251f52035c80887c516624e9428983030826109416381e716c9044e02b80150225015e02b915f0d3e031c25681e91a1605b49da9045002a142c45a88b311320d0c09a81e101ae2b0a0f4c05722be05b4272904515d505b68228ace80af031c00a81e902da0e2c32f8057033e2fc20b6c01509ce12947b9816c80af12b468589d110a621444ee8c77229e0cc440e81e12152015c4e741e9802a082c7b9820d0402067c0f4420da426285a0f4c015242627fc0f48617057a2814251832513e9082e00a89d113b222dc4ee4201802a0c420f8cd7b05be35f20b6c16d13b907b629a82fc83cf416c2dc82fa82e745a40ba815a8227044c50c40c79272031a0b3c2eb19f9045e0cf93248227484c4ed40c7807e464401f80c7002a045c4ee40c78b4600fa02bc4210f95005608985950226064c06381e702ce015c00b81390a2214244008005002a14fc44983af242611ec34188cc82cf079c089800502e503ee212841f15f9031e089852d03ce001406383931199031e0898139032614440f384e7000a12eca74820b018e0444265816705aa43b407d81ed24260b445238201186638e419481f1056a3b1a063cab3156e19fc1a286a125322aa41068aad018e271a106c3ff07b62aaa105c0050fad08060c98de483f349ac6e941eda2d21cf40238d4c83cf5114089414d8d0a41da08bc11d143d044e08b8f73029a1a0c24a81e7000a20bc416814d03da044c0fc896c822712b408941f983ce00140a681ed057625bc08b82d112ce107ca0287c50f8e1d84808902b064507b608b81e7029a00144b4849d000a25a43e6910b12dd045e0f3800512a220243e3902b029a045c55a91d3150a2abc33182cc822f20243e39011022d07a6071846b0c2d079e1a7814c82e316e49ca411789ce045c0b8414d83ce129483888090f92432c8b1814c822f0014086811706a90536002814d156d079e838837c83c74da429c41e1859210f42dc81031ef219620eecfbb068107460f084b0835b08ec0d64055818601520bfc29d02fd040e3408102839f512c5ff4123907a048a0e0c2291971056614e81588027113c00941bf836228aa0ddc48f114d06b65ce833a83571a1489841a9869a1ada0cec1e7180505fe0e7885882e7046c0c9813909ce1e243e3901109f505b682c914e82d30014461415fa4e2306466c8bd082bb2dbc5cd8bca82a300144f34147800a2c8a0a2c00512d9046e24e8af281df0d0c6a340e389de05fa06dc0371bf9036604e91cb02e503566658ed504763cc2061c0d5018606943dc40d581aa030c19684f714ee26fc8139471086a0aec37083350167001416980d901b60164a1380b312d101660028059123d036e00280db155d01664f4805913c61ea402740d9800a03644b240db800a27343bf8950816702cc0b8910f0e2d0366387814e81ab0bc406140d184520cba061c50b016102de21d87e0816b0d4c7ac40b388a2001408b84d48113344ca7a8e00810f0014586407f800a)) (q (ReplayFast.packedGroup 6 0x69c03b84bb00d6125c09b869502fe05ac12a8091052902be035801f17b62f741118077097602bc2e98137036a05fc12a40af97ba174c18080af052e1a2c09f41b58602081c14b417f803e003412d81d30369017600f8171001a07c2018c0310ac6001487d403f82fe00fc02e41e9a5e20d4c6e6406b82e20974360804100d642946db406b80d601020eac005002a2c1c8af80ec82e3045c196415f818626c40af8a40819b0014066415fa96e01020aac2c1096e16e421e817103aa17dc2f8822a80830554061804102bd00a681584250bca00a20aac005008205540f4915f156d07a60208155000a07a485e8335057641bc55741e980820cb20aac01502a9071e31081c682ab07a40aa811703d300144e64193832646320f1c005002a2c6a0a2ccc118c20b9c67140d7a7720992063c145018e24e44d140c78da2012e06b804b03c60054106804b03c6098406381e9005a268a0f4c261145200b44d040c78096078c0f49139018d07a602581e3021a07a41a1887683d3012c0f180150419012e11480b9000a08a458f81e9002a012a114c005156607a4017801513d2447c1a48725202221fca5a8b1280af08fc02b41b9845206e20b6c16d00ad045e08b805683bb077402b4215842a015a157c54100ad0ab61148fe0803708a400d42ab84523372153c229176d0a96114936c854308a493f429f84523fd214dc22929750a4e11485d8852308a48f7428d84520f92143c2290a8906d60da8056850308a45c5427f84523bea13ec22924a909ee11491f084f308a47fb427784523eca04cc229013109b61148fae84bb097402b425f84be015a0e1c1c300ad073611481cc84a7094c02b425b84b6015a128c25100ad092e1258056848f091c02b42238446015a110c22100ad072611481c884d717cc02b4269858a015a133c2290c0909961148606815708a4055426384da015a12ac26700ad09362fc8056846b098c02b416984520ca2053c0a700ad02a60548056801f13d425480c3227219cc8ba8b7f046a05a436480490d4e3e7c0078460846b030c93086772659087e0028b12842f1e0c40e86d683d3001459041e3806e066625c811700ae07a45af83310d3e06645078343231203bc10b8725045a2a9a0ccc4b9022e07a4198821f0332078a10fc4b90696283c1a6821e83d308d45b085b503d20d2c25c4233856e08ca11ad3330971008ea5e80228467080408b87ee8403004400c400f801e0802115c00f111d089e007846e844b003c13e4215801e0a82105c00f1a8507ee00790c883e3003c5d041bb801e06ea060c00f0181048e007812283d7003c34341c7801e2fe20e2c00f20f5070600790d4836b003c75a41ad801e465a0d2c00f266d068e0078624833f003c3b14187801e405a0b3c00f0fc5044e007854c8047003c0114037857a00ce0d2820a805b059c03b819f090a201400c816700ee0b2c01981170226067c1b68281051a241c0b3819f059600dc03b8485022e015c25d802d0c0a0e9a01bc16700ee0b2c01981170226067c24284bb1f0e204c34a8f6f026e32c43399253050200da0b3c19f1bca068c0088117066231da0b1c47f0916058a096c1a904ea321a037c30700dd03b600289e0807700ec08b8005025903365788af51612107458c408d811a03341748a20819b376c1778d7c812f025c23a81f0812f341468382dd19f902360b38d1081131ff4035403f83de07ec6034037822e015c8f983670ac1007619a81170456015a00cc269012e045c02b808d003200740668047209600da00ec117003241340c3801d007e0234044401d830e025c046801d022e00648268057074a11a423384af01d9068e08b808d0032071400481c70a62025c02b8227006d061e00c811724fe0adc0468019022e47bc01e8cdd030e0dd414380f2830f023408b8057006e025a0acc159030e0b7c0d68d2a830f2dcc64d4159951208bc11a82df1959033668c87f50a3d00d61e980cd05be00d2090c2ad1fb21682066cec1197e08b474c4097811a061c6fe408d832a09a201aca891a5d0076046811700ae00d406b92450032061c00e80cd24fe47bc01e812119c23cc41168ebb012e3d9410c82851ecd048608b8057006a49145e840cd830e006406b808d022e015c01a9245003a3bdc670822d1d763cc434780978ad632c40e68e8128360bd478c408d801e00647e4811719ba419c2988533001a227a00cc0190083045c0908056803b0a745e84019803a01040c38117066222bc16c82db0cc21b1c27c80191b6d00760c3801c8083061c02082bd022e015c71b93230f0d010615e8041022e133419840418082045c04c818700ae0d941b383310d861aec06681b5012e0564457808d069605ac5c0872282b3045c02b831d0346348a04bc11700ae0d940668099049a1fcc0ac8096836b045c04c8b9117260b8c04bc4dd012e0d2ca2d40cd836a09340e081eb047a033465741eb9d820b7476741c1846e26f20daca9905c5068e16f874082b32e445138b68808313841268187022e015c15e88ad02b223cc0208cc905ca32120c3c1170c0a480416b811700ae00d416881951ba505a60619084801b00140b481871192224c006904510a9003600a800c830f00140b48893001a005442a8135030e22f408e81a3119a42f419a8d8e8347127400a924910a9061e0c381b1036e) (ReplayFast.packedGroup 6 0x138201ac4bb0082014c01a868f201a05841098db6806b01dc15c80530082465409c813700ba0b6c01a875c80a7014c15b805302d2007a029c4bb010a010c03b80530d16086c095819300b9014e02180850d021ff4029800d00821a3c2df85b7035a067c22b80b30996041c363925300d618a42e880ba81671a3c2df800d010a1a0402980430b6e067c0d6868322f201dc24281950926123c24480c30bde02d405980dd03da1102059c6c7098e030c0599329019902d63628fc281674bc405a4085810a010a04cc0d100b90216a5984bb0d220e7c8ba8d19010a17bc13c805c810b01dca5984bb0d220e7c8ba8085032a05a40c9803e810b346436086c309763e1c0b1918d0922017409581530cce021204bc9ab148e438c5204085813205aa031c20100850166031930680af00544b54033853a306401980d519ae010401a8ce300ae0734299943519820b846654033853a08ec1168f531d76010401a8f6900b2011ca0d803280b308ec7a9829d006a3da4020822d1d76073429994351e320b8479840578082011ca0d814480ab0014520405389760842021c08502e100e600a8a4080673c641738d70802700cc01b8012806712cc18d803907c200cc061850709ea0f04a38946f008610d40108055012e078484d80570bae073a009c44709660c6c01c83e10066030c00980b10366010c26490030512426a021c4b31f46039c28c401381fe12cc18d81bd001a141c2ba80c1066a004c10e82892136309c11284c90d3251c4a3781ab025e014c54b817a802712cc18d803907c200cc06181e1008603fc01c81bd0d0612cc28393f926f20aac29d80a700b2068405b919f0026048a02cc00d037a15d40608335016610ec02c40b3801a06f42ba80c126f20cd41cc910501be3f9402cc0ff063602ca029c05901d900e60de800d034500ce25980390066146201cc0f11f4600ce2648476803b001446440198bd63d4a008c039022e05d400c8039022e0074008836b006500e600c8011022e00e40ca81548073004400e811704ce056c0ae827d006a45e2008c5d100a6045c728801104c9006608b8019010a00e42e88117003209942b8801d0232045c0ba80198072038400c801d1be6050415e83728283045c138929081c30804875403981c20ddc15f803881c300e408b8011010900e608b8019003a116408b801904ce0074019c2332505007600e80df01c205cc1bb401d82e6007446f82cb006600e200ecff1022e00740b98140803b05cc072801c82eb0afc133401d803a0dc20b9c201010a01aa0b5c29309b9057e0be8c5082b7045c0aac15f0281046e056820e81fb056c0028041001a03f40b58ab1002a27341788aa302aa2adc08d924882d7459c07ec0fd0a160bc401740fd85e200140ad8ab1002a03f44e6415b82b620c41678117008205ac0d7803882d7045c02082a70071057e09291e308b1056e02090ea82b30e8c207415789c652a2082c135020900c611b803082a729fc12a413fa3e608d209dc1b70cba044a091c00d0245041608284c10315041627f867f0f624d52058cc8704c5025e27a80c32616234c9b88fbb190e015a048c4330c460324207840d0906471201ac12b01a2006413d8097020a02c4148803d05560a8402085bb043209b401a8207050a096432980910612031a095c6c1054206c40b4820b0031041608285df01620aac020827b0aea09b40ac41058522002447280b1055609ec020812b04760412095c27f0081041666082df18c10356655822f19c102c615580d5012f1b04042403f80ba00fc0b98117065a511c0068041034607a201fc117065a19c436184bb00ba003401f8253048e45a40ba81cb012e096400380090016122c979816b03460d4c97880b1052d00fe08b866300ba0cb4339812b288e010400b8105092e055c0a9813b05fe0b8c979803e825701040af80051b1228fa082d447022e0cb4006804103460d4c978812b271e045c006832d03460d4c33886c30ce612ec02e8667120a041417f848f03f606ec9bb8223052d04ae5de8bc505ba2e62082c117065a19cc482805d25e6199c00681a325e20d4c33886c30cd612ec05882970446044c5ee8588816316140c38bdd0ba5025e8b4817502c1017602e813f012e04140954097800a198c02080c3022e025c0a8896b0fda2c443398b1b294e0cd437080b0812f056c09f80c7012e01740358df71bfa18fc00f8dc882b73dcc020413f84d201ac006811704160cb2095c09700ba01ac08b812b04a615d409f820902b6063425f804a82b7003408b832d0ce61b0c33381bb05fd04fe09f804102fe344a09fc1270ce60cb2095c05d0256010204bc05d022e025c0828fb1065a01042cf80ae820b3ec4120906c812f025c02e8041027e05c43398104827f01040ad81290eb90416082812b83f23772082c1c3025204ac0828f86812f16fc08b8097024e0e7c8ba832c812f01740208097040e04fc0bfc2f91bb904fe68285291a0d02be002854f1a25024604880af1d9e3b0416f8d3c815f02bc09f82df1a7e18c469d413f9d9a18c476840af9d8618c475f4091812218d431f8d6b1e260b7c79540919e52024416f8d690c7235b2048cf110c723c5202ec05d022e030c00f81a700ee00341248171034619cc36186bb030e0d4c978804b044602bc04886672329024608b80c3003e))) (q (q (ReplayFast.packedGroup 6 0x445824067802225ba02ec0111561016e00889e880ab00444f2405380222732027c011156d00f627c867302d100e603c8008806f01dc1e880088063454c0ab402d802600140088351018614b402b835905aa043a006c00d02e500a60ba813f0ae217fa004c005007e000c0148fa9001100a600887c515ee00a427380370a25002600880092312013a014c011000a2bd2007c005002200a449a800f007226ac02a824f005a071c26180310f8a3ea401e9075217900f60088a45001e00e442540318022055c51d402d8022291c0148935001e00e44d58055049e036c9828a2924920164305906f148a128c51f831922ea44e451c84c3072e047c04980fa805300440078055007226ac8928335005200b43159480805b004404b40298022003c02a8a3d0052107c5218413007226ac160811b0022003c01c8143034e015427380d901f100a6008800f00aa00e44d58a3d14be0cd40148a39147614343059481260900a6008800f007226ac02a83bd0f8a3ea40bc80ad0f92432c3e387912022139c0a181a70262129425b802d098600c451d83db0902005c01e809d01e6017c1e3805b029628fc0149175148900f600892cd02de47a40868a3f22722912018c011001e00e40a181a701c100b61d8862f058210f42dc8ded024236fa007c011000a00b400790271269003e0088005005a13dc00789c11485003e0088005147600b427b824f0c5e29dc0079471086a28fc51c87a9147900b60088005148a28ec0168031220900b6008802d000a10ec21a843f147228f486184c2806300440168005148a066c51489aa805b00440028013148d00963268196801700440f140098022041a001c0030b5e00342d282c10012002c058813f0ba2044c2dc80fd0c5e02d40128123010a057401881631bf605b4336802d0279002e001803d00120b040058025816a05740f780ce8017004400285b9013a03f451c8a3b00161bf405f8a3e8017004427880550842128c88e400380120b040858011001600f400482c10c5e014c05a805d02ba07cc01280cd00060344311864700c6001496340538016003410a806680170024005403d8b76076400482c101fa0034317815d016a017400580c1042a09ac1268805004a033400180d10c3a27e408181270eba04f409d802d85de045a001c5570ff21f6c3ee8fb70e624b7400190f6804b155c12881230616074439b81190f7e0a143fc80d0801701740ae8557058202d431781450ca60a141458119033a0442004c2c10c5e0024012800b0ca619640168175007a02d404480cd0176034c088403d80120b04012800b0ca618bc016817b0d1d00b6142828b016a017408c92b10221002e07e85bb1942002ca2740258012003410a8025096603f422a869526ce3284005c00b01290096004800d042a097c125802d26ce00f4012873d0496097c160862f016a048c06681630106014c0a1806f0c8a1934068806325ba0fbc37f406f816e01740bf81ff0b65014e03780fc805b004416082f10c5e076440280b5024600b406680c500a6020c95a82a902220354068874d29820a3c08c40098582068c1468009054a04220d1c2c102124a54019419782c602dc1da806280df004403780ce832b004401641938022005412b418d81ca010201bc011000a2bba008c0370021042e06080b502160572016c02d1b25032e01680ca831700b424c4189805a121a0c3c02d08f105fe0168188825b00b4096416d805a05b2013c02d004d05f6016845882f700b41574095805a02520bac02d03c105ce01681ea82e300b470940b1805a02c20b5c02d199d04fe016813e82d300b43654165805a33320b1c02d1e8105860168ea682bf00b466a415d805a394a0adc02d1c9d05560168e4682a700b40d44145805a06ca0a0c02d177504f60168d5e826f00b45c3412f805a365a095c02d17f904a60168cee824b00b474f4123805a335a08cc02d1cf5045e0168f56822300b467c410b84720222084c02d02a9033e0168f20802300b400880ce820f005457a40ff805a057a076c02d03bd03860168de081bb00b494140db814a291a06ac02d1e7503460168f54819b00b475840c3800a005455840c1805a07f494840bb83b2131205bc02d188502d60168ee0816700b40ee8164815f29d40e4409987f610da046c3b507de514ca214089805a3d4a042c02d252101de016813c80d700b427c89af17da06e45cb4063805a3d2202ec02d1e9d01460168de2803300b400c4043805a0492020c02d1bc900d60168050800300b40004033806600b60168043022e01041a88034805b010c08b802c808f03c406d404380c605a2020c6e1006b079c016c02d0082030c0d38035024e02ba01ac043018600b40d38041006a011c89c8d1301a2017470082ed1bb900d6061802d034e010401a91390132023201ac0c3005a069c6c681d9095a114402080351bd645d4068806b00ba076c6fe819707e63f7463e4047818600b40d388d1008e04246e980770522017203bc0411c020b846ee4043818600b40d38043095a00b4020867309f245d491e873d032d00fe2858013005d00ce0198ee0806b117c22e923d032d00b601a9447005a12ec006803f02220694083810a807f00d40b4803e80a7001400a8345163900d601a84bb00823dbc347900d0d02014c650808880a701040b0812905ae) (ReplayFast.packedGroup 6 0x251c086809d0026003c23384630cc6131c359880f2152144c0ab8413010a036406491708027139c3928fa920561f149f188d50a26104c042801700720092007c69f0d5a0064273800f01124e7c35a856f0946203c95190a90a260024042400f8d5a0054002918900b500060a18001002a0652003d18900a500060098007002e007c0078027016e0004030801a803f00b40058013000e005c279802b01e6007c0e180a90162177c34f86b5101e1c7c4988010803f00ac079802d0026001c00f8005018a03440a180d3095a079c0e0835116ee06441ac81c50545007e06280a7003d004e00980df0081004e009802b01e6064c05181228027017c01580f30026008c08a80108047003c016800b061e48fc0a44013805603cc00280d1018a01d4038801301be029c0114013800a00ac079802d01a200cc009801f044e0d44017401f803e002c110809b02ea173c01482f1003900ce00280d1031e00ba016c02b01e6442c01581e701e500ae0a1817703290026064802d0012103a012c0c901ed007635680b8801310c4004401b8b720022009c181030606140b3400b800a006c00580690106004c07c801d010e016420b806e803b006c00980f9001601a4064801d001202f49bf401d800a00d400dc013003a01fc00d802b006603247c684c70c16004c07c8fa5004900ce216802a8037006c043402b801200140158067094e00cc043933900d210d400980f901920294082860b02b100ae0028033010e4ce4009802b0066021c21a81a12742131c0048005053201dc24f8443267201a400980f909fe0324847840b0c160e8c33f8135042d00ce00e807f0026006a00ec091010e0f34002806f0012105421f80628027004c002800b00d2020c00e91d100cd007601b933b010e0014009808309ce00740198fa90f8a144c20f81c7003100ce0098032806f00240028013006b020c27384a30f121f147d4803380164624034401b81f2184400d819b0049006e07c80050036019c25a806f006604e40628405013e0cd421d929d001100ce002806f096a03e433f8069005651b42019187001202b41d1843b00f2012c07a401b803603e2012c0a500d1006e00286a1229e04cc40b8009274601bc0368076800f001c0c6801a800f009405b800711c600d40198123008600f40aa8129008e011401b816b0aca07dc06583ef076a020402683fb01321c1c385877b0df21e841c7838d00ca10a42af84e8808b001c0238123008a006a023c007003600cc2e882b904de0124007403d807a00cc02385d1000e006c1378049853e03b2023c123046202dc02381f50249011e09180b70086001c07f8231004a05842b188e3003602340b5804581e24872021c007003609cc06e4033816e0094003801b0112010c02382430112054c02283130ef61e7c1da83ed085600ca023c0070092006a022c2730315010e0b2823d02a900d60038035004a006c328864f006d001e09180b7000e009400d8045006e03c4021812f0e8a0142022c29b0035010e0128037003603c4039403d8086006a003c01b04de001c023801b0406009401b856b015d001e00d82030ae2072400382c1040a075a012c01b0582009400d801900d6011407480e50002182401e83a1011205c413a81870c7a0622019c275006501ae00d807b00320094044801b025a00cc3198243009303c40a6403382be08f40ad402580d600940198049227100ce019806b016a030c7cf407b857209da035c03304cd010e15c800e804b00cc012856f0732006c12280dc80670b0400d402580360ccc01280330ca2193c42e403384ce02d40614025a606112419980450ade006c24683ab0582099c14380b5033e0ab200dc0330086009402283330ade4c0c255801b015606fc045808f00d601f403d848d07560f0c05089af016501ae1338205033e01aa03dc033008600941999303095601f403d885d0502030203ec0330086009421e8332804b009403e8000810b036c06a8419000a02ea03ec025008600cc03e80e72062099a03ec4b30086009454d8266804b010c012807d0011010e019810b252a010a019c085006502d627b800081670f5413240a1899217340cf80d6810b05f40508df30109028605080b3087a00240858fbb004902ce07b828b0cad028605b85d10166002405080f7050602d2061d471000102d62b285d11ca216f405a811903ca003a050c565014102ce05983b11f760302059c5650ba2009472840a18c9a3942039cd210255008e0e0802280b7028402d404b8c12178a012c02502fd008e0808022807b18241cc402d8752002200cc019009642f419a802d0332012c00c86a306a20334837803d01c100b6009804a8033012c00c802d0199006606780c700fe030c025801309760f84000801900f201cc02080df01d602ca067c07f0186012c009869f028614040bb84ef0332033c91784a527ca04dc3e287c70ed240449cd40cd800a016a061c0050199004600880c280af004402b401d8022007207cc011028d03ce008815081c3004410f40db802203ea06cc01103a90356008825680ff004403f40878022021a034c01100d100ae008802a8143004405040d3802211c2068c0111181033e00881a6819b004458140bf80222c0205dc0111611025e0088b16812b00445884093802222f2041c011163501de0088b1480df)) (q (ReplayFast.packedGroup 3 0x3ea400a8005000d002600084ed000a003408e8008801b00bc50f80008013004402e80532602013a000c001000a002402b8194801300140048095001a00bc15d802f001f0014005803b01124d7405f80190d06001402e802105a21a7c90282d7100e05043b080e3063e3ddc05d400d800a002404a800f01e60034017400fa116079a006c2c1001a002c279869f23120fac0778725013a087481589a702e9002625d8015000a00240a780550126457c04b81c700620062004c0030032002400582bb2272043486e90110f8e055c06c40098032139c00790110f8e23542898157010a03643158008801f1a7c00c84e70f4a) (q (ReplayFast.packedGroup 1 0x4002800300ba46440294003800e002c00085ab000e002c001800f0039001e00080050012001c02e910b0e3a03ca003c0011ee21f1c80894b50f8a) (ReplayFast.packedGroup 0 0x7e000400180108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28999 : (runProg 6 (evenMask 217) (s28999,get4 s28999 0) p28999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h64 h72 h78 h87 h90 h91 h92 h93 h102 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,Z5292,Z1009,Z1009⟩,⟨Z2018,(R Z6774 u16 16),Z2018,Z2018⟩,⟨Z2782,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z195 1),(R Z4318 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),Z5472,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2227 107),Z6934,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7563 u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4689,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1383 27),(R Z5763 u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,(R Z7695 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z751,(R Z5031 u102 102),Z751,Z751⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7299 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1071 87),(R Z5319 u102 102),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2060,(R Z6808 u92 92),Z2060,Z2060⟩,⟨(R u87 Z2822 87),(R Z7425 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4448 u90 90),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1216,Z5502,Z1216,Z1216⟩,⟨(R u43 Z2246 43),Z6963,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7593 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z500,Z4928,Z500,Z500⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5785,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R Z2486 u128 128),Z7200,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3458,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u72 Z821 72),Z5052,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1782 u102 102),(R (R Z6348 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2653 u60 60),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1122,Z5377,Z1122,Z1122⟩,⟨(R Z2096 u102 102),(R Z6851 u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2856,(R Z7451 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4570,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z5623 u90 90),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u45 Z2307 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3202,Z7639,Z3202,Z3202⟩⟩,⟨⟨(R Z559 u91 91),(R Z4953 u90 90),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1582,(R Z5831 u102 102),Z1582,Z1582⟩,⟨(R u113 Z2515 113),Z7236,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z908,Z5215,Z908,Z908⟩,⟨Z1863,(R (R Z6530 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2677,(R Z7338 u16 16),Z2677,Z2677⟩,Z3741⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨Z1141,Z5411,Z1141,Z1141⟩,⟨Z2202,(R (R Z6916 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u113 Z2937 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4628 u102 102),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1311,(R Z5642 u90 90),Z1311,Z1311⟩,⟨(R u45 Z2330 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4990 u90 90),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5865,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z7268,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3589,(R (R Z7829 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z993,(R Z5269 u102 102),Z993,Z993⟩,⟨(R u109 Z1931 109),Z6657,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2745,(R (R Z7364 u16 16) u30 30),Z2745,Z2745⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z5299,Z1021,Z1021⟩,⟨Z2043,Z6781,Z2043,Z2043⟩,⟨(R Z2786 u102 102),Z7406,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1189 87),Z5479,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2233 107),Z6938,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R Z7569 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4702,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1416 27),Z5769,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3388,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z772,Z5036,Z772,Z772⟩,⟨Z1742,(R Z6269 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R Z7304 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4070 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5325,Z1095,Z1095⟩,⟨(R Z2071 u8 8),(R Z6820 u30 30),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨(R u87 Z2831 87),Z7430,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4456 u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5608 u90 90),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2269 107),Z6969,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),(R Z7599 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z509 u90 90),Z4932,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5802,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2496 49),Z7207,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,(R Z7759 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5195 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z6452,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,(R (R Z7323 u16 16) u30 30),Z2661,Z2661⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R Z5382 u102 102),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,(R Z7455 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4582,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u72 Z1243 72),(R (R Z5627 u90 90) u102 102),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2316 109),(R Z6999 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),(R (R Z7643 u30 30) u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4961,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1591 27),Z5839,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2519 113),Z7240,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3524,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3524,Z3524⟩⟩,⟨⟨Z932,Z5220,Z932,Z932⟩,⟨Z1879,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2700 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3760⟩⟩,⟨⟨⟨Z165,Z4246,Z165,Z165⟩,⟨Z1145,(R (R Z5435 u90 90) u102 102),Z1145,Z1145⟩,⟨Z2206,(R Z6920 u16 16),Z2206,Z2206⟩,⟨(R Z2970 u60 60),Z7497,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4648 u102 102),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1321,(R Z5648 u90 90),Z1321,Z1321⟩,⟨(R u45 Z2334 45),(R Z7055 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z7664,Z3317,Z3317⟩⟩,⟨⟨(R u109 Z659 109),Z5015,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z7283,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,(R (R Z7851 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z997,Z5273,Z997,Z997⟩,⟨Z1950,Z6718,Z1950,Z1950⟩,⟨Z2750,(R Z7379 u16 16),Z2750,Z2750⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5305,Z1028,Z1028⟩,⟨Z2048,Z6788,Z2048,Z2048⟩,⟨Z2795,(R Z7413 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z231 65),Z4368,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1193 87),(R Z5487 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2237 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),Z7574,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4716,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1424,Z5774,Z1424,Z1424⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7186 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3433,Z7723,Z3433,Z3433⟩⟩,⟨⟨Z776,Z5041,Z776,Z776⟩,⟨Z1755,Z6302,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7308 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4088,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R Z5347 u90 90),Z1101,Z1101⟩,⟨(R u72 Z2082 72),Z6831,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2841,(R Z7435 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z318,(R Z4464 u90 90),Z318,Z318⟩,⟨(R u87 Z1228 87),(R Z5612 u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2273 107),(R Z6973 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4937,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5816,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2507 113),Z7225,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5203,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R Z6460 u30 30),Z1837,Z1837⟩,⟨Z2666,(R Z7330 u16 16),Z2666,Z2666⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4202 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,Z5386,Z1131,Z1131⟩,⟨Z2155,(R Z6892 u30 30),Z2155,Z2155⟩,⟨Z2882,(R Z7459 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u72 Z382 72),(R Z4592 u102 102),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5632 u90 90),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2322 109),(R Z7004 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z7649 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u16 16),(R Z4981 u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),Z5852,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2523 49),(R Z7249 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3547,(R Z7791 u30 30),Z3547,Z3547⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5239 u90 90) u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1886,(R Z6585 u30 30),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7349 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4254,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1176 87),(R Z5442 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2214 43),(R Z6924 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2983 124),(R (R Z7511 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z399 72),Z4668,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R Z1328 u30 30),Z5754,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3328,Z7669,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z5020,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6068 u30 30),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩,⟨⟨Z1001,Z5280,Z1001,Z1001⟩,⟨Z1959,(R Z6732 u16 16),Z1959,Z1959⟩,⟨Z2762,(R Z7388 u16 16),Z2762,Z2762⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u92 92),Z5312,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2052,(R Z6797 u30 30),Z2052,Z2052⟩,⟨(R u87 Z2817 87),Z7421,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4438 u90 90) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),Z5497,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2241 107),Z6959,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,Z7584,Z3105,Z3105⟩⟩,⟨⟨Z475,Z4921,Z475,Z475⟩,⟨(R Z1439 u60 60),Z5779,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2482 u128 128),Z7191,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3452,(R (R Z7729 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u72 Z811 72),Z5046,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R Z1778 u102 102),Z6318,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2649 u60 60),(R Z7312 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5373,Z1108,Z1108⟩,⟨Z2092,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2092,Z2092⟩,⟨Z2847,(R (R Z7443 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z328 72),(R Z4560 u102 102),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R (R Z5617 u90 90) u102 102),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u107 Z2277 107),Z6978,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3189,Z7628,Z3189,Z3189⟩⟩,⟨⟨(R u107 Z545 107),Z4947,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1575 29),(R Z5826 u102 102),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2511 113),Z7230,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7773 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z894,(R Z5209 u90 90),Z894,Z894⟩,⟨Z1856,(R (R Z6492 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R (R Z7334 u16 16) u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,Z5399,Z1137,Z1137⟩,⟨Z2178,Z6905,Z2178,Z2178⟩,⟨(R Z2892 u128 128),(R (R Z7473 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4618,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5637 u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2326 109),Z7012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,(R Z7653 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z606,(R Z4985 u90 90),Z606,Z606⟩,⟨(R (R Z1646 u16 16) u30 30),Z5858,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2527 49),(R Z7259 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,(R (R Z7807 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z989,(R Z5243 u90 90),Z989,Z989⟩,⟨Z1890,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3789⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4299,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1181 87),Z5467,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2223 43),(R Z6928 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2997 u90 90),(R Z7534 u30 30),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u72 Z403 72),Z4678,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u27 Z1367 27),Z5759,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2361 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3353,(R (R Z7686 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5027,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1678,(R Z6170 u16 16),Z1678,Z1678⟩,⟨(R u49 Z2576 49),(R Z7295 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩,⟨⟨Z1005,(R Z5287 u102 102),Z1005,Z1005⟩,⟨Z1996,(R Z6766 u16 16),Z1996,Z1996⟩,⟨Z2773,(R Z7392 u16 16),Z2773,Z2773⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,Z5293,Z1016,Z1016⟩,⟨Z2020,(R Z6775 u16 16),Z2020,Z2020⟩,⟨(R Z2783 u102 102),Z7399,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4330,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1186 87),(R Z5473 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2228 107),Z6935,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7565 u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z429 u13 13),Z4691,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u27 Z1385 27),(R Z5764 u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7176 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3375,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z752,(R Z5032 u102 102),Z752,Z752⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2600,(R Z7300 u16 16),Z2600,Z2600⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1072 87),Z5321,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2061,(R Z6809 u30 30),Z2061,Z2061⟩,⟨(R u87 Z2823 87),Z7426,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4450 u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1219,Z5504,Z1219,Z1219⟩,⟨(R u43 Z2247 43),Z6964,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3134 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4929 u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5788,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u49 Z2490 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z7744 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z822,Z5053,Z822,Z822⟩,⟨Z1784,(R Z6416 u30 30),Z1784,Z1784⟩,⟨(R Z2654 u60 60),(R Z7320 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,Z5378,Z1123,Z1123⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z333 72),Z4572,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1239 72),(R Z5624 u90 90),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u45 Z2309 45),(R (R Z6992 u30 30) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3203,Z7640,Z3203,Z3203⟩⟩,⟨⟨Z565,Z4956,Z565,Z565⟩,⟨(R u29 (R u27 Z1584 27) 29),(R Z5834 u102 102),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2516 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3517,(R Z7782 u30 30),Z3517,Z3517⟩⟩,⟨⟨Z921,Z5216,Z921,Z921⟩,⟨Z1866,(R (R Z6532 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R Z7339 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4234,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1142,Z5417,Z1142,Z1142⟩,⟨Z2203,(R Z6917 u16 16),Z2203,Z2203⟩,⟨Z2946,(R (R Z7488 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z392 72),(R Z4632 u102 102),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1315,(R Z5643 u90 90),Z1315,Z1315⟩,⟨(R u45 Z2331 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3261 u128 128),Z7660,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z5012,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5868,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,(R (R Z7839 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z994,Z5270,Z994,Z994⟩,⟨(R Z1939 u102 102),(R (R Z6669 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2746,(R (R Z7365 u16 16) u30 30),Z2746,Z2746⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,Z5301,Z1022,Z1022⟩,⟨Z2044,(R Z6783 u92 92),Z2044,Z2044⟩,⟨Z2787,(R (R Z7410 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),Z4354,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1190 87),Z5480,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2234 107),Z6939,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3080 124),Z7570,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z455,Z4704,Z455,Z455⟩,⟨(R u27 Z1418 27),Z5770,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2435,(R Z7183 u16 16),Z2435,Z2435⟩,⟨Z3390,(R (R Z7711 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z773,Z5037,Z773,Z773⟩,⟨Z1743,(R Z6280 u16 16),Z1743,Z1743⟩,⟨(R u113 Z2605 113),(R Z7305 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4072 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1096,Z5326,Z1096,Z1096⟩,⟨(R Z2072 u8 8),Z6821,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2833 87),Z7432,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4461 u90 90),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1225 u8 8) u23 23),(R (R Z5609 u90 90) u102 102),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2270 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),(R Z7600 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4933,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1567 u90 90) u93 93),Z5803,(R (R Z1567 u90 90) u93 93),(R (R Z1567 u90 90) u93 93)⟩,⟨(R u49 Z2497 49),Z7215,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,(R Z7760 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5198,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z6456 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2662 124),(R Z7325 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4190,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5383,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7456 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u87 Z343 87),Z4584,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u72 Z1244 72),(R (R Z5628 u90 90) u102 102),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2317 109),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),(R Z7644 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4962,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1606 87),Z5841,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2520 113),Z7244,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3531,(R Z7787 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R Z933 u90 90),Z5221,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1882,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3761⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4248,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1146,(R Z5437 u90 90),Z1146,Z1146⟩,⟨(R u43 Z2210 43),(R Z6921 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z2973 124),(R Z7502 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z396 72),Z4652,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1322,(R Z5649 u90 90),Z1322,Z1322⟩,⟨(R u45 Z2335 45),(R Z7056 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z7665,Z3318,Z3318⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5016,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1665,Z6044,Z1665,Z1665⟩,⟨(R u113 Z2552 113),Z7284,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨Z998,Z5275,Z998,Z998⟩,⟨Z1953,Z6719,Z1953,Z1953⟩,⟨Z2754,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2754,Z2754⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5306,Z1031,Z1031⟩,⟨Z2049,(R (R Z6792 u64 64) u128 128),Z2049,Z2049⟩,⟨(R Z2809 u23 23),(R Z7414 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4430 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1194 87),Z5492,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2238 107),Z6946,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7576,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u14 Z470 14),Z4720,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1425,Z5775,Z1425,Z1425⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3434,Z7724,Z3434,Z3434⟩⟩,⟨⟨(R u72 Z808 72),Z5042,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1756,Z6304,Z1756,Z1756⟩,⟨Z2628,(R Z7309 u16 16),Z2628,Z2628⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4092 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R Z5348 u90 90),Z1102,Z1102⟩,⟨Z2083,(R (R Z6838 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2843,Z7436,Z2843,Z2843⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4466 u90 90),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1229 87),(R Z5613 u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6974,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7611 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4939 u90 90),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5817 u102 102),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u113 Z2508 113),Z7227,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5204,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,Z6462,Z1849,Z1849⟩,⟨Z2667,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2667,Z2667⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4204 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1132,Z5389,Z1132,Z1132⟩,⟨Z2175,(R Z6901 u16 16),Z2175,Z2175⟩,⟨(R Z2888 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4596,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z5633 u90 90),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2323 109),(R Z7005 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R Z7650 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z592,(R Z4982 u90 90),Z592,Z592⟩,⟨(R (R Z1621 u91 91) u93 93),Z5853,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2524 49),(R Z7253 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u87 Z968 87),(R Z5240 u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1887,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4274,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1177 87),Z5464,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2216 43),(R Z6925 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2984 124),(R Z7512 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z400 72),Z4672,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u27 Z1361 27),Z5755,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7098 u30 30),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3339,(R (R Z7681 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z5023,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1675 u128 128),Z6070,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2556 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z1002,Z5283,Z1002,Z1002⟩,⟨Z1962,(R Z6748 u16 16),Z1962,Z1962⟩,⟨Z2764,(R Z7389 u16 16),Z2764,Z2764⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R Z5314 u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2054,Z6798,Z2054,Z2054⟩,⟨Z2818,(R (R Z7422 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z244,(R (R Z4440 u90 90) u102 102),Z244,Z244⟩,⟨(R u87 Z1199 87),Z5498,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2242,Z6960,Z2242,Z2242⟩,⟨(R u45 Z3108 45),Z7586,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u14 Z477 14),Z4922,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1477 29),Z5781,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2483,(R Z7192 u92 92),Z2483,Z2483⟩,⟨Z3454,(R (R Z7732 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u72 Z812 72),Z5047,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1779 u102 102),Z6320,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2650 u60 60),(R Z7315 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,(R Z5374 u102 102),Z1111,Z1111⟩,⟨(R u72 Z2093 72),(R Z6848 u30 30),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2850,(R Z7445 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4564,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u87 Z1234 87),(R Z5619 u90 90),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6980,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3191,(R (R Z7629 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u107 Z547 107),Z4948,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1576 29),(R Z5827 u102 102),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2512 113),Z7233,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z904,Z5212,Z904,Z904⟩,⟨Z1858,(R Z6497 u30 30),Z1858,Z1858⟩,⟨(R u124 Z2672 124),(R Z7335 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4224 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,Z5407,Z1138,Z1138⟩,⟨Z2180,(R Z6908 u30 30),Z2180,Z2180⟩,⟨(R u49 Z2902 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z387 72),Z4620,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5638 u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 Z2327 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3248,(R Z7654 u30 30),Z3248,Z3248⟩⟩,⟨⟨(R Z612 u92 92),(R Z4986 u90 90),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5859,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7261 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,(R (R Z7811 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z990,(R Z5245 u90 90),Z990,Z990⟩,⟨(R u45 Z1892 45),(R (R Z6626 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4306,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1182 87),Z5468,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2224 43),(R Z6930 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z404 72),Z4680,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u27 Z1371 27),Z5760,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,(R (R Z7687 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5028,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6171 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7296 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨Z1006,(R Z5288 u102 102),Z1006,Z1006⟩,⟨Z2006,(R Z6767 u16 16),Z2006,Z2006⟩,⟨Z2775,(R Z7393 u16 16),Z2775,Z2775⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z5297,Z1018,Z1018⟩,⟨Z2021,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2021,Z2021⟩,⟨(R Z2784 u102 102),(R Z7401 u92 92),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z4332,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1187 87),Z5476,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2229 107),(R Z6936 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7567,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1414 27),(R Z5766 u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7177 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3382,(R Z7697 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z753,(R Z5034 u102 102),Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6248 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7301 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3652⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨(R u87 Z1084 87),Z5322,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2063,Z6814,Z2063,Z2063⟩,⟨(R u87 Z2828 87),Z7428,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4452 u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5505,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2249 43),Z6966,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3137 109),(R Z7597 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4930,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R Z5790 u102 102),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u49 Z2491 49),Z7204,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u72 Z823 72),Z5056,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u43 Z1789 43),Z6420,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2659 124),(R Z7321 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5380,Z1125,Z1125⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6859,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R Z7453 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4574,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1240,(R (R Z5625 u90 90) u102 102),Z1240,Z1240⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6993 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3204,Z7641,Z3204,Z3204⟩⟩,⟨⟨Z579,(R Z4958 u102 102),Z579,Z579⟩,⟨(R u29 (R u27 Z1585 27) 29),(R Z5837 u102 102),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2517 113),(R Z7238 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3519,(R Z7783 u30 30),Z3519,Z3519⟩⟩,⟨⟨(R Z930 u90 90),Z5217,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1875,(R Z6538 u92 92),Z1875,Z1875⟩,⟨(R u49 Z2688 49),(R Z7340 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4236,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1143,(R Z5433 u90 90),Z1143,Z1143⟩,⟨Z2204,(R Z6918 u16 16),Z2204,Z2204⟩,⟨Z2965,Z7489,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z393 72),(R Z4636 u102 102),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1316,(R Z5645 u90 90),Z1316,Z1316⟩,⟨(R u45 Z2332 45),(R Z7053 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3262 u128 128),Z7662,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z5013 u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1653,Z5871,Z1653,Z1653⟩,⟨(R u113 Z2549 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3595,(R (R Z7845 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z995,Z5271,Z995,Z995⟩,⟨Z1946,(R Z6715 u16 16),Z1946,Z1946⟩,⟨Z2748,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2748,Z2748⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z5302,Z1025,Z1025⟩,⟨Z2046,(R Z6784 u30 30),Z2046,Z2046⟩,⟨Z2790,Z7411,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z4356,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1191 87),(R Z5483 u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),Z6942,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7571,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨(R u27 Z1419 27),Z5772,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R Z2456 u64 64),(R Z7184 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3403,(R (R Z7717 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z774,Z5038,Z774,Z774⟩,⟨Z1753,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1098,(R Z5342 u90 90),Z1098,Z1098⟩,⟨Z2080,Z6824,Z2080,Z2080⟩,⟨Z2834,(R (R Z7433 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z300,(R Z4462 u90 90),Z300,Z300⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5610 u90 90),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6971,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3158,(R Z7601 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4935,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z5805,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2505 49),Z7216,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5199,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z6457 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2663 124),(R Z7327 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4192,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,Z5384,Z1129,Z1129⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6877 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,(R Z7457 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u87 Z346 87),Z4586,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u72 Z1246 72),(R (R Z5630 u90 90) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2319 109),(R Z7002 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3208 u128 128),(R Z7647 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4964,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1607 87),Z5842,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),Z7246,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(R Z7788 u30 30),Z3545,Z3545⟩⟩,⟨⟨(R Z934 u90 90),(R Z5237 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1884,(R Z6577 u30 30),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7345 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4250,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1147,(R Z5438 u90 90),Z1147,Z1147⟩,⟨(R u43 Z2212 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2975 124),(R Z7503 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z397 72),Z4656,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1323,(R Z5652 u90 90),Z1323,Z1323⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3322,(R (R Z7666 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z5017,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1672 u92 92),(R Z6062 u92 92),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2553 113),Z7287,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z999,Z5276,Z999,Z999⟩,⟨Z1955,Z6724,Z1955,Z1955⟩,⟨Z2756,(R Z7383 u16 16),Z2756,Z2756⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u92 92),Z5308,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2050,Z6794,Z2050,Z2050⟩,⟨(R Z2810 u23 23),Z7415,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4432 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1195 87),Z5494,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2239 107),Z6947,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R Z7577 u64 64) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u14 Z471 14),Z4730,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1427,Z5777,Z1427,Z1427⟩,⟨(R (R Z2460 u16 16) u64 64),Z7189,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3439,Z7727,Z3439,Z3439⟩⟩,⟨⟨Z809,Z5043,Z809,Z809⟩,⟨Z1771,(R Z6314 u30 30),Z1771,Z1771⟩,⟨Z2635,(R (R Z7310 u16 16) u92 92),Z2635,Z2635⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5350 u90 90),Z1105,Z1105⟩,⟨(R u72 Z2084 72),(R (R Z6839 u30 30) u92 92),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2844,Z7440,Z2844,Z2844⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4468 u90 90),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z5615 u90 90),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨(R u107 Z2275 107),Z6975,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7614,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4942,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1572,(R Z5823 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2509 113),(R Z7228 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7769 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5206,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z6464,Z1850,Z1850⟩,⟨(R u124 Z2668 124),(R Z7332 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4214,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R Z5391 u102 102),Z1133,Z1133⟩,⟨Z2176,Z6902,Z2176,Z2176⟩,⟨(R Z2890 u128 128),Z7464,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u72 Z384 72),Z4600,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R Z5634 u90 90),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u109 Z2324 109),(R Z7006 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4983 u90 90) u102 102),Z593,Z593⟩,⟨Z1625,Z5855,Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R Z7255 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3563,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u87 Z969 87),(R Z5241 u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1888,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4276,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u87 Z1178 87),(R Z5465 u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2218 43),(R Z6926 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2986 124),(R Z7526 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z401 72),Z4674,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u27 Z1362 27),Z5756,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2356 109),(R Z7109 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7683,Z3351,Z3351⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z5024,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6072,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R Z7293 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z1003,Z5284,Z1003,Z1003⟩,⟨Z1964,(R Z6764 u16 16),Z1964,Z1964⟩,⟨Z2769,(R Z7390 u16 16),Z2769,Z2769⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5317,Z1042,Z1042⟩,⟨Z2055,Z6801,Z2055,Z2055⟩,⟨(R u87 Z2820 87),Z7423,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z247,(R Z4444 u90 90),Z247,Z247⟩,⟨Z1201,Z5499,Z1201,Z1201⟩,⟨(R u43 Z2243 43),(R Z6961 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3111 45),(R (R Z7587 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4924 u90 90),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1481 29),Z5782,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2484 u128 128),(R Z7193 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3455,(R (R Z7736 u30 30) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z813,Z5049,Z813,Z813⟩,⟨(R Z1780 u102 102),Z6334,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2651,(R Z7316 u16 16),Z2651,Z2651⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5375,Z1114,Z1114⟩,⟨(R u72 Z2094 72),(R Z6849 u30 30),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2852,(R Z7448 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z330 72),Z4566,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z5620 u90 90),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u45 Z2300 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3193,(R Z7633 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u107 Z551 107),Z4950,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1578 27),(R Z5828 u102 102),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2513 113),Z7234,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R Z7776 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z906,Z5213,Z906,Z906⟩,⟨Z1859,Z6502,Z1859,Z1859⟩,⟨Z2673,(R Z7336 u16 16),Z2673,Z2673⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4228,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z5408,Z1139,Z1139⟩,⟨Z2199,Z6913,Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z388 72),(R Z4624 u102 102),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1309,(R Z5639 u90 90),Z1309,Z1309⟩,⟨(R u109 Z2328 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3252,(R Z7655 u30 30),Z3252,Z3252⟩⟩,⟨⟨Z613,(R Z4987 u90 90),Z613,Z613⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5862,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7263 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,(R (R Z7814 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z991,(R Z5246 u90 90),Z991,Z991⟩,⟨(R u45 Z1904 45),(R (R Z6628 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2731,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2731,Z2731⟩,Z3794⟩⟩,⟨⟨⟨Z187,Z4308,Z187,Z187⟩,⟨(R u87 Z1183 87),Z5469,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3016 43),(R (R Z7545 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u72 Z405 72),Z4686,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u27 Z1381 27),(R Z5761 u102 102),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,(R Z7689 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5029 u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6172 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3637⟩,⟨⟨Z1007,(R Z5290 u102 102),Z1007,Z1007⟩,⟨Z2012,(R (R Z6770 u16 16) u30 30),Z2012,Z2012⟩,⟨Z2778,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2778,Z2778⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5298,Z1019,Z1019⟩,⟨Z2038,Z6779,Z2038,Z2038⟩,⟨(R Z2785 u102 102),(R Z7402 u30 30),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z206 1),Z4350,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1188 87),Z5477,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2230 107),(R Z6937 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R Z7568 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4696,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1415 27),(R Z5767 u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7178 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3385,(R Z7703 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z756,(R Z5035 u102 102),Z756,Z756⟩,⟨Z1731,(R (R Z6257 u16 16) u30 30),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R Z7303 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1093 u93 93),Z5323,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2066,(R Z6819 u92 92),Z2066,Z2066⟩,⟨(R u87 Z2829 87),Z7429,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4454 u90 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1223 u23 23),Z5508,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2251 43),Z6967,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3139 109),(R Z7598 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4931,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1560,(R Z5795 u102 102),Z1560,Z1560⟩,⟨(R u49 Z2495 49),(R Z7205 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R Z826 u78 78),Z5193,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1807,(R (R Z6446 u64 64) u128 128),Z1807,Z1807⟩,⟨Z2660,(R (R Z7322 u16 16) u92 92),Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z5381,Z1126,Z1126⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2869,(R Z7454 u30 30),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z335 72),Z4576,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1241 72),(R (R Z5626 u90 90) u102 102),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2315 109),(R Z6997 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z585,Z4960,Z585,Z585⟩,⟨(R u29 Z1588 29),Z5838,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2518 113),(R Z7239 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,(R Z7784 u30 30),Z3521,Z3521⟩⟩,⟨⟨(R Z931 u90 90),Z5218,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1876,(R Z6556 u92 92),Z1876,Z1876⟩,⟨(R u49 Z2694 49),(R Z7341 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4240,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1144,(R Z5434 u90 90),Z1144,Z1144⟩,⟨Z2205,(R Z6919 u16 16),Z2205,Z2205⟩,⟨(R Z2968 u60 60),(R Z7492 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4644 u102 102),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1317,(R Z5646 u90 90),Z1317,Z1317⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7054 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3263,Z7663,Z3263,Z3263⟩⟩,⟨⟨(R u109 Z657 109),Z5014,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1654,(R Z5993 u30 30),Z1654,Z1654⟩,⟨(R u113 Z2550 113),Z7279,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3596,(R (R Z7850 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z996,Z5272,Z996,Z996⟩,⟨Z1947,Z6717,Z1947,Z1947⟩,⟨Z2749,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2749,Z2749⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z5303,Z1027,Z1027⟩,⟨Z2047,Z6786,Z2047,Z2047⟩,⟨Z2793,Z7412,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z227 65),Z4366,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1192 87),(R Z5486 u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2236 107),Z6944,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7573,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u14 Z460 14),Z4708,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u27 Z1421 27),Z5773,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R Z2457 u16 16),(R Z7185 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3432,(R (R Z7722 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z775,Z5040,Z775,Z775⟩,⟨Z1754,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R Z7307 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,(R Z5346 u90 90),Z1099,Z1099⟩,⟨Z2081,(R (R Z6828 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2840,(R Z7434 u92 92),Z2840,Z2840⟩⟩,⟨⟨Z315,(R Z4463 u90 90),Z315,Z315⟩,⟨(R Z1227 u8 8),(R Z5611 u90 90),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2272 107),(R Z6972 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3179 u64 64),(R Z7602 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,Z4936,Z512,Z512⟩,⟨(R (R Z1569 u78 78) u93 93),Z5806,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2506 113),Z7223,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z7763 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5200 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z6458 u30 30),Z1833,Z1833⟩,⟨(R u124 Z2665 124),(R Z7328 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z5385,Z1130,Z1130⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,(R Z7458 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z380 72),Z4588,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1247 72),(R (R Z5631 u90 90) u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2320 109),(R Z7003 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3210 u128 128),(R Z7648 u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4965,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1608,Z5845,Z1608,Z1608⟩,⟨Z2522,(R (R Z7247 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3546,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z936,(R Z5238 u90 90),Z936,Z936⟩,⟨Z1885,(R Z6582 u30 30),Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z7348 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4252,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1175 87),(R Z5441 u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2213 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,Z7507,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z398 72),Z4660,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1327,(R Z5753 u102 102),Z1327,Z1327⟩,⟨(R u45 Z2337 45),(R Z7073 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,Z7667,Z3325,Z3325⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5019,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6064 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),Z7288,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨Z1000,Z5279,Z1000,Z1000⟩,⟨Z1956,Z6726,Z1956,Z1956⟩,⟨Z2757,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2757,Z2757⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u92 92),Z5309,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2051,(R Z6796 u92 92),Z2051,Z2051⟩,⟨Z2815,Z7419,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z237 65),(R Z4436 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1196 87),Z5495,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2240 107),Z6954,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7579 u30 30),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u14 Z472 14),Z4732,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1430,Z5778,Z1430,Z1430⟩,⟨Z2476,Z7190,Z2476,Z2476⟩,⟨Z3451,Z7728,Z3451,Z3451⟩⟩,⟨⟨Z810,Z5045,Z810,Z810⟩,⟨Z1772,(R Z6316 u30 30),Z1772,Z1772⟩,⟨Z2647,(R (R Z7311 u16 16) u30 30),Z2647,Z2647⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4098,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R Z5351 u90 90),Z1107,Z1107⟩,⟨(R u72 Z2085 72),(R Z6843 u92 92),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2846,Z7442,Z2846,Z2846⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4556,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1232 87),(R Z5616 u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6977,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7623,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4946,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R Z5824 u102 102),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u113 Z2510 113),(R Z7229 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R Z7771 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5207,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R (R Z6490 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u124 Z2669 124),(R (R Z7333 u16 16) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R Z5396 u102 102),Z1134,Z1134⟩,⟨Z2177,Z6904,Z2177,Z2177⟩,⟨(R Z2891 u128 128),(R (R Z7467 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u72 Z385 72),Z4616,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R Z5636 u90 90),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),(R Z7652 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z596,(R Z4984 u90 90),Z596,Z596⟩,⟨Z1630,Z5856,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z986 u91 91),(R Z5242 u90 90),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1889,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4296,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u87 Z1180 87),Z5466,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2222 43),(R Z6927 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z402 72),Z4676,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u27 Z1365 27),Z5757,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2358 109),(R Z7141 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,(R (R Z7684 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z724,Z5025,Z724,Z724⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6133 u30 30),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2558 113),(R Z7294 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨Z1004,(R Z5286 u102 102),Z1004,Z1004⟩,⟨Z1967,(R Z6765 u16 16),Z1967,Z1967⟩,⟨Z2771,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2771,Z2771⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),Z5318,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2057,Z6806,Z2057,Z2057⟩,⟨Z2821,(R Z7424 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u14 Z256 14),(R Z4446 u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1214,Z5501,Z1214,Z1214⟩,⟨(R u43 Z2244 43),(R Z6962 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7588 u30 30) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z489,Z4927,Z489,Z489⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5784,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R Z2485 u128 128),Z7198,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,(R (R Z7737 u30 30) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u72 Z820 72),Z5050,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1781,Z6336,Z1781,Z1781⟩,⟨(R Z2652 u60 60),(R Z7318 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4105,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1121 u30 30),Z5376,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u72 Z2095 72),(R Z6850 u30 30),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2853,(R Z7449 u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z331 72),Z4568,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u87 Z1236 87),(R Z5621 u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2306 45),Z6988,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3201,Z7638,Z3201,Z3201⟩⟩,⟨⟨(R u107 Z556 107),Z4951,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1579 27),(R Z5830 u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2514 113),Z7235,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,(R Z7777 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z907,(R Z5214 u102 102),Z907,Z907⟩,⟨Z1862,Z6520,Z1862,Z1862⟩,⟨(R u124 Z2674 124),(R Z7337 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4230,Z141,Z141⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨Z2201,Z6915,Z2201,Z2201⟩,⟨(R u113 Z2934 113),Z7484,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4626 u102 102),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1310,(R Z5641 u90 90),Z1310,Z1310⟩,⟨Z2329,Z7032,Z2329,Z2329⟩,⟨(R Z3258 u128 128),(R Z7656 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4989 u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5864,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3587,(R (R Z7816 u64 64) u128 128),Z3587,Z3587⟩⟩,⟨⟨Z992,Z5268,Z992,Z992⟩,⟨(R u109 Z1930 109),(R (R Z6649 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R (R Z7362 u16 16) u30 30),Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨Z191,Z4312,Z191,Z191⟩,⟨(R u87 Z1184 87),Z5471,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2226 107),Z6933,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7560 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u1 Z408 1),Z4688,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1382 27),(R Z5762 u102 102),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,(R Z7693 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z749 u16 16),(R Z5030 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6176,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨Z1008,(R Z5291 u102 102),Z1008,Z1008⟩,⟨Z2017,(R Z6773 u16 16),Z2017,Z2017⟩,⟨(R Z2781 u102 102),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28999 ok28999)
