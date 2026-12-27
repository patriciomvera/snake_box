import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 101166210318374) (lf 57349)) (node (lf 106113677861009) (lf 8265006119719660945432) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926223028284) (lf 1098994318964588586) (lf 175926223028284) (lf 175926223028284)) (node (lf 876647) (lf 17181573132) (lf 876647) (lf 876647))) (node (node (lf 110512261111943) (lf 3342697) (lf 1044936280431722544) (lf 110512261111943)) (node (lf 128104984289445) (lf 123155906297886) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098123517960) (lf 1152999579059339272) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751456828358694338600) (lf 6272631656766815633428) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1225005488064806924) (lf 1008913530189774888) (lf 1062953978012991550) (lf 1225005488064806924)) (node (lf 16040419495) (lf 8265096208204882935862) (lf 16040419495) (lf 16040419495)) (node (lf 114912858317001) (lf 114361558433800) (lf 114912858317001) (lf 114912858317001)) (node (lf 1080995317913796814) (lf 1062942981286101034) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715631349911) (lf 6346391609265000529936) (lf 101715631349911) (lf 101715631349911)) (node (lf 4093943829) (lf 116007604027400) (lf 4093943829) (lf 4093943829)) (node (lf 2023647) (lf 90163980304396) (lf 2023647) (lf 2023647)) (node (lf 17249034485) (lf 765702100633337892) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1071971071664439334) (lf 1597587)) (node (lf 95119098552453) (lf 8855446045267516456984) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231119008) (lf 122608298688574) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 6272631653468280750094) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3375481) (lf 1153025970023153712) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 7527172394363048755240) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 1062937482117349384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 936845489448812564) (lf 7449960491) (lf 7449960491))) (node (node (lf 936845490254913672) (lf 1008913531129298998) (lf 140753864425588) (lf 936845490254913672)) (node (lf 26941055115281) (lf 7822347334334842257472) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353737) (lf 8781505937789120135176) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 1044932980823097394) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161560200) (lf 774698308798349328) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135802505339063) (lf 14966980620) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901657) (lf 882798990016725004) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 1153018272636338212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 101166478753834) (lf 13221666949)) (node (lf 15503532199) (lf 7600833264370896437278) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 116012436979780) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 936845489046159374) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 918841536031588368) (lf 855785096216035378) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 7379517379178834346028) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 6494001586253917896712) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 1044916484390223892) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268876947) (lf 13087801408) (lf 1062977062656868412) (lf 10268876947)) (node (lf 16174686381) (lf 131954818023496) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 765690004797243404) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 130852622024764) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1310868) (lf 116557896908816) (lf 1310868) (lf 1310868)) (node (lf 105565532897432) (lf 950352990869733412) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056415) (lf 140749299908620) (lf 2056415) (lf 2056415)) (node (lf 3326221) (lf 114360215633956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 1153029268155433002) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 105563719991326) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 855758700151930888) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 8781532962685419290638) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671497359) (lf 774708756708950046) (lf 140751448457266) (lf 10671497359)) (node (lf 1062946280693907620) (lf 8855392013067104190508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129756332400836) (lf 828759097586614280) (lf 129756332400836) (lf 129756332400836)) (node (lf 15906676909) (lf 1062939682751217700) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282175639) (lf 14228676692) (lf 9003074061943710777406) (lf 12282175639)) (node (lf 132504104607889) (lf 123159530176596) (lf 132504104607889) (lf 132504104607889)) (node (lf 974937) (lf 91270202834956) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1071984265401319528) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843072142) (lf 7600815246673852039192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575917) (lf 122607895887910) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 127550328635404) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 1098992669294493732) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1044936279760633894) (lf 1106053)) (node (lf 8265006124671624741008) (lf 8855337958876459368472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691389105) (lf 122607358148656) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 140753461166092) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3309933) (lf 140749837828144) (lf 92919001325701)) (node (lf 101716705222793) (lf 774711502937882664) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 7010429355525432049672) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 738671706776043540) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059465) (lf 13087604776) (lf 114362364133444) (lf 114908697059465)) (node (lf 12819161231) (lf 123157516910646) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573321) (lf 1098979473275912200) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 96767761154096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394325) (lf 8264852992934283558928) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387172460931465236) (lf 1044951121154342920) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 2023575) (lf 1044925280483049484) (lf 2023575) (lf 2023575)) (node (lf 140754267570412) (lf 8707628904894762926116) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 6567833617236861780010) (lf 1409359877)) (node (lf 1026915284316102818) (lf 10201530392) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 565315) (lf 14966980668) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 936838891976294414) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3473785) (lf 1044949474571255856) (lf 2885804043)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 7010564470111323176980) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 13087719478) (lf 1062953972912341052) (lf 10403094675)) (node (lf 62125695672337) (lf 8855392024062220468288) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966728) (lf 1153029265873731592) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057856721) (lf 104465953980478) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221203) (lf 8265006115321614434320) (lf 221203) (lf 221203)) (node (lf 7010591510958326464662) (lf 950352989795991572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 1071950177184858124) (lf 15101272265) (lf 15101272265)) (node (lf 3326211) (lf 936846590034198564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 855777391849996330) (lf 1006706695)) (node (lf 12282290311) (lf 7084369466302363254814) (lf 12282290311) (lf 12282290311)) (node (lf 125907840311429) (lf 17181696208) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 1153019370671587342) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270329483268) (lf 10939924496) (lf 140749837844530) (lf 9887797121270329483268)) (node (lf 59926672416781) (lf 100067101294636) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249052438445024641036) (lf 936839991085285384) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429720636300764741676) (lf 1071971070456479764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295441557) (lf 13423370312) (lf 1071986461069115452) (lf 14295441557)) (node (lf 12953460881) (lf 116561923440716) (lf 12953460881) (lf 12953460881)) (node (lf 102762974708232082422267924) (lf 855761998686830604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846332147) (lf 114361961283646) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399822) (lf 131951059927056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228358187) (lf 122607895871524) (lf 4228358187) (lf 4228358187)) (node (lf 1728667) (lf 1098976173398310924) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 1098968476816998436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 1153049059365027882) (lf 22541666230281)) (node (lf 10920940892388331929608) (lf 7600977379558972555294) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893165191) (lf 140746615259144) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1071971070053826574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 1153055656971763762) (lf 113810124955787)) (node (lf 11879669927) (lf 1080958476622889004) (lf 11879669927) (lf 11879669927)) (node (lf 12322848423038629232654) (lf 8560081958509419560968) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1957999) (lf 792724804620124198) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 15033720928) (lf 140751448604740) (lf 12282224791)) (node (lf 942131) (lf 131956428636256) (lf 942131) (lf 942131)) (node (lf 581655) (lf 10737909772) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 6272640672762163413028) (lf 16577880247) (lf 16577880247))) (node (node (lf 12953329823) (lf 92369177608216) (lf 12953329823) (lf 12953329823)) (node (lf 4362592311) (lf 950356289807319082) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 17180360716) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 9003056033251550101540) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1062940778772791334) (lf 1597573)) (node (lf 417827) (lf 8855355973274968883224) (lf 417827) (lf 417827)) (node (lf 141300197744817) (lf 1062965522348212272) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 801728704132038670) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3342703) (lf 1044931877553012784) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 7379562412976084877352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455598217) (lf 765699906710355976) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 9002749779680795328532) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114909770817673) (lf 1008913530458210348) (lf 129756332228716) (lf 114909770817673)) (node (lf 855780697633505422) (lf 900825486644019264) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573265) (lf 114358336585736) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657386792662138928) (lf 1044931881311469616) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715631349897) (lf 7379454313390888255504) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437512784544503578646) (lf 122606552645644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 91263491948556) (lf 5973385289) (lf 5973385289)) (node (lf 17181868268) (lf 828759099465662500) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 936845490925207594) (lf 4630618117)) (node (lf 1368103) (lf 7600815249972386922526) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 17181597756) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 7231871352502177021966) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3219847) (lf 140751448440880) (lf 11476885643)) (node (lf 59926672416811) (lf 112161460944936) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302214667) (lf 738665109706276872) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 101165002358804) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 927847087293972544) (lf 1044942872669356092) (lf 1220629)) (node (lf 62126769446929) (lf 1008911877701107776) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906933904) (lf 1098992667415445512) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 130854233047150) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 7527172381168909221904) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 14966587452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 101166881308684) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 855785095276511268) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 1062942977796046890) (lf 10134560903)) (node (lf 1384489) (lf 8855256897381701435422) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1071986467847127148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1062950676659535886) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 878296495538143256) (lf 1098976173398392882) (lf 43432789811215)) (node (lf 59927477723149) (lf 8855337969871575646252) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 1153012773199069192) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 765702107344224292) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 13691543628) (lf 140753863868476) (lf 1237015)) (node (lf 97318390276241) (lf 131955086458956) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704470204565) (lf 140747017928716) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1062957274937262148) (lf 16846315699) (lf 16846315699))) (node (node (lf 88521357615247) (lf 7379409281792660979736) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094058523) (lf 122609506484260) (lf 4094058523) (lf 4094058523)) (node (lf 1126021966727823514) (lf 13960151052) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375385) (lf 8707718976887310499876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 7010564485504485965872) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 112160789856286) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 6493893499862860808200) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 1153049057485979662) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892706439) (lf 1080971123556745246) (lf 127555697705020) (lf 13892706439)) (node (lf 12819243175) (lf 7600923349557583544374) (lf 12819243175) (lf 12819243175)) (node (lf 114912858300559) (lf 828760197098258440) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043718676558) (lf 140748629737510) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1261021641035644936) (lf 16107462768) (lf 1099005866386817128) (lf 1261021641035644936)) (node (lf 1089971177395601554) (lf 1004392885984198664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 129753110380556) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583272) (lf 7010510435711887654948) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 106113677910161) (lf 774702706844860440) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575607) (lf 116009885728810) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 114362363183116) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326245) (lf 765703200144965670) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8560145025396877279270) (lf 1597575)) (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 141300197695649) (lf 140752455073840) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990891) (lf 114359947870222) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 140749300006960) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 8265006128515753967656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668971721) (lf 855771899257929736) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110232232) (lf 765693304540315668) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 936836693155233928) (lf 13087637548) (lf 1071986466035187820) (lf 936836693155233928)) (node (lf 1071961176731336846) (lf 8265060184905422045248) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912724066449) (lf 140746615652360) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192107217) (lf 140749300826160) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969714099905612644488) (lf 92368640737296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107957911) (lf 122607358050316) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 801734195516096524) (lf 8120967257) (lf 8120967257)) (node (lf 141303419248833) (lf 936845490522554404) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1153018273038991402) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 756691606870229022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1044951124778221630) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 828759097989267470) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 878285499884830736) (lf 1153051258790969392) (lf 42332338626571)) (node (lf 33538124898317) (lf 1008898683561574440) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772278987) (lf 8560027915313891016712) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1098979474081218580) (lf 1941613) (lf 1941613))) (node (node (lf 1677893637) (lf 1008911880586788928) (lf 127557308317756) (lf 1677893637)) (node (lf 11216124835161333628944) (lf 12885884992) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1728707) (lf 1153055654153191432) (lf 1728707) (lf 1728707)) (node (lf 141303419117745) (lf 107762877497404) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10738679956) (lf 8855355968876922372112) (lf 10738679956) (lf 10738679956)) (node (lf 101717107875993) (lf 14966980768) (lf 101717107875993) (lf 101717107875993)) (node (lf 680011) (lf 114361020841996) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 1098979475154960420) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 936853187506716714) (lf 11208351879)) (node (lf 26940786663433) (lf 7600923336363444011038) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 765686706262343688) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1062927584633257998) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 10200834072) (lf 8781505960878864318514) (lf 9731956875)) (node (lf 130303739125925) (lf 8855355984270085161004) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 936842190108573704) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 90170691387428) (lf 16175177933) (lf 16175177933))) (node (node (lf 3691241495) (lf 1008922875703066708) (lf 1071971073275052094) (lf 3691241495)) (node (lf 132503030833297) (lf 131955220676686) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 81367887151116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131093) (lf 130855843659886) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 86871619387416) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228276267) (lf 1099000915631702052) (lf 4228276267) (lf 4228276267)) (node (lf 794719) (lf 17181376524) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 8781532974780047196196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454791) (lf 3178857) (lf 101166881407024) (lf 92918464454791)) (node (lf 128105521160359) (lf 8855392005370522796062) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532535098123534404) (lf 7010402333927667777544) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129453998121) (lf 87970862825492) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 878301994170105896) (lf 17181376572) (lf 9346855575561)) (node (lf 16040583345) (lf 109963377180726) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 1153019370268934152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 93469226270762) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261056275853262856) (lf 1597560) (lf 1153051262549065832) (lf 1261056275853262856)) (node (lf 7852236851) (lf 1004399483054063624) (lf 7852236851) (lf 7852236851)) (node (lf 1728711) (lf 747687700647411724) (lf 1728711) (lf 1728711)) (node (lf 1693419988130267224) (lf 8781397866791225835556) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15100813465) (lf 100065759117336) (lf 15100813465) (lf 15100813465)) (node (lf 105565935550622) (lf 116012436766762) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976446263456) (lf 127557308317708) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 936845490656772134) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 855785095410728998) (lf 90117)) (node (lf 123705863905425) (lf 864774699392434200) (lf 123705863905425) (lf 123705863905425)) (node (lf 1441187619047702576) (lf 140751649718314) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 1062977062656868364) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 3178861) (lf 1062950678941237296) (lf 84122371432581)) (node (lf 101716168319113) (lf 1080950780041494558) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 6493920521460625080328) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 6493992585651732906004) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225005488064806920) (lf 1080971124227833896) (lf 1071961177267748926) (lf 1225005488064806920)) (node (lf 12819193999) (lf 116560447045686) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573325) (lf 1044936277747367944) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 140748898172970) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462601) (lf 6715326490739862650896) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852236837) (lf 122604673794056) (lf 7852236837) (lf 7852236837)) (node (lf 1826967) (lf 855774093314916364) (lf 1826967) (lf 1826967)) (node (lf 17249034477) (lf 7010528450110397169700) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 140751448358950) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 1008889887468552216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231053472) (lf 14966980792) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8929278100447367282850) (lf 6493992582353198022670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3408249) (lf 936856486444302384) (lf 1138699)) (node (lf 15772000427) (lf 7822320299542938452008) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 1071944681372106760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255266859) (lf 8560081965106489327636) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 12214255651) (lf 882809985133166652) (lf 1204243)) (node (lf 62125695672361) (lf 927847084408291392) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 1153025967338799112) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363537) (lf 1098976176351641650) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269787) (lf 94567664025616) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 17181696012) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 114360618139660) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 828760198977306660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 1062950678538584106) (lf 13221798021)) (node (lf 100616656707719) (lf 8855211861385427648542) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 127557510496360) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 8560081961807954444302) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 1008913528579162128) (lf 114361558777906) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 7527091331768779194412) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132458639373) (lf 828753600028393480) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144620) (lf 1062930883168141332) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117108257235091) (lf 1008916280780783688) (lf 1071984262045827132) (lf 117108257235091)) (node (lf 12953460905) (lf 13422755912) (lf 12953460905) (lf 12953460905)) (node (lf 102762974726248130400632900) (lf 792711602964119564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 134151156957244) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302559) (lf 1008885489422041104) (lf 1302559) (lf 1302559)) (node (lf 101717040758936) (lf 950356289404665892) (lf 101717040758936) (lf 101717040758936)) (node (lf 1826971) (lf 101167015542796) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 1044925280483246116) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1044949474168602666) (lf 1122313)) (node (lf 57727112224777) (lf 8855337962174994251806) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 882780298318807048) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 1153029266276384782) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 878296495940796446) (lf 1153049059901898802) (lf 113810124972175)) (node (lf 129754184655018) (lf 116559775957036) (lf 129754184655018) (lf 129754184655018)) (node (lf 1695823) (lf 792708305234821128) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 1071946882005975076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 1080987066810892384) (lf 1153052359242137662) (lf 10671546515)) (node (lf 8855301943827363070096) (lf 131955623329876) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 729111) (lf 93469226123276) (lf 729111) (lf 729111)) (node (lf 8121147507) (lf 1099005863165591656) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140077751713934) (lf 8264898033328603856920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499757) (lf 116012436733990) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 129749620326412) (lf 1826975) (lf 1826975)) (node (lf 3473695) (lf 140751448342564) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1062950678270148646) (lf 1138821)) (node (lf 303139) (lf 900803496411463704) (lf 303139) (lf 303139)) (node (lf 106115691389089) (lf 114361021128752) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 140753863868428) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3342701) (lf 855780690384879664) (lf 110511187370117)) (node (lf 128105521225897) (lf 94569274638376) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 936830095480487944) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 7010501419716539875348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114909770817679) (lf 878301994438541356) (lf 1071964475802632260) (lf 114909770817679)) (node (lf 16040583335) (lf 131953610063926) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595529) (lf 140749837500424) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 855780696961564720) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094446217) (lf 711647914015047696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387172460260261908) (lf 1044957718224109576) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 9076798002143725928598) (lf 1062939679260966924) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17181917428) (lf 8781415881189735350308) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 828759099868315690) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 7084306415907579953182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 129757338239036) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8707601871202370748430) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3506553) (lf 1062963873080770608) (lf 10403045515)) (node (lf 26941055131685) (lf 8265060171711282511912) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 936846588960456724) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 900825489529700416) (lf 1098982770468175932) (lf 12013707411)) (node (lf 35737416572945) (lf 954868682172563520) (lf 35737416572945) (lf 35737416572945)) (node (lf 8265082710607389065360) (lf 1044949471886901256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856689) (lf 13960151200) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 221195) (lf 8855301925681393827856) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 116009886548010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 1098971775351734284) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 882798990016872490) (lf 2617319431)) (node (lf 15503646887) (lf 7600878300367170224158) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 1062977069569114216) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 101164599705614) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 9664225296) (lf 855781789896507442) (lf 1171471)) (node (lf 33538124849165) (lf 105564659515436) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 8560036922513145774088) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429734148748914294828) (lf 140751448211476) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 117108257235077) (lf 954875284275494988) (lf 1099008059235991612) (lf 117108257235077)) (node (lf 16174817457) (lf 8855446073854818779212) (lf 16174817457) (lf 16174817457)) (node (lf 134704738771141) (lf 114358738862092) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1044939577892864062) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 9664659472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228358171) (lf 116009483075620) (lf 4228358171) (lf 4228358171)) (node (lf 2056395) (lf 140749434142732) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 140748494700580) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 1153051258388316202) (lf 40133852274697)) (node (lf 97318121824421) (lf 8265060166213724373022) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 720654014831771656) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 1098992667818098702) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 954870333990141982) (lf 104465953177660) (lf 13892706443)) (node (lf 12819243179) (lf 131952938975276) (lf 12819243179) (lf 12819243179)) (node (lf 12322920488879339945998) (lf 8707655911099364409352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1648379043718709350) (lf 91270203015206) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 12282159239) (lf 15033983072) (lf 1153049061109858372) (lf 12282159239)) (node (lf 133602945163411) (lf 15033368672) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 104464342564876) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813471) (lf 6715389545532692463640) (lf 15100813471) (lf 15100813471)) (node (lf 4362592287) (lf 1004399485335765034) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 114361960480780) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195173) (lf 1153049058962374692) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1071947978161750054) (lf 1138823)) (node (lf 1351843) (lf 112160387203096) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 1062972119417978928) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990887) (lf 101165808336910) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3375473) (lf 1062946276330930224) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 7527136365566029725736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 792721504474628104) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461608) (lf 1153011674492731412) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114910844559497) (lf 1080958479508570156) (lf 134154378739828) (lf 114910844559497)) (node (lf 1071961176731369638) (lf 109964048269376) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595473) (lf 1044909887320457224) (lf 132505178595473) (lf 132505178595473)) (node (lf 1657386792527921200) (lf 1062946279820984368) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 119309428072601) (lf 7527028265980833103888) (lf 119309428072601) (lf 119309428072601)) (node (lf 11437512780695877238806) (lf 116009885581324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 114360349671436) (lf 8120901717) (lf 8120901717)) (node (lf 17248952545) (lf 792723698397610020) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 8560081977201117233194) (lf 2483200005)) (node (lf 10846928731713944436742) (lf 7822176178857304195102) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 17180647484) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 936839991487938574) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3416479) (lf 8707908134668730171440) (lf 13624500363)) (node (lf 33538124898341) (lf 113260972589096) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893214411) (lf 7010501413119470108680) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 114361558532116) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677893651) (lf 927848738507571264) (lf 1062957271447273532) (lf 1677893651)) (node (lf 11215908654132547092496) (lf 123158187999296) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8855446076609772716176) (lf 140751448113160) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419314385) (lf 134152767930484) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579283) (lf 900799098364952592) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 116011228725310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 96761050169356) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 114361558663204) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 1071950177185005610) (lf 11208302727)) (node (lf 26940786663461) (lf 819742001653530654) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 639585914816921608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 882783596854083598) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 900827138058944536) (lf 140749434224690) (lf 9961376916589078724614)) (node (lf 90673421238059478307602444) (lf 900814491527741484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323595) (lf 6494019600652427411464) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 792723705108496420) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080579607) (lf 13691805772) (lf 936856487383826494) (lf 2080579607)) (node (lf 132503030833321) (lf 13691191372) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070630109380) (lf 765693303332175884) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056519836713138) (lf 140750643003460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014166282395) (lf 7600770210677578252312) (lf 105014166282395) (lf 105014166282395)) (node (lf 8254890035) (lf 1044951123033391140) (lf 8254890035) (lf 8254890035)) (node (lf 6510321749) (lf 129754720993292) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 9002866882067200196644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 936846590839504944) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 8265069173412979130398) (lf 101716705222823) (lf 101716705222823)) (node (lf 40136939708425) (lf 6567680476157833232392) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 738678309751390228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892837519) (lf 107212987891742) (lf 129754720993340) (lf 13892837519)) (node (lf 11879637135) (lf 8265006136212335362102) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967695) (lf 801715504489578504) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648378493627318350) (lf 792727003643379754) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10330573011789929414664) (lf 16107044931) (lf 140753059315816) (lf 10330573011789929414664)) (node (lf 133052920774802) (lf 1004393985495842824) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777863) (lf 130852622024716) (lf 1777863) (lf 1777863)) (node (lf 1693419988264583256) (lf 7231871364596804927524) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123705863954577) (lf 94568200896536) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 122606955495466) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441441) (lf 1062957271447273484) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162407) (lf 8560054953404329705510) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1153025969352065062) (lf 1204363)) (node (lf 1351717) (lf 8855392002071987912728) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 122607492366386) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925315) (lf 1044923084010487822) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 936853187909369904) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 8855301938875533361192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013001) (lf 882793497022201864) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992018976014504) (lf 828759098391920660) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 936845489248256136) (lf 864791194952532022) (lf 1099008063799459948) (lf 936845489248256136)) (node (lf 1071961176328683662) (lf 8855355995265201438784) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353741) (lf 936853185225015304) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107185) (lf 101167016443954) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576596) (lf 6715389541134645952528) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135802102669491) (lf 14160461836) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 101166478606348) (lf 6510288921) (lf 6510288921)) (node (lf 141303352131776) (lf 8560081973902582349860) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 828760199379959850) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 92369580261406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 1062965523287736382) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 792711603769704462) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626565) (lf 878288798419763216) (lf 1153052358302613552) (lf 42332338626565)) (node (lf 59927477723179) (lf 123156577386536) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893197963) (lf 8781388844198808289288) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712141) (lf 140749837598740) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5704458261) (lf 1008913531800387648) (lf 129756331606076) (lf 5704458261)) (node (lf 11879686313) (lf 112163608428616) (lf 11879686313) (lf 11879686313)) (node (lf 1990867) (lf 87970459795468) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 13959954492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10738679956) (lf 918813496874467344) (lf 10738679956) (lf 10738679956)) (node (lf 106115288604825) (lf 17181179987) (lf 106115288604825) (lf 106115288604825)) (node (lf 614427) (lf 1044931877552914444) (lf 614427) (lf 614427)) (node (lf 3195149) (lf 140749837729828) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 8707718980185845383210) (lf 13355835527)) (node (lf 57727649128487) (lf 7822284265248361283614) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912811079) (lf 792708304429219848) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 140747018305550) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 10939990040) (lf 9002866889763781591090) (lf 87420906365063)) (node (lf 130304007577765) (lf 918828890037256236) (lf 130304007577765) (lf 130304007577765)) (node (lf 114362968260804) (lf 8560054936911655288840) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175177901) (lf 882795697656070180) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268893331) (lf 1008922877850550356) (lf 140751448555582) (lf 10268893331)) (node (lf 106114751733905) (lf 13825409102) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098995421161226388) (lf 855765297221763084) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 134154378543220) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191075032088930599054) (lf 7084306412609045069848) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228210715) (lf 140752454975524) (lf 4228210715) (lf 4228210715)) (node (lf 778319) (lf 104457765879820) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 1044949473765949476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 855785096081817648) (lf 110510650499207)) (node (lf 128104447402121) (lf 116558836432926) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101460469257547055112) (lf 936826796945555464) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66527500509225) (lf 855771900063236116) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854093) (lf 864783498371137576) (lf 882809992917844030) (lf 26939175854093)) (node (lf 16040468623) (lf 8265060179407863906358) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 101164197052424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 855777398426681386) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261056275853246472) (lf 684626316250775568) (lf 1153052362060709992) (lf 1261056275853246472)) (node (lf 3422855189) (lf 101164197240840) (lf 3422855189) (lf 3422855189)) (node (lf 2023635) (lf 765702099425329164) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 1153012775078117412) (lf 2056315) (lf 2056315))) (node (node (lf 12953329809) (lf 7527136356769936703512) (lf 12953329809) (lf 12953329809)) (node (lf 1581121) (lf 1044951123436044330) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 129756331606028) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326247) (lf 8560081975002093977638) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 882806693175001126) (lf 90119)) (node (lf 123708011454617) (lf 105563317338136) (lf 123708011454617) (lf 123708011454617)) (node (lf 175926223028272) (lf 122607895969840) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 140753058463756) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3195245) (lf 1071957878195994672) (lf 92918464454789)) (node (lf 128105521160357) (lf 131951999451166) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 828743704423596040) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 6567779561946705330196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520417992841) (lf 107213658980392) (lf 1098982775032021054) (lf 88520417992841)) (node (lf 16040583339) (lf 8855446061760190873654) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595533) (lf 1062950676256882696) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 801737501433020464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954912905) (lf 7379409277394614468624) (lf 88520954912905) (lf 88520954912905)) (node (lf 7852236821) (lf 116012436488200) (lf 7852236821) (lf 7852236821)) (node (lf 2023623) (lf 882795691481792524) (lf 2023623) (lf 2023623)) (node (lf 16846332141) (lf 936842191987621924) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1089541) (lf 3440961) (lf 8781695105466144456742) (lf 1089541)) (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027619828400288) (lf 127558315606120) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876069) (lf 738668408241160206) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3424633) (lf 8707746005082144538672) (lf 1006739467)) (node (lf 129204227498123) (lf 8265042157312772997160) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 1098966279136378888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 828760197903564820) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 12215148598) (lf 114361960480828) (lf 3422724115)) (node (lf 35737416605713) (lf 113262583201856) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178546321) (lf 936856483759947784) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507191877809) (lf 140749435043890) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080595987) (lf 100065222246416) (lf 2080595987) (lf 2080595987)) (node (lf 135802102669479) (lf 950352989393338382) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1044928579017981964) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 801730897652367396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882795696851320965) (lf 3359055) (lf 1098979475557613610) (lf 882795696851320965)) (node (lf 127005875314855) (lf 774706005379743774) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 129756533751916) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1153018271159943182) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270329483274) (lf 1080971122617221136) (lf 1062950679075455026) (lf 9887797121270329483274)) (node (lf 33538393350157) (lf 8264961094718503436332) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 747672308961034248) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 1098959680723976212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 1080973874818842696) (lf 1099005860212703292) (lf 14295408787)) (node (lf 11879653521) (lf 113263388508236) (lf 11879653521) (lf 11879653521)) (node (lf 102762089264516544363790356) (lf 801718802353078284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 17181179964) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 123154966773776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565532782744) (lf 1004399484933111844) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728715) (lf 855781789896425484) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 1062939679261163556) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 1062963872678117418) (lf 13745036271623)) (node (lf 57727649128457) (lf 900806794946347038) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 114358336192520) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1044949472289554446) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 819744752982736926) (lf 1153051258925187122) (lf 13892722831)) (node (lf 129753983303844) (lf 1008900882584829996) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028197556295) (lf 7010555456314998652936) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906480301) (lf 1098968479770247204) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 1080987068958376032) (lf 1062963874422947908) (lf 12282159251)) (node (lf 1466419) (lf 14228062292) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 96767761055756) (lf 680007) (lf 680007)) (node (lf 8121147495) (lf 140753058922600) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829785) (lf 8855193843688383250456) (lf 10805829785) (lf 10805829785)) (node (lf 4362575917) (lf 1044957720237375526) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 130849266171916) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 882796790993616934) (lf 1204357)) (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 1044951123838697520) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 738678309348737038) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3162479) (lf 882802288551755824) (lf 110512261111941)) (node (lf 128104984289417) (lf 7822239234749645635624) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013061) (lf 738678308946083848) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 936838892378947604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559503) (lf 918828892922937388) (lf 140750643200068) (lf 114910844559503)) (node (lf 16040386703) (lf 12214796342) (lf 16040386703) (lf 16040386703)) (node (lf 114912858284177) (lf 855758700152324104) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792662171752) (lf 882802294725836848) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 119307280490633) (lf 86871082516496) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 140752454746120) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1071946878649925644) (lf 1777753) (lf 1777753)) (node (lf 17181917420) (lf 1153014974101405732) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 792726996932493354) (lf 4630585349)) (node (lf 1026913085091496068) (lf 7379454321087469649950) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 134155384815676) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8781388847497343172622) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3539321) (lf 1071971072335527984) (lf 11476787339)) (node (lf 33538393350187) (lf 8855355982071061905448) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 6493992579054663139336) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 9002812830075578630164) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 140750239547452) (lf 12013723795)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855378520966094717072) (lf 1062963870396416008) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347153) (lf 127555698163816) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302683) (lf 864770301345923088) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 122606956314666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 140748897206284) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 1153019372147982372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 114360618287146) (lf 2617368583)) (node (lf 15503515783) (lf 7822239229252087496734) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172896167502018) (lf 1071984268823871592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 855785093800116238) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204107) (lf 13087408144) (lf 114361155158066) (lf 17043571204107)) (node (lf 59927477723173) (lf 7527172396562072010796) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285601153036) (lf 8707610875103090622472) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177963) (lf 1153055654958497812) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295408773) (lf 1008918479804039244) (lf 140753326932028) (lf 14295408773)) (node (lf 16174686353) (lf 1008918474770874444) (lf 16174686353) (lf 16174686353)) (node (lf 119311307415701) (lf 1062927584632881164) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 140750240350270) (lf 16846348531) (lf 16846348531))) (node (node (lf 86441664369572064459407374) (lf 6198817661073102192664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8254906429) (lf 122606552842276) (lf 8254906429) (lf 8254906429)) (node (lf 1663131) (lf 12348522508) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 936853187104063524) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 828760199782613040) (lf 40134926016521)) (node (lf 101716168335525) (lf 8855355976573503766558) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 6051171642093026263048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 140751448162318) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671480967) (lf 1008895937332641822) (lf 107764488110140) (lf 10671480967)) (node (lf 11879669903) (lf 11543707692) (lf 11879669903) (lf 11879669903)) (node (lf 12322920488879339913230) (lf 9002803816279254106120) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13503521126143666995278) (lf 114360350670886) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6715326495144419672198) (lf 131954482544752) (lf 1062977069367787624) (lf 6715326495144419672198)) (node (lf 100067571941522) (lf 16107110512) (lf 100067571941522) (lf 100067571941522)) (node (lf 103367511432038938879508502) (lf 13959954444) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 135805928259766) (lf 828753601907441700) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88521357598865) (lf 7527046284777389129752) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356211743) (lf 950357389318963242) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818524) (lf 1098982770468175884) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227941) (lf 1153051257985663012) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 140748628918310) (lf 1204359)) (node (lf 1368227) (lf 927825094175735832) (lf 1368227) (lf 1368227)) (node (lf 106115288670369) (lf 1071972721602969648) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892547) (lf 87970460172302) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3408241) (lf 1071953475719888944) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 7600923341861002149928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 101165808287752) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 6494019607249497178132) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844690577) (lf 1080971124496269356) (lf 17181573304) (lf 114910844690577)) (node (lf 1071953479747289230) (lf 7600977398250670227520) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085556937) (lf 1062924286098374664) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 1071953479075741744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007049) (lf 8855193839290336739344) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091763) (lf 122606955347980) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 140748628738060) (lf 5973385241) (lf 5973385241)) (node (lf 17248952513) (lf 7010555471708161441828) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 8707655929791062081578) (lf 4630683653)) (node (lf 10847144912192706764834) (lf 8264898036627138740254) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681079912863791333380) (lf 17181696060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 765690006005432334) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820593553129611) (lf 3383707) (lf 1153049059767681072) (lf 909820593553129611)) (node (lf 24741897609229) (lf 116559507521576) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 7231862342004387381256) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1044936278552674324) (lf 15772246187) (lf 15772246187))) (node (node (lf 46730922074131) (lf 954868685058244672) (lf 1071964470836232252) (lf 46730922074131)) (node (lf 11216124835161333661736) (lf 1080969471739166784) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 696403) (lf 8781695088973470040072) (lf 696403) (lf 696403)) (node (lf 141303419314353) (lf 17181376672) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671579275) (lf 109960827043856) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719529) (lf 122608298491966) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 855780690384781324) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 1044936279626416164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 1098971775351881770) (lf 13355786375)) (node (lf 22542605918217) (lf 100066161770526) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 87970057125896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 114358739238926) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 1080971123154092056) (lf 8560145031993947045938) (lf 9961593089371192508422)) (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 828755799051681800) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 801730904363253796) (lf 16175177957) (lf 16175177957))) (node (node (lf 3691192343) (lf 13825761358) (lf 1044949475510779966) (lf 3691192343)) (node (lf 106114751766673) (lf 116562057658446) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 792714901499052044) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007157) (lf 127557308776552) (lf 2007157) (lf 2007157))) (node (node (lf 88521357582479) (lf 7822131139562495524888) (lf 88521357582479) (lf 88521357582479)) (node (lf 4093992987) (lf 1044957720103157796) (lf 4093992987) (lf 4093992987)) (node (lf 6510321741) (lf 130854232637452) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 1153025969217847332) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869319544422404) (lf 3228003) (lf 8560090987698906873904) (lf 79791760605869319544422404)) (node (lf 97318121824393) (lf 113260301500446) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 828740405888663560) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 801728704534691860) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 10940039198) (lf 130854232637500) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 864791192066850870) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 7010564463514253410312) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 801734202898137130) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261056275853262868) (lf 16107724912) (lf 1071986467645800556) (lf 1261056275853262868)) (node (lf 4094058533) (lf 950352988990685192) (lf 4094058533) (lf 4094058533)) (node (lf 2023641) (lf 134151156957196) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164312) (lf 936839992964333604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780625) (lf 8264961083723387158552) (lf 10805780625) (lf 10805780625)) (node (lf 12953575583) (lf 950363986388828202) (lf 12953575583) (lf 12953575583)) (node (lf 141302345375905) (lf 1098986069003108364) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211559) (lf 828759099599880230) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1044949473900167206) (lf 1335435)) (node (lf 3020234789) (lf 954846691940007960) (lf 3020234789) (lf 3020234789)) (node (lf 869299194036617376) (lf 1099000916571226162) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 140748226936846) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3506545) (lf 8707718983484380266544) (lf 7379454317793297612932)) (node (lf 1400875) (lf 864783495485456424) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 114359947821064) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 792714902304587796) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845490254913678) (lf 918841538581725238) (lf 140753327554668) (lf 936845490254913678)) (node (lf 1450033) (lf 918839885153534016) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 8560145008904202862600) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363561) (lf 97867272781874) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7969822186296669536392) (lf 7527046280379342618640) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 14965768204) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 93462515236876) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 8707655926492527198244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 8707664936990316838954) (lf 13221568645)) (node (lf 12282306727) (lf 6715389548831227346974) (lf 12282306727) (lf 12282306727)) (node (lf 112713432342661) (lf 1071972722542493758) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 7010555459613533536270) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 878294295977984016) (lf 1153055656837546032) (lf 42334217707533)) (node (lf 59926403964941) (lf 131952670539816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634004080183119200394) (lf 1153011673687425032) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722662989) (lf 855765297222090772) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5704425477) (lf 1080969474624847936) (lf 130855843250236) (lf 5704425477)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 738668406630367244) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 127554087092284) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1310874) (lf 112159850332176) (lf 1310874) (lf 1310874)) (node (lf 864792845495894168) (lf 17181179999) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 104576584825608356753915930) (lf 1062946276330831884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 855774093315112996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 1153025969620500522) (lf 11208417415)) (node (lf 57727112241161) (lf 8265006123018195828766) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912860231) (lf 101164196659208) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 936853185627668494) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 10201096216) (lf 1153025970157371442) (lf 9731956871)) (node (lf 96768634470564) (lf 112161729380396) (lf 96768634470564) (lf 96768634470564)) (node (lf 129756332400842) (lf 1153014972222357512) (lf 129756332400842) (lf 129756332400842)) (node (lf 132507057627309) (lf 114360216453156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671562903) (lf 116561319755860) (lf 9003056047545201262654) (lf 10671562903)) (node (lf 132504104607913) (lf 8855446078252865290324) (lf 132504104607913) (lf 132504104607913)) (node (lf 778329) (lf 1098959680723648524) (lf 778329) (lf 778329)) (node (lf 16443547861) (lf 17181573280) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 7379454317788934766616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104751533025017882) (lf 950352991003951142) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 778271) (lf 107756703416332) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 1062963872275464228) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92919001325703) (lf 3228009) (lf 882806693846089776) (lf 92919001325703)) (node (lf 101716705222821) (lf 8855446048566051340318) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527523827993837576) (lf 8781289765007005958152) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 114359947919380) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 26939175854089) (lf 878307491728326696) (lf 114361961480254) (lf 26939175854089)) (node (lf 12819194023) (lf 112162400469046) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 855785093397463048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 114360619106346) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520954929301) (lf 83572547584016) (lf 1153055660595642472) (lf 88520954929301)) (node (lf 7852154917) (lf 101164197339144) (lf 7852154917) (lf 7852154917)) (node (lf 1728663) (lf 792723697592205324) (lf 1728663) (lf 1728663)) (node (lf 2056435) (lf 6494019616045590200356) (lf 2056435) (lf 2056435))) (node (node (lf 15100813457) (lf 7600923333064909127704) (lf 15100813457) (lf 15100813457)) (node (lf 35738356260913) (lf 1062965521945559082) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564843680) (lf 130855843250188) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457321) (lf 1153018272770555942) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 114361558679590) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8265042148516679974936) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223011888) (lf 116010288382000) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892581) (lf 140753326931980) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3244397) (lf 1098979475960266800) (lf 110510650499205)) (node (lf 128104447385737) (lf 10604183582) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 666607515668217864) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 828752501322055700) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316511015049) (lf 11275624488) (lf 140750240546878) (lf 97316511015049)) (node (lf 16040419471) (lf 1008906380142968886) (lf 16040419471) (lf 16040419471)) (node (lf 114912858316945) (lf 1071957875511640072) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946225) (lf 101166882226224) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349909) (lf 7526983229984559317008) (lf 101715631349909) (lf 101715631349909)) (node (lf 7852040213) (lf 122609506254856) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 114360215437324) (lf 1630359) (lf 1630359)) (node (lf 17248985325) (lf 8560054952304818077732) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 872488965) (lf 3506497) (lf 1153049059096592422) (lf 872488965)) (node (lf 774711505958748292) (lf 131951596797976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1597507) (lf 14161674300) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7231862345302922264590) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3449251) (lf 1153029268558086192) (lf 2885787659)) (node (lf 1053936882281627786) (lf 8855337967672552390696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 140748226887688) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 801722101559345172) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 12214362166) (lf 1044939574134423612) (lf 10134659219)) (node (lf 62126769446957) (lf 8265096213702441074752) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 8560172030501967134728) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 12349341756) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 253979) (lf 7379562399781945344016) (lf 253979) (lf 253979)) (node (lf 100617327796375) (lf 140752454795278) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368537) (lf 1062942977795899404) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 7010564478907416199204) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3440975) (lf 140749837778986) (lf 1105927)) (node (lf 127004935774343) (lf 94568603549726) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747289221) (lf 17181573203) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 936846588557803534) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 107212048367632) (lf 1098979476094484530) (lf 9887797121270128132100)) (node (lf 59927477755949) (lf 819749698234925100) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124504285601153092) (lf 7010510420318724866056) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429734148749316948012) (lf 140747420958740) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10268876933) (lf 13423108168) (lf 140753058463804) (lf 10268876933)) (node (lf 16174686377) (lf 8855392030659290234956) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 78069352218636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 882809991307231294) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 1080943083460100112) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228358195) (lf 1004400584444756004) (lf 4228358195) (lf 4228358195)) (node (lf 2056403) (lf 114361155076108) (lf 2056403) (lf 2056403)) (node (lf 3293455) (lf 1071946878650122276) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 140751448391722) (lf 13745036271621)) (node (lf 10920688686960707141640) (lf 109961766567966) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15503843527) (lf 1062924286097981448) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1062963870799069198) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 878301993499017246) (lf 1153052358436831282) (lf 10671480971)) (node (lf 129754184655012) (lf 123156845821996) (lf 129754184655012) (lf 129754184655012)) (node (lf 12322920488879339946054) (lf 936845488643506184) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855504637150434525356) (lf 140748495519780) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 123158389522528) (lf 1071971073677705284) (lf 10671546503)) (node (lf 450611) (lf 1080987063925211232) (lf 450611) (lf 450611)) (node (lf 974919) (lf 12349341708) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 1071986464424575084) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829777) (lf 756688308335345688) (lf 10805829777) (lf 10805829777)) (node (lf 1564735) (lf 140752454991910) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 134148203708428) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 8781695104366632828964) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1044926379994873894) (lf 1335429)) (node (lf 352291) (lf 8265060162915189489688) (lf 352291) (lf 352291)) (node (lf 106115691323553) (lf 1044957720908464176) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876131) (lf 792721504877281294) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3211631) (lf 114361020940336) (lf 92919001391241)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 747685508200841224) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8560027921910960783380) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97317584773257) (lf 1008900885470511148) (lf 127557308973160) (lf 97317584773257)) (node (lf 16040583311) (lf 8855337980866691924032) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353743) (lf 882780298319200264) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171696) (lf 114361021759536) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 119309428007061) (lf 7084306408210998558736) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307680295) (lf 116009482878988) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 140748494503948) (lf 6510288981) (lf 6510288981)) (node (lf 16779215084) (lf 6567833613938326896676) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7231916403891613597738) (lf 2483134469)) (node (lf 1026915284114751620) (lf 7527028273677414498334) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 17180549180) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 747675607495917582) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3187075) (lf 1098992670099800112) (lf 13624270987)) (node (lf 26941055131661) (lf 918826691014000680) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181279307) (lf 828752500516749320) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 1153019371074240532) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 918839888039215168) (lf 114362363183164) (lf 7748434236364146507923)) (node (lf 62125695639569) (lf 8855446067257749012544) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966672) (lf 1071971069651173384) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419347121) (lf 129754721419372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269907) (lf 105562780467216) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 116010289201200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627771322520) (lf 801737494051029004) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178761) (lf 101166076100644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 1044928579018129450) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 8264961087021922041886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 140753058463827) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 114361558482958) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204103) (lf 774708756306296856) (lf 1062947375842558002) (lf 17043571204103)) (node (lf 59926403915789) (lf 7822320301741961707564) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601103884) (lf 8781397851398063046664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726093) (lf 747687708834709540) (lf 15906726093) (lf 15906726093))) (node (node (lf 954846693886673028) (lf 112163273244748) (lf 140753461166140) (lf 954846693886673028)) (node (lf 106114751766697) (lf 123158993305676) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704738771093) (lf 1071934784021839884) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 114362363936836) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521357615255) (lf 7084261376612771282968) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094058539) (lf 116012436717604) (lf 4094058539) (lf 4094058539)) (node (lf 2056347) (lf 104465953177612) (lf 2056347) (lf 2056347)) (node (lf 3178773) (lf 8560145024297365651492) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 801737494722134064) (lf 40134926082057)) (node (lf 92919941079177) (lf 918821193455861790) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 6124958618387998687240) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 8781695092272004923406) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 13960151100) (lf 113810124955783)) (node (lf 16040468651) (lf 7527136373262611120182) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967755) (lf 1153018270757289992) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648379043718709326) (lf 1044926383753330726) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1253401) (lf 16107044899) (lf 1071984268622545000) (lf 1253401)) (node (lf 133053122240674) (lf 950349690455752712) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777875) (lf 127554087092236) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 747687702123823140) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123705863954585) (lf 8855211858086892765208) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228309023) (lf 116010826154026) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818520) (lf 140750239547404) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309861) (lf 1153055656032239652) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 936853187238281254) (lf 1335431)) (node (lf 1400995) (lf 113259898847256) (lf 1400995) (lf 1400995)) (node (lf 141300197695665) (lf 140751649767472) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 855771899660582926) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 1098975073886765104) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 7822284270745919422504) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 87970057519112) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 828755799856988180) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 792721505079378056) (lf 11544059948) (lf 140753059119208) (lf 792721505079378056)) (node (lf 1071961176731369614) (lf 7822338327135587500096) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132505178579145) (lf 1071931485487333384) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 1098975076840013872) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6789122479188201341064) (lf 756683910288834576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957927) (lf 116010288283660) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 792726996127137804) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 7231916400593078714404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 9002803834970951778346) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 8855193846986918133790) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 114361960652862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 936842190511226894) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582155) (lf 1597475) (lf 9003074054247129382960) (lf 24740152582155)) (node (lf 59926403964965) (lf 8855446054063609479208) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 936838891573641224) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1062950677062189076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704425491) (lf 954870336271843392) (lf 140750642249788) (lf 5704425491)) (node (lf 11216124826914660876304) (lf 131954281152576) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1745107) (lf 1153049057083326472) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 104464342564924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805797013) (lf 8265060158517142978576) (lf 10805797013) (lf 10805797013)) (node (lf 106115288719513) (lf 14161674400) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 882802288551657484) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 1062950678135930916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 140748897353770) (lf 10134610055)) (node (lf 57727112241189) (lf 7527136360068471586846) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 738665108095467528) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1044913185855340558) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 107212585238552) (lf 8707718984583891894322) (lf 87420906365067)) (node (lf 130304007577771) (lf 8265060173910305767468) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 765686707470549000) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 101166076919844) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563219) (lf 13826023502) (lf 1062963874020294718) (lf 2080563219)) (node (lf 132504104607917) (lf 123159127523406) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109332) (lf 101165002031116) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852679253) (lf 129756332032108) (lf 7852679253) (lf 7852679253))) (node (node (lf 105014166282383) (lf 8264852997332330070040) (lf 105014166282383) (lf 105014166282383)) (node (lf 8254890027) (lf 1062972118612672548) (lf 8254890027) (lf 8254890027)) (node (lf 6241820749) (lf 134152767569932) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 936856485638996004) (lf 3473689) (lf 3473689)))) (node (node (node (lf 84122371432583) (lf 3309923) (lf 1153019372953288752) (lf 84122371432583)) (node (lf 128104984289447) (lf 8265096195010743402526) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 639585917903945736) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 101165808386068) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 13087522846) (lf 134152767569980) (lf 1187857)) (node (lf 12819243151) (lf 105565330604086) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 936846588155150344) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 101166479573034) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573011789929414664) (lf 1335416) (lf 140753461969006) (lf 10330573011789929414664)) (node (lf 4094058517) (lf 950356287525617672) (lf 4094058517) (lf 4094058517)) (node (lf 1777815) (lf 17181179916) (lf 1777815) (lf 1777815)) (node (lf 1693419988264484952) (lf 8560036937906308562980) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12953329817) (lf 8855256894083166552088) (lf 12953329817) (lf 12953329817)) (node (lf 12819292319) (lf 950367284923760682) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 140750642249740) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 792724797909237798) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 1062963872409681958) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 116558433779736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 140751649783858) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990851) (lf 6125057700878335901710) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 9002866888664269963312) (lf 7379454317793767399558)) (node (lf 10994736873683535806474) (lf 105564391079976) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769540) (lf 1044923083607834632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 7010555462912068419604) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638256168252850312) (lf 954870335600754742) (lf 140753461772398) (lf 7674638256168252850312)) (node (lf 35737416605737) (lf 112163071557696) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 8707718961494147710984) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 855781796473192498) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822190145161576584) (lf 8855211853688846254096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 14161674252) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 855777391849848844) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 9002803831672416895012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3539273) (lf 1153019372550635562) (lf 11074183301)) (node (lf 11342766215) (lf 7379472335485979164702) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 140751649882174) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 7231916388498450808846) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 878301992559493136) (lf 101167015624754) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 11275272232) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 114359141892116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981044251920580612) (lf 12886237248) (lf 17181573180) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 123158724870216) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 747675606019325964) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 129753110380604) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1261716) (lf 113259361976336) (lf 1261716) (lf 1261716)) (node (lf 105565532897448) (lf 1004393987374891044) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 1098975073886666764) (lf 1827019) (lf 1827019)) (node (lf 3293453) (lf 882795691481989156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 936856486041649194) (lf 13356032135)) (node (lf 26940786647049) (lf 864777997927317534) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302181895) (lf 74770817318920) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 1153025967741452302) (lf 16577847527) (lf 16577847527))) (node (node (lf 113809185431687) (lf 13087473688) (lf 1044949474705473586) (lf 113809185431687)) (node (lf 1062946280693907620) (lf 113261241024556) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129756131049668) (lf 6567833598545164107784) (lf 129756131049668) (lf 129756131049668)) (node (lf 15906676941) (lf 1044925284241702948) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893319) (lf 14228414548) (lf 1153049060707205182) (lf 10268893319)) (node (lf 132503030800529) (lf 1008922872817385556) (lf 132503030800529) (lf 132503030800529)) (node (lf 729159) (lf 90170691190796) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 1062977066146562152) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8191210140627843104910) (lf 7527028270378879615000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532541) (lf 1004399485067329574) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 13959135244) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 1071971071530221604) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187370119) (lf 3309929) (lf 114361558761520) (lf 110511187370119)) (node (lf 97318121808009) (lf 1008893186003435550) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098123534344) (lf 9002650693891923230728) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807456308923179341512744) (lf 140748226986004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175837705) (lf 900827139132686376) (lf 1044939579503476798) (lf 26939175837705)) (node (lf 11476983951) (lf 113261912113206) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 882806691161735176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1044928582776586282) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462613) (lf 6198817656675055681552) (lf 1153052362329145452) (lf 101715094462613)) (node (lf 7852154901) (lf 122607895642120) (lf 7852154901) (lf 7852154901)) (node (lf 1827015) (lf 101166075904012) (lf 1827015) (lf 1827015)) (node (lf 2056427) (lf 828755800930730020) (lf 2056427) (lf 2056427))) (node (node (lf 15101075617) (lf 7822284261949826400280) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047702576) (lf 1071972721200316458) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876645) (lf 134154378182668) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 7010564480006927826982) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p37437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d66738235115e1fa46888d25845e32dc10582bf070634c43a591831a5a18cc10f91e7006e349432492658aa21d7a8c1c2190e9649941178cb704162e145c3864324da087c8f386390c5a460c6928d2b073610ac0208551239e114a936c22f196e00bc63242359992339c11a9266a4d71a743615269814a03ec05f42358ffe1fcc1178cb704160e3411a82330c021954002804d1a5e31ec935829f24d149ae1178cb7055649a61838cd8a4cf086493383710e96496c6985267845e04ac8f34235845e32dc105838d072e33241298234a4cb0e640968370a4c7473c2c5865b0d2d49862d2858aa4b708bc92d8cb6a4bf18ec349525d9a62496e1c18d10a4b31c5434a525780be093a8e4c041239121f644f887c8f7722c43dd5255916a2282929c8030f4a47c23cec79d000d494607d83328f431e84003524f913e221a19cd2350671493621486350a8210e28c2c21323091f6e0bc87ad8f5a1f6a925c5cb09b908b61098641045949263239247842608b2920c65d0d2548fe02d858a88ab10ac22a523d80be162a91dc6570d2947fe1858d1aa3f71b0c19a890d1109461e3dd890d916220323fbc64b0453084c114422fa47e08bc6804369842647fa117c7f704260da4325923d045d0da61428d2b0fee084c698836919ee3444923838519b224346454369850a34ac314826d1992194c3fb82512482084c1b4836706fe322c01f822f0c8e19346968d250852243466c869f046a18143fa88b110e524368c3803f04260a9c91d890ca3ef084c8fb47f784261fdc66c91fb19ee340468892478792346c1ca836f06da1d2c0958d31070a322a91cc12b241147ee3fb8cd9079e34423fbc2210552094492091fb19ce0b646968d1118ca1fdc67b837706f20d9c6458d011a6209b41429239199234ac32982350c4e1c2c3fd888b8d961eae3d5888a8fef49041ef825123f6339c10992470256322c1c28d311a021d2c136828506de3324695838d0fed491e92083df04a247ec673821306da0e34680826d050a332469587f78ca61c2c3fb8334a48b22bc3f95241841a332491f826d1a0148fe91f92411a61490e10980430c9a08b2920c2131a220de41c28cf7191600fc095822d0c160dca91fc2130c9608b491ec00d007e322c6888377241233da8fac6570d251e7e3f9879f11061b0a3fbc80f046a1e963d287f6921b084c117864d1a4a191c69691fb19ce319427084c5121a47d291dc2a923f6339c109800b045e319432382c91a5948e625f84c523923492354c6a90d56174291bc7510f1d48d63f988af101548ce0b583b0a46311ac011522f90160cda916c7f5100322c4400522b842608ba914d1fd0f71489e21580430c9a1142912c42b008619342295223841a08d2910c79f0fe608d290fc2130c8208a28fec8af0ffd47ee8fd821323f9482e2bb83b0a3f7084c16d82d51a5a34446328cd9241647ec692864d067608b290ec4b709b9486e2d684a6a433470c0df52178d924856063921391121efe43087bea42316942ab520f8f7a483644f8830a3f7319401882db1a5a131431884291a220b5466c920b0d3e0aa4109833b045a182c3258d310d92221c3d2883108720f3c2a08cf723f6322a905c0a70552084c0068025008600fc6928c8b085218c426280c70f7a1e944188439079e150467b8d3124131d2c1b95207814e0af406342278426089a902c213008619341155203910e1fb644f87eca4031ad405982a6a3fb47f46458d0104fa08a43258d31070a34428ffc64b0e960dcc006822ea3fb00fc113827d1a0147ee0958372921b0c74335890d045e191c69683070e161cf456c48758f4a21d430251f98ffe22bc44151f786da0dbc006860b045d47d6632831d18f6046c07d899ca3e7168c2fc51f1841e013411b51ef8f9247b645a87dca3d7195c34851e98e961d7a8f3ccb71a220e0464551e58432478e0d783729d1f478c74783851f85478e1c183871d8147860258653046d2a26544867915a5477e14c82910c821a428eec1b101661742532c0ab015e1742531c8a5114e209234dc69b145a299433b8a62a3b722a48ecc89b1075475e2ef85a90a4617e2541c0190012192422940db81b6474a34dc69b147219d451b469b8cf219ec54146998d36181c34c51d58bbe14dc2d1858a9973096c1298cb8a3a706b40ed51b18bc246c28e8c20d0416083c7b451cf892612142c551cd8d5e1c028e5c58b0ba21d343b644a98366078c0da8022894712a42b984a2a39310ac2a8864908a91ac6109864d045d1abe35886af0ba1471e25c85d10d5e13fa8e2c5ad0339470e0d781b1004547062d6819ea37f21948dec8b3109d46ee0da80b4a37312b426451b7897613fa8dac5e108c212cc28084f8a367177c28491b188c213f28d7c4610bbe142427c51ad8bbe14542fb51ab896613628d4c75106e5469e0bc91a58fba22d43e841a18ed6188a0cbc1a10aee065a0d9c1630366078a8d1c63d0d2146861ef8400a33f1b3c36f8622a33b1b443708622a3370d9c1c85199827605da8cbc095094916c62d087728abb14d42ae85b10a8d46562ec858f0ba617aa8c9c1ad03b946462ea85eca31f34bc696870719cd46362ec859b0bdd462e2ea91898bb2179e2cd85e6a30f18743049185807e08ba8c1c12b06e14606105821e98c74604017802b18c546066c280271969) (ReplayFast.packedGroup 6 0x11f633d847ca703196434b537d8bc211842c552d7870e3eba954c25d1edd493e2f192a890d7177c28a85f890770cbc3884831a49e20c241bc5df25ad1f6632086948fab20dc23c45538bb2179c435886710da229c45587d526b511f629b806f0b424df42b5856702f21f5c3ec889b10da20ec455847d0ef210c43aa8552a6ff226c2b3883b08fd4d6e2d0806f0cf64d6a2f5c5d90bd54df629b85a10cf64dec3bb8569115222ac44d886d10761f6423e8171086204c42aa537b8b4201bc33d937982f249cc3bb53778bba054c0e3537594c60ffa9b9c13125894dc62b187dca6df1dfc3be8622a6db173c3c74839914e20e29b5d2cd02e14da61de90f8a6cf1b549b3535ba6b605e29b3c6cd0c4517ee2ef87930bf54d969418776a6c7177c0f992eea6c31d9c3bb45458a6a15120f7c5e30b5607bc2fd535f8aa64b0c21f86e6a6bb1d64944531d8bba4c723eec5dd080a208441288b5114e1f7445281c726b715ac3bb5359832233a2568c6770cf62b429abc43322d5225e45288a7112d4d5621984788f4f001c43087a6a6a7054c0ba45578a6e155a9a8c34d0a4a047a9a7c06902f14d360cb934b833205841df53498b0e06629a3c47f268b47643eb482b8d323d923e6c82b0f99333e69a8cbb04ae333a422c8b510894d0e32b870082f70cb4195899e82e305ec2b18170a6831e4c980533f8a2e138299ed2cb10494b0e29b92c2a4f714dc93d533b8cf61674036933988b211fa99bc86f266b20a4203489991362262999c6d90f114cc612a8ce0a65f10fc2a9532d902e218a940c5dd25014cae1f5815324ff100493f928e875716841d55329a6261dca993c7950696107a992c14300454c8e0a481bea50b16648ca875925090eae0ba92730ee50ea61d4858907554b6696c876ea64305240b085a703354c7e09881c0a63b071c98dd27f08094c6604891c0a62f177c3cc92eea62b470c0dc5313a37a228a988c08300ee008a987c79506c210920edc7590ee5035e2f181ad03b6036c06b8109252e0662908c53724214c3629a84330a85205e45a8816a617176445288a710ce17ba948c5350ba646543ac9290a6131dcc92ad255102d215645a88550ad94afe98488b50fba4afa984c59925ff176497f530790d6219c43688a711561f542d8838502e94c1629b81490aaf169c2ab53038eaa1dca980c5df0a4216a42fb52ff90c617ba97ec3751dad4bee09892f98ba61d649464829905620a2424c89b10914bde0d681bca5eb1b6428f84dca5e701ac0bc52f18ece466a977c5270bf94bb63cb85faa5d71674974c6750eed4b7e2ef81eb25bd4b9e035919887e706b41f952e58cba1a5295bc537256d4b8e01c807725c3470c0de52df82d20fdc8c952dd81ce008a96dc3f108414b662b3847ea5af146c2fb45e98b2e17a2957c821104e22d443687dd10d64abc0e347e790561f9a96ac51d0bf14b4e2e7878aa5a30e0c7d652cf82ea4b3643392cb914e1f52940d281038d4b263e8929d02e94b1e0aa83ef25414aae95587dca543166c2ec81a72566071a3f2c7e52542100a962c5370aad4b0e21d8552a583141c25984daa57f056494752bd80c605e295dc5370aa54ae6436886aa56f05242ab52b582560db2959d1a502e94ac60a9928e8143079c8c9409f813e002405052598cae18ec92c52af8ac617aa427c5d30a6a166c2ee884ea55b0d9c86552ab916a218a1f9c5e307e605a40ee40db82ce036a954c1b501ae076a953c1f903754a262ca853525114a968ca92a3880221ac950c86d104d4a7e36c878ca53b04c40dd529b829206ea94cc24b07654a5e0a3814100454a562ef85faa5271184253528b8b2a14d42e9928aa52346fc2a3528f8bba0fac0d381c6909f151c42788b310ca17a2945c13b25150e261b38388906f213c4598836a51b14d42c7928b8a8e46fc8ca52898a8e05d43e9c84f11661f4a943c86d0fc94a163b9928390d621b44555281880249fe3ee88b5104147ce2ef91f2843f00dc10f527d8b4a155293dc43b0aa949e62d08178a4ef12ec8d747f380e61fcc45787aea4eb199c332858aa4af08543339256a3c7186430e91e2a4e722ac938c86d0fb149be31e8692a4db18fc8e78696a4d718ec37352679a2208d467b822f06ea32da931c0b10ba108d611a8d00a4bb1cac31d865d04ee1a4a91cc2192471496e3509220a483015c2c5522181520a7a8ffc65b094134c621484c5087133268fe87e8991708643a58370906721844194b87a48a1fa25c2c463094d08d611a8b85082e34ca5c2d1ff045e32dc1059267071a0e5c6648c8b170a34ac316865304ae087c91087e8970b499c1cd8399046a08645c28b870516496c698874b241218f4095875f078a169c9318554991708641178cb70066322c095920924b91a063298680a3ff34441178cb7059631928f3c69f0d91463e32c8622a3071c149354d2588ca008a486c0a7018d1ffe2148541086d08d6673822f196e08d41298cc904a20e5c10c82611a561974127805d00be00545c28b8706e2182c3a7858b078616b434b423599ce08d44868cd90ffe3442486cce7046a08bc65b830105fa34bc68d8d11057e2434381918f0e1234ac31d8c7b84f249023ffcd250fd222bc3ff9183015231ec18483c91a35243669283fd0fd6243419a5183845e32dc15f820b053e1a841e491ff1a5d)) (q (ReplayFast.packedGroup 6 0x97c844538b80d24e2aa3bc8350fe151d63228450a8e711b42c5547181a24f72a37c8710eed50b6a1681c4a8db12dc26f546b8fce22b2a34c8ab28cf4ae42f5546582be026aa31c6d90daa1142a30c585094d517e0b0819ea8bb118427b545b82be0662a2cc6770ef1515e0fa8091032d515625685bca8a715d42c48198a8a31b6428f8742a89f16240cd544d8b9a1372a25c64908a5512622c928ca7a3174c2c7843327a1511e0208452a88b114c32284dca887078ca20c0e701da008aa1fc50509664f5aa1ed40d0f1d46ae28291aaa5b301b433d92d8a5ff174c2f4886710e2163c3ac92fea877023c0cb524f82ba493c06d9296a87315cc2c3819ca86f12cc27f54358c9a1152a19c767250950c60c281bea85f2124434542d8ad213a2a15c3ef034e4eaaa14c15f2745509e1f792f081af057406b54258d4e1b9aa11c4310eaa4aeaa10c5cb0f1d507e9948546a83b04c4a07541b8df613daa0cd2cb27d103be07791d2a7c7142c9f154178a4216a42fc41dd835a05a41fb81dca82b1164068941527d14ed69da8546a82b20e423f5413886204c42aa5411826205c2a07c59f0eaa156c21893e5a7ca11eaa06c5cb09bd502e0aa92f0a81309143b58668a80f054c2d084ad01a207143f087e310e24b2c424817509d204c42b39303258950160278098a807054c458c0d11161500642487e2a7ff4dbc2e853fd8b364a429fdc17527f315ac3b947d38fa605c22b6c56d23b211fa9fbc75902760eaa9fac5a30bed4fce34e86270cfe1b149f8c87310f54fbe9ef927326c14fb601c8098a7d7091433453e98fc2211c45853e7a7be49cc9b151998b2a46629f2c56902f14dce3aa937289eb1abc27a84bca7c7118427c529182764a429f0c4ad237203e427453df82aa05e29eec45909d14f6e01e844ea7b319d496c48b382d622ca9ebc6fb09f546fe8df8542a7ab218c8f681c4a7a710cc2a284c7108621429e8c545237a21942f547d58bae10cc3ea8544a79f058c01153cd838a032c1a28116a79715dc8e953c98c9211429e3d3130a854f1625984f6a78712b427445bb8b7613a29e0c1ad03714efe3169180a77b032c27443d387a616f29ddc7a710b94ee631f8450a76f12b4263870509cd4ed63e98172a76708f418c53b1847a0ec2919c24324654ebe33a8480a55f21c495792ff08621d542ad5395847a0a623e7c79d0f9d4d7e35982a6a5c74b8c0bc46b180861ac2971d2cb25c54bfe33a8778a5c7219c2f752d7a3da4bfa957c83910e219d423c85670eed4a3625684e6a4431d642a351e1808211428e3c3e7232308f41d444d389a6174209ac029026a01cc3d087b0a307118424f4559813a00e401e85589a6300e401e8554997305ac45ac0550b1522ce0b280229163176c9ca48af8a6e4d7a453c1f525c5035e0f680d68bb317648c848a58bb24aba254c5e30951227e2e9928c913717848e34891870a4b5a0bdc31f02f5087e31c821e911b189c8c14885841a4882440c6311a6121de12c8cb890db09748f041c98bba0722119c20d046508de10682368477083411d429f841e0a7a21ac429086910de2148436887310a421c45498a6a1522274c5db09d1151e29a85468a8714d42a145ed8bb217b20e6c5dd039907162ee81c4839717740e544ed8bb613b2273c5db09cd13ae2ed84ea907b21b441e47a3913e1e8a3d9c89f0f65216e458885a8f4322c43d0482f916220ba3f5c8b10fd521ce45888849087226c42147cb91361f2a3fec89b0ff91ea645387a890e3229c452485991662162420c8b3108120564598814901322cc40445bd916a16f240ec8b51039207e40f889090c3207c4404835903e20d23e3c8610f8d1ed643087b48c0b22bc302479d915e1e7242fc8af11191f0e45787c28c0b21c4302485d90ee181242dc8730c0916f642e85bc90b3217c2de456d90b215b242bc85b0ad91ea642b856c800f1ea400347a38f46001a9d6c6530473083411c45e98bb217a29d5c159038f17740e353a980360dca9d3c74b025a0e641b852c38b4a4b0a9d2c1ad03ca05740ee53638ece16c296ac5df25a94c5e3c99362a5db081c98b52b584324ad293ec53724f9496e2ef92eca49b00d49265209841e496a06dc5e301b5474e2f191d2a3d3192c8f451b7843248228d4c5e1236d33de10c91a8889b10ac22644538856114a3a9c53b0ea504be29e812e8457084c115424f842a093a2fec5df0bf917e62ef85f88bef177c2fb455b8a6e156a2aac5370aa9156629b8558897b10bc25e444f8856113a228c42b08a113e62f084f888db10b423642a7842e0a9a27dc5e109f513de2f084f689fb178427e44ff8bc213fa65bc22f196d08d611a8cf686e708641b9437184320dc21b6c21906d90dbe10c836e83c3178c0f051938bc6464a0eec5e303b9077e2f181de90d716a443543f383d20fca900c217240146b62d491ac8367178c0d953a380464a5c9d0c15b03314bbe2ef81fd25dd4e7e2ef81fd0a4e1e4c2fe539d82d20fdc0f1c5e303c502862f1816907ee02829cdc5e301414e668908fbb070643e29cbc4630b154e560e285bb09d14e4e230850d094d4e4625684c6a71f00e404e938d802a053a9c5c1552713166c2f3c5d902f24b342f3538789661372950c15325414e1612586688bdf17642f753838c261a4a997c5370eba4cba9aec13b26b9) (q (ReplayFast.packedGroup 6 0x1694961927b0eaa04c4a614393841a08441c945b98fc621243f085dd0b7112062d0867500d605e49a284808b73034422c87a90b7213a2a95c5a102e9525e2d09496aa5316849b1937302e9530e3b394c2a5bb46743c641df82c64f048c981ad03be05340b392dcaa4f149434784a6aa4b06cca9281e30952173423484f8aa4b161c0b384f92a4712ec011552189fa13ec2c385cd03c5547e2d2927aaa3b1aac25e551b829a0702a8cc0792a2f037408b551581b2037401154c9836206bca3bc08500f2008a302c5190241133626684cf095e181421b53f7a16203fc70053ab8c160dba071c0e302394cce049811ea60f19fc43087f083c307c40f04007800e19fa948c5770b0e129276ac4d90b964cca739d2ab275511ce316918108172e1c11b438988e6102c1dd8e7308ea0e249488389077611cc20583b51da94b1e00683709dab53249424e758c321d7a427ce75109e0dec1bb8ed89ceb39d478e83811da90e261da84730712214c58194ed14f54a263c592878b9e06fa40ad3070bd511ce5b28e7307120eec1da8a29161a214c09d8472881739cc1c483bb076a102c5838a2316be04ec2ca8853102a29fa73dd47708692c06292812090370fbc0ac9427034e206c94381cc881739cc1c483bb076a102c4fa885329da275a205ce7307120eec1da8b01081629dc429c1e92781058e0b191928817102c206928927ed102e09d847508164a240ba87d1102e39ec0f48a4f10a64bc273dce7b27824b1a944c15102aa293c0f491928817102c73f4b01877639cc23a83b50386054c580875902764a240ba85b70fa247b49639376a7ef531c9fb4b01a9da2c02a89c1fb08455446372878caa1f1b9426f550d8cfe01cca85c7b510fd5426279852eaa0f12b427543ab8eaa0eaaa82c6db0f1953b6a1394ed285539ce0ff8e72a79f059c9e7550381c2077a754c3751d5107861fa80e103c154063be836ea96b1ae4a5a456d8bb611642b654ff8a3a17f2a7ec0f303bd4ca69948542a84f0564a1354fb8c321b9aa76d287103513b627681cc9cf306bc0dd4e7387120702427ce7906ea39ca40ac1a707de056495993aa87171fb43de4389877604c41da884f082a07fc0f492c7071653b440a83890715528e36d82e6a58f0e2c429c853160627e452a94a31611214e3b38853250a4b1aa7ad4f529fa53ec81682cb1b2d53f615582c1057e3672a7dc2b3056a36caa7ad4f51f2635f415c8f7ca9eb53d46bd82c51f0153e615582c3057e4142a7bc2b3056e424aa7ac2af055a3602a79c12702d953c6309875ea06f425c6df82b9206d4e36004938ca5a300fc772c64b2455213e96892f7109e1e5c772484f8686213aa6cc00b0036053a427c3bb02620ed4427838b96d60e2c586484f87760ed4a7883b502620eec2cc94f329ea5364581884f14a953d62cc8767283e4b1aa79c759258f2c0c53d92c7143d53c60988389871253a63ac8b6087132c241c4885387de2a0223ac59929d111c629a8471109a214c8de88550f5a228c0bb84750ee953be36d82dea9db1d9ca6494c725422952a75c15325664dda60ec77d0f19206602084548abb01ac9c4447387162daa238c5350aba152423981770fa21eb442a88ad08e111ce239847710aa22843ba4815902a287c9508a7a902b166460e438b950e4b1c5144389a9d22a045b0815906ce4bc440c8815237a0e241c594e715ce086c5a786e505cd53a62c985a11431539e2eb8546a9cb196c32c858aa9bf537c27c54e38ba6151a1c4c3e307115386a708a1d0b3216842ce8a06a9c3163c2ca8591140d287650e859b16bd537e18784f6a5a30eec96894dd829e06bc0de54d78c961d7aa6ac5d726274c4c2a354a98c7a52a2968c3b5007e4ad42068f25081a0f9ca6b94d4a1d30acc15f9038985b30b487492d121a543a61bc837d1f9530b67f790e922a12f665ec8c2c983b1d64a0f4bd997b20de460e54db8ece2692a6cd4c9143e507e2e9941ea9af0dd47734f43a59e462a791c15502e930b67a18c2d1e45535679b840d1e89534e2c994d18eb2533e2eb941e8a8b10cc2a254cd8ece2c0aa65d4690ee553263b389f8a98f1d9c58454c58b4221c496587770ad605d2772c343084530b61ba8ee4983b0e0c76a4bd997b23c7260dc50f0bf92f661be8ed8978f2f1c6168bcd06fa306a5e3cbd9183a0e0c5e34bd986f20dd45ec50e986ea43a2a61c1550755530628d85fc9a7716a494a480190022032635cd3b18d603fc70754bf88c2142c25354bd812a0ee40b091c0a917522c2f554bb8882053493e54b98f561b12a5bc51b0db2492c94f51ab8db246aaa5ac6e90e7552ce0348170a9631b6426c547d876a51f2a57c00b01314f4e2c893d2a72b0d0c9ca54ad815a008aa55c081004552a631d8790a94f13cc29846058c0a20b2a41cacb03fe520aa52c50f0df61d02276d40109d9520e5658ae713e62b8ca418aed0276528e3ac884ea9430fc4993549f876a0d7420f447188e21dd2003c861000d52761f3841ea5574aac8ca549b886644baa4cd1ed2855525e035867527dd52561248022a9270fbca48c1a710c647b49d5548f868608f4149468d8d0e1a34311548d847e0a42a45d28326c552260349388a90f002c90c548580d25164455927102f1520e0f48a46a90303440e2547f84620e4aa3ec343083d51ee1f8841ea8f3) (ReplayFast.packedGroup 6 0xdccaf68349083a53d41f388d12c134a844714ce9885610b430a860d0b4a33a2b03c349083923ae215956d0c3e18343af81fb11d60702b02d11b21e60e0c7db55f786aa0b9aaf1c575075d4aae30a860d0d2e332c349495d885610bc28f84da91d758141a4813103ee10acab680110c1a48ac92395e30776023c212841d0242045c1fa872d01ca1b943cb8529263205440de83e7034625ac47595f725562572475c8eb25f223cab02c61f00420dcc0fb8bd8abc70044306835505c60b9c92383bb011e578c20e56038b464aeab00c42f085a144407284f89ef310ac21686150c1a16a42918ce9893e12840498692999f33a4667825d04c63de27fdc5191ff557fe44c870cabfb10ac21784deabf710acab6861f0c1a06f42e7875f0f1d57e68b690a90e0e45baafbd2f912c1409628c84da9fcf09fc11548d38c1a004491586150d220064010801f2bce235446888d307c6553c7f54f778b9e06ea69ac1bd11af173c3c648d391ae19d44694ce99a6a409412a8fe69287250c4b24ccb8a4a3fea43bccc119d221dc7bb825f1995557e215842d0b5a1292aaed55f2ab957d619e947aabe70d5421255f184365524166955aabdf0fc421155ed92020044010801f00322444af383e3043a3e047d78fa507b20f0c1f88fbca32f16b4215842d0d1e465a282c505296310ac21794b0aadb169cab655eb885e14e4af4c1ad0ba13fee215842d012216b42504ce9998233a47cd82551ff54aae95581c69c23034470855db85ae1b9aa46c3671e394956915834f248d48d692a9426a307254c4a4843312c130ae28881fd0bf9304e285918297cf15442294bd798562f5c15f82cd18252f5e5e282c717ad2f9603c948c97b71be437a862297ab135c9134bbf847a0eba5c6c3ef13492e2e5d195db18692dce026923490db08344364b7196e21cd45f38bdb04aa2e325b8cb73177e2f5412e8b7096e72f945b9825717152f9612a826317c9570e029809696f3570c5bc55e7842e0a9c30d8022985730ac60482c31799579699b9194abc70c0c08b55e1ab7a57765458b91abba2e645ce82bf17215776aee8bc5058a2f32aefc26105822a2aaeec2c105963022aedc2cb17b557660d39376abaf190414395d5807608aaae4c27b2b91574e3da87eeaba318443734801855e2002adac28d0e6e0d8a607c2a30542303cada824eab87570c5c5825f17a9570e13095c2980b19745e4c72724bd2dfe6028bc904be2dfaae7c03124d1303e30a824d00452de65e28b7904c6303aa4ac2a1292956863c595a10f1d57361f5898cab970fbc5304be1980a2f841298bc8ab931974ae3c053049d571634f829ea6f3054c9bc55c384ca2dc25efd5c317be2de412a8bc4ab87570c129825916e1570e5b9825f177d570634e86c4ab7f00e404d55bdab7a56fc5df826117c956fe12d825317a956f65e28c0f04ae2f7aaddc5c12a090f4e237852887a30f441e955b9871602faadbc7bf24d156d600c8622ab671efc05f55b180965692ad7c7eb101a0cda11cc04b047156b6350829eab571c24328867eab530134ad255a7809a08daad2c655046d568e3698622ab431b6c3cd559f809a56763298236ab3719fcaccc8610ff53326664829e984b309460282611791565e2d59294ab2b09841318ce0ab2700c421a920f018156460159180a40718ccac792030d894c1e32893069003029c40053078c5a4c1cac7c02f23015636248922690031a8419b8801053d562e026958aa30f0cdc8c380c2ab17194c91ac337246a08daac4c0a7053d3a96ac48ea507023e8aac4c37706ea3a1a0f8c3f503e1561e0fb81c0ab0b16ac10192d483e307c4a8155838692080420e558189ee13fc0848532aaff03a48dd557d892e18fc01e8452aaf707e4a0b4129825202ac01155798b2e17baabbc5a70106052c0cc55759b663e4c1679092aae700f431f849708a155c6888907f0e16443a7b3c6ad0c8e0b643734aa58cee19d45524f619ece3c543858f60aadf0b64aa0556d82921552ab5cfb51a0609548045569913221a2a89c3612a25559e23786909ed71914324879099833304130825b04ca32a2660cf6b04c6095c6605565aaca559c84c4f6b9ed632b2ab3cfa105963702ab2d5651f960b046f45565857e0b146c74eef88de10d2568cc9f1dde095476f4a8995162b445448ae8aac700e404e5561aac23e346d682cb20ad5586ab082b90566363aab0d54f1f95557eaaf8fc1056a377aaafc2b90566361aaaed04d1b460b2c7c25549aaba55246ce82b71b01552615e9548aabb378c7e282b520a1556eaad82b905963e22aadcda70566362aaacc2bd2275555e83482b31fd5555638a925e9287259c33a8942aaa7061404b509d836e17427cacf95213a3f441638fbca13b0afc16191289f2b3e5484e82cd211555461e7905c958b0d9c56255458baa5512aa7cde9056a415aaa6c20524b5552e6b182b31abd55261678f80aa8f0e241e14dc3855e370a7b5c25d1ed555162cc867726ca17aaaa1c27f044d439683b8fad05864392aa0c647045154fe1c59180aa7b168c94a553b8cb21db2a9cc1e925ed54de2cc85eaaa6b13aca99c5b30bd554c634794beaa5f17542f5552d8b3601ac2f792cd27bd54a6433918aa9871d0c279873aa68b08541098294a61700fc0218554a5d321c49659528a4f7166498592e88f53)))) (q (q (ReplayFast.packedGroup 6 0x4e43b28763095d4af695e89f8ad771d5494452bdaa8e17542cc85eb10c647b4b5d95d8823f054c8c5886310ce47b496581c501964af408f520b8aea482ab5dc3e7264d5ae61f8841ca92b0c64a4a8316ad6f270450f81532bb2069cb1583e7038a2ad406580d1069608f45aa86fb06315ad60318972ac9f142cb2756b3a5f22ca2264c4c92a722cdab57c759237d5ab62cc85eb10ce21c496593fa8993132459b56a5a926462ab33c64510314e563b38772a64310cc8b4528580a6026a8dfc433237e17aa53ec4fb09fe11842994a5182624d4a4fbd2270ab5132626489f703ee0edc9908b690baa2944098958694a316642f58865237a48845b149f793ee29f452885d50b321d9c2f5886710e24a143b98a79160b1d5498249f7960a17542cc96ad0bd521761f8885c899313245424973876a4e52264c4c912e628842ea8a210b3227dcb03d4930bd525ceb5784c9ad4a289c2648b6892df16840bc877700c619ac14c485d83f6581a264d18b10ce4b2c43888651082218c8f681530b4254acb4e8179026204cc09c806312e225cc4b7897516c6069ca5d85a524fa0714962843101961d543b887730eca1d8c25789c903f64b840b59666895f01242ea80cd01f2133c26487a70c4e12bc42e56b1826206fa457c5a5115d5a96b528a84ad5f2da48c596ad90c647b4a158b0a960b53b458256ab90c647b4aec56a5ad4a289c5a08b690b4255e4b54c86725964c7c9a956a7a59a4622b52c1fb1682289c0a985a1139201ac0bc92cb10ce55e45b456a3829259acb50cd3103315a7e3ac964c932319d433b8990ad3b53442b5935cad3716a42849292a6e3069c1f5937126395a660bd832515155a5e25680d1038a50042745681ad023c1ab4ac32d064e2a2a794cf291e4d5a4e1ef932aad230f941928406a63b069c1f5931cad1f3c4c2fa90aaad1b0dcc1d9535d8bae4d72b45c76b08ce4752b44c145029a008aa55c5a90a12118424f84a7007a52aa35ec6bd0d76216ab43cf092d0b42642fa908ead0745342fa913aad0341fc2fa9088acff0fac0a995d9234a49e2b3ec5a10eed59ee26290a2a6f316849bc4f29a1de17d487c4ef79e523c9c1e48ef695bf291c56f80d1134559e67ce94f72069410e8799043079e4312b3bc76715ed314619d823d11660a841884c4b8b7a224a608cc1118961c246285675836206f281ed03d20b6435c1e79128a07b59d482883c7207959d61ec83c9219d59ce21685390b1559c62e8853729b14d1630786170d224d12b37c5d50bd14e862d3814327414f1e2c993c6a4bf497c31d95d0acdb59b485a8729217159b6399872d216559aeab685a727924adaa14c577285159a606e966784925962b32d10d223a13146ec4dbf9b7e15046aa544f8aea513ab31c15f00c159863078617103259829a5c5ad01224d2ca2b56618d264a423c4d5410452192c3c4516b886619ec8b5565f836212ec05a565d843208541d7565b8b9e06f2af1c1612bc6067a84bd08d212e150474e53498ae64d22b2cc46500c14aae04892ab2abd58ce1f5963292b718fc22a4959829225644ad9296acaf16b40cc819b012a0efab2ad06721c20f3c89f5653835e08641b8861f2385076e2c981daaca316b4ab68149092206623b8c7710ac21de2b27c6fb28b959362eb85930cea10cc9e3d3c70ef14c263b39309284d55deab692b72aee4f22b25c161011e59261dc819eac8f03ac8d4564591ca239c011564382be01fc0cc564182920702994c59d0bae10cc3ac93289ceb182473a563f8df646c2b1ed2d3037958ee1f0832707fd58e62d485090bf153462d0813b29a158de2b985f8a3b74b14b11875508621de48ed8478a667149499956358bae15124eec6770cea2772b19c3e914a958c60de86db26d954661a29518ac5f167443888390eee1de42b387550eb211e450f84312c052dc65b88bdea4070b3c901562d83ea4a6aac5c25b2b1552de3c994b6ac5716849a753e78b424f9a927c1e7249d58a62d09458a7df16849f747d58b221f52aedc6ad2bb556d608995b4ac4f0abcac451f58c7a47d2aa9c0392aa553de15594f6943b11d450e53618b424d829efc5a127bd2f9e3248be6aaab195caaa557f897655faaa1c03b2a85087e105821e910300c44405625a3da4ddab11c5a30aa958860fc9596aa9b16acaa6532f8b4a4cba06dc1e701b5587e3f281c8aa4713f427d84692a4558760d681e50375586e2f4886911321c4ab0cc6990a663d52930c53724c1585e29b84f58ba202bc27a561583fa475ab09c055090e11b2b08c4ad27b9583e79483fd1e0d58368798dcd098a43b2a81c1e7035a540a469c1fb038223ac0088021029e234c488c7972a79234e21581fb002223ac010861f06e606f40d19539261e10bc30689112bfa136c3728519245623dcb068787084a1084469835b07ce57b49bb859b25ad583630f80212c170dcc5ec4911885607ec0e0801111d600840a781bd034604c4a9c930f0c36183448886e706aa57cc20e878707ce4aec47b858d0b4a237c9bb81530fc24b2c0b980632c13048408b80e50a5124460fd81c1002223ac0989539261e10bc216860d12220d5417195f7083a0c14181924709fe047408b80930a512446008861b003e1834153922b2c160d6c20e94f507ce2344b048910ac171834008922b0c36007c153861f0042) (ReplayFast.packedGroup 6 0x70c08f90c510ba053448796f5044e5bbc573490f91a607ec0a2814d2dae4ad448790f7210e431c88d82c71589243e0a692d117ca243ab7bc1fb1a695bd60fd81bd2bee173caf7878eaddf1afc8799083057e3eda487d2e1042e53d448750c591a607ec0a690c50f0e2174b7592b5220a43dc86384112dde492492f56efa10e5bbcb3a95192d125bc6109821705b95bbe87b81bd1bae54640d882c5121e5a2292fc3751f71431638184252be610841ad925f2a820bac88b8fbb208e43e433b82b31515133e38190c48997132c2d984ce971b2e341fd81c3023e239cb7183b52ddb53b458456af95ce2aec35f83e32d5d3e56b758f9515cd5bae1f78b08adcb47940df56e3944a054c2d089c5290a2aeaab8c2410c453aee189961706213ade1ad80dd047e0c525c6c3fb0386047c25f88e703822e34b778ebb0eba3adc9f0870308360b9c921927d218b14cc34c95709d6f0fec0e1811f04522b9c35f8eb69d771d6c3c390f91d7606fc8f296ea971b12fc47381c107f6070c08f96ed218a0d3c0df82e70b9e0884111878d082627dc0df81af236e068cb7294c72de65b8cb788b8cade753b44fa56f18b42054c3b988a1115647b493881c502f203f407c8db0adcb084c1d496e5048649f421592189d6f3adc87983811f6d4316b7683fb0386047c57386bf037e173c0d7878f236e3adc879837721895bb647383fb0386047c0df85cf035e5bb43c396efa422444ab76c78b236e3aec87c96eb86ee4322b74cebb21f20e047dd56e7a0f20ddc83656e383465b9ca6396e2adcf084c0d881a32dca49f421591c31166090c04083af2cb21d8406581ccadcb1c0c29984512ae2155413885750aee0ebab71c5a10ee65adeb1288a085370a6c148865d2345522e3c396b729155b860348c9eadbf01a433b93eeadbb19dc38956db8cee2a8a9dcc48f27715b6627885d0adaf57dcb3a82132a32008ab6ac3751fd95b4ea8c92e0a2271c0c25f853322255b4601f814ead9f0d5c21256cd867a5ae2b65c23f05295b2606884e8ad8f013c04b56c5943e10cc50656c3847e0a62b60c23d02cb0ea41d8816506e55afe12483b0a8d7054ca4041cd8b42054c3b9946b03995af62b885d0ad7708f418856b78c8619142ad56b5867a1072b57c3232125581e0d39332aa63119425355018b4a54c208fd4ed023d46960ac942b234a54aa959c6472455047e08f92b32a0227e4264811f2c0e4acab1fc6e90631581ea8094a1076a04c43ca898312fa4be450f814d0696581c4f489f3044e544e1f18321043a3e4aa80c5990262462c43392cb26a548ce9198022a567289408f92b309914f1e3be9512a56754041a592b30f2a0f9c20f8b09149a27141da93c7029a2b9cb03c6db29461e44af7c64b248d4ace09892b2aa270dcc61652b382a6168495995d8aa03260c58454698f2a544a08fc11f150253b4a3449f7a42227daa5fd05720720afc7c654b5a59658aaa4ec46909fd522e90884510ab551a608f84c91612260c4e28795278e2b9c36d93e1a50e1e329e3c3e31e8a43e41da841515760c8484c533388b25a5a526d69d16c1292e33d85d708664f1a4ead64709fa20560788022823f132425f85d50b32047c1c687672666205452589d111ca17ac4ea886710e21dcc3aa93e0949716642ea94690ee6076c3aa8a4c902b292c0aa8767071a166425f952f10ce21c49b18755102a4f862ad92270f2a1e2ca808c2c949705543b3838d0b3220549088755149520562cc85d52a8e1e5440a90f8a667047c2cc928d8baa581a257c767095d293690889d494971754a45413997b61cf208fc13913b204e4264811f11ce16642ea8a670bd6219c43892cb14961dcc3aa87952511292e2cc856b25e6263209cc4c9023e04e44fc8983141a1e54b5d85d50b3217ac433883910e216641f8897d0f2a4b64a4f89e891cb16642ea96ae8273239c26481392316219c965886323da054c08f85990baa05e4472855300d60d2c4cc83b50f2a5274aec48e5936a462c43392cb02a658ac55483b5294104e608f88e72316218c8f681530baa4e24aec8b8d00d62be208fc11f13b2047c09c88e513070d840fd94b491cb239490887550b3217544c6918b10ce21c43b987710ad619aca4493892d6a28ea473c1fb03812396b4e8a7a82732394473813913060d840fd928d297626fc97083c301ba4cca09cc5990baa462c9fe886310ca219c5268845108221c496585a5242249f43aa84310ee61dc42b585670cd605e403194bf27c2292a08fc13906c207ec08f94b58f2a57ba08fc1390a4a27e40fd83610b3206ec0d1811ea51b551c4dfc1fb261d04e609c963f0b4a484493e8755085610c421f89bf0eb61e542cc85d512fa236c2f5886310ce47b4422887106962f6c3b987710ad6159c33588b10e82142c50b49bf8eaa16642ea81532316218c432886723da21144208871259605e43b9877100c6159c33594bf0f2a5adc4df84ad251a131c1a594b4ad6f054cb15940329420ed4559563fad6e25f42ea85990bd6219c438886323da287c0d381db0ad6159cb4b81c5142e032c285963ead6f462c43392cb10c647b409c815326ba5ada95ec0630cd625ca257c5990ee504e695e89f9242249f421881530eaa17542cc85eb10ce4b2c43888651082218c8f681a7038a2694491892727f605e43b987710266)) (q (ReplayFast.packedGroup 6 0x2a8c1c4809f18565604a6a4c2b8e061a64a6a93c713692a8e38181ff24b616a43cb911b06861a647b286750cee5a745514b55808650d22b6c3492c2a1684694870303fe12fc3cb911b234a108c61583890d3215b491990e5155115b63818699167a054c33a8c4f0cea168455a8b5500de15b41f894cca46719d49ab51a5889e01040e04d2983fe12fc69491a524b61e5c2d491612466286c504834328f548ce3cb81ff0bfa1cc469a51a59a5207fc92d87970b520d0c1a4809f097e45848d24d2983fe48cc976925b0f2e446c2d48389097e458404f89e912fa5b14506806d1a514bb625f92ed2c2a286c5048797223645841c4947b93ca1a648b5523383fe12fc88d83892466496c3cb85a9013e45841c491a5a34a306ca6a94fb28f626d4ac0c069194d53ee0a989c116aa581c59e54d593322aa40358ca6a8f710cc0378d28a78f19ec0378d36a4ab027c6535233a2360e2425f92ed2c2a1e5c8b091a58d322af45a0916b16c545867b5844ca23707fc3cb8424a1cb1d6409d94d528b1432630486110d25410e01f92469f63190caed4a4d949a289275dd08707063e42526c17714992f960349378978f127434c441f835e0dc21adc03f256505de5c68176839b0cbc8404177839a1d540bb835b082a106c3c585cf0efa107c562c1bf099f04ac1b9435b87f6070c08f817703f607343aa84bf06b61e443c784190826173c3be81bf026205340a28ac506e60ea411e84cf05ce581435f8ae686b705dc0e6875506b610643c585cf0efa06fc098814d028a2b141b98c2d076a49221adc177039a1d5425f8be502622b141f8835a883f43e41bc90c886b704c456281b7029a107c3c1835b0dc22f1c92382d91d752f1e16e8131158a06dc0a2814d12d214dc1508fb1178e0ea42e882ff060210bca4a4fb1828a05341b9861f0e9e5a2445996be86b70534959835a97cb07343aa84bf02ee07ec90889f707f6070c08f8703097e14cc4488eb282ef05dc0e6875507f6070c08f8be50f22105c79786bf067a2b9a5f2c177039a1d540e08131029a05145628be5082e0ed43c59249278d2f960bb833d02ee07040a68ae725662f9420882eb1f76411c15990f897cb07343aa83fb0386047c38184bf038205140a692b317ca3adc1b9896907520924970417782ee07343aa8f6282ef07040988177158b5bcc8d28b0882ef07343aa81c1029a05dc1da9249158a10341ca8c2c958b07343aa8ac512d20fec0e1811f038205140a68177076a49245f28fb1218a59d4b4488b30492410c1d950c58ed61da48ce50438e0612fc1cd81bd0b86457455296189f633ec40e04f63acb61e3a562c177158a25a4a8d896b25c254641e14ac5aa3605dc0e6875507f6070c08f84bf076a43141da951b0d7249244738131028a2b14b1e82dd081a085c5f292e10492037418c81170dd2018c03d8aa50e1a22749388f9514492f9630f960a958b239c0a283b52a3649243818eb706e657b430e92e100260fc412480dd06320c4435382a68c3b183c30e86e682ef2b1420e83e7097e0fec0e1811f038204c40a6967512d22f947b184cf07e225acb4496f3034e05da267d247265e133a7b1cbe512d207040a69675026210741f39249037a068cb5c896b2d125bcc0bbc23f298e16840bb82990cd65adc3bb417782a6018c0bb96250fa12f960e6875503825ae495a8bd8958b12fc0e687552a36234c20e83fb0386047c3818ac5037a17342e7878f0dc22f9416e82132da6491a5f2d51b042e4b8406e8305022e047402a807b2b0214a2562d51b11a62b14109822724564b8403c86412d852b1625f81cd0eaa1094a8d8f6311a60fec0e1811f10ba4ad44b492e100262f9457386bf158a1e3c82190b78efe0a9a7b1d48b1eee1e3a0e6c1cd171b07fc488434f892234c422841cd87f6070c08f81cd2dda0d3c1da96e2869f2e340e696ed029a0fec0e1811f1ec60d3c890841b1e650d3e91c875d069e495486490f906ea3eea1a7c41b0f0e3cbc35f8ae7069e5b8a7cac5a102a605da7b1d47b07e23d8c0e68b8d028a05341fd81c3023e107485b8f9505c542de57386bf21ca42dc19489c4a1cb4b443c0835a9ec751ec5c684bf07f6070c08f8f630dc205343c190e505b2491c1f8911aa2bb1194930511b883a06dc75dc23d1d76160c2c083b0a1cb2e3425f83fb0386047c0e68f6307e205140a682dd1f2b085c15096e3047a0ea41b9861f0e9e48ca7b1d47b028a1c0c75b8373029a4acc3c1878706b62f6275bc60b29f50d6e29b81b715ce53d45c892010ba107361a4835b03f62e340a683fb0386047c38184bf1ec65bac95a94c707863adc7ca81bd2bee068c14181170196073440d89f49f2b3e54206879125a22b9c35f90e52daa45327cad6eb1f2a4b441429161213e1c2c8ae4eb787865bac0fd8eb72a3225acb7892e09d6f07ec959911b185a1d74373861d0c361a9c3568eb725c1446e206878721b644ac1ba8fd29ec70d6c5c6814d07f6070c08f83b51ec64316b7a96ae9ec70ed40fd8145029a492486281bd05ba085c1f884230f0e3d8c30f91e517b13d8e97080dd022e525403d9555154a3d8a862c3b503f63ec65738ac5829a49240de94f50362243e35682a686b72e340a683fb0386047c25f90c52dee2174b7592b5121e0d6c1aa8411044e3ec487583752181243e5c684bf07f6) (q (ReplayFast.packedGroup 6 0x7e48eb94bd0b5617e40b096510d7a2ad44e08b6306564d5a35ec1772bda1af440d967726522c4a40dc3ff21ca07e4b1c91d702ee57b435e8af7135e2c94068881a8d7b57b41ff90e50b5607e42fc81770eb22c3c4d785232c96149c589969f0d792c3e3ac81772bda164c1ff90e50b5607e42fc8b0f166e593458994bd153e516445191bd263e539a587c5210a1e2c4c59284331a4a34a4afd4a4b87fe43943c996208d7b2c3c5258a9a89031aec35e8480abf7164c2eb8542a1cb43941ff84b921ca2d84af6c759290939166e08cef01f239129cbc76b272d560e29d87690b155606698819ca9f7169c0a4966b1a62533aa74c6450899533e0b083b903394d2e0fa814926954ade2d681f5029252ecb21956d08564adaa1dc161012a0ee48e25435877250ea95bd1c32c5945760fa81c08973169c95b875529090ffe0bb915d07fe12e4a1a847d290a1d6450f5485834e0fac1ef94850ac64a0225cc47d286a12e41f581a707be46849408821142e15a44229333895a5b2225cc47d286a4ccc25c51af8dfe4dba25cc3eb034e168c29b83df234253b4940882113f2236c46f8a0d02a247b4997937d03921da406584b9235d4cce23e9333286952161f581a707be4684940927710494ccea4283eb234220849998a16a90b5214513867529170cc49b854858f26143c9fa54718eaa1dc21ffc17722ba0ffca384fb98f4a1ef21ffc47d1f7225f4b0a847d141a11f4a42948b08fa0ffa8edc87715150ffea4285a30cea16740fe8a1711b6237c1f583df08b258bc8ed8825029a0ffc19696d313d152ae11e82949f7311f44be847d290a58545068fb929175a7c50f5485a73e289aa38c17722ba50d623e8a04a637069c1f5931b0391508e2d485090bed501e33b8770a7d31ad425e5333908a349293bc87127f13ee60fe94349a4b12b4a3843998732162a4eac5a3258912e625c968b0c45226e2168d248ef30f9ca6746f38f2654122a2c5d70cea15143ea91bd0ace228c97546b7a6de3ee2288c8a125d511f6b49847c8903223c379447d834e054c2d085df08fa26bcb4e94ed165a2bdc29b85a30a222cdc2408b13265e52eca038b252c72142444d86b7078a2a7c923910f1f6652140348693070e499c3b58eb31972554a35bc1532d3a2cb4a768af7034e26bc2d18511166e1204589932f280e2c9444d850927ea58e44a0893f0b42177c25f877924ee1adc4ea813107ce53143f095d8a4ef2b2c05e83e31bbd2756997868726de52ec29b86b7028a06dc4ea86fd2c2e1a34628876926f91ade997868726de52ec908948b0eb61a3425c86fd05461ada8d9c28b0789226e2d0866b0cee2a7c3bcd4bb0a6e250449f81a702a61184b4d8063010205e48e187d123da071406591b324ee226c37f9689295622cc311836b025d14469a08793162617dc999850f1649139e3dd87b088fb054c2d0961503fa4e7c59b94230b4647cc2888b25162653b425684590cea11f457b8779153e1f8442393e92bb2139c06583e70dd208f41a28318a8472c4cb4f8b2c8ef321c441c8779284611e2a6ac1fd0381533e412840493ab11844ea537fa3de04029bcd37926fe1f5aa3dc8590fbd513e41e847e89031204a2784310eaa580aa27c5a100d619d40bc92730ee150d628891f2a78f0aac7e553b1865a4d5e33b9370a68b21b402587f2a5b717340df52338eba4b120bac7670b422084412881710e24b2c1c8936306fe05d28d8c50d236145768729113ad262892872c17716653ee63c6878b0eb64672752c1b10ba134a6424885098570fac50049e395324cac4f14b01916645724acd0f707023ee2134cea51f5e42fc1bd8eb082ef05dcaa682689153183430a8692914f185430f876d2ce51a4630686150d210eb606c9296853706c42e481612cba59cc65c929684d305dc694814904d204c4580426984d205dc0fb83b725b509a60bb8269076e34a40988149160109a60bb8c4f1a5209a41d6829b08220fec3ca84c903ee2aecb7588a712d622a403f967512b122a60a384bf2382057cb3092e0914f0fec26486770d3243fa1d6c343053509a614d8411063a05dc6948141189e0fec3ca84c903ee0584526823106860eb48e08063157619dc13487fd115253a43b843ad8282058452681f7114e0eb42ba819f00a6560cadf48a78282058452681f706e6187c1249356853705dc872879507f61324694829b1856531c453911300fe07dcb3a93b0a2272a9434c9344914f23ac03b88a7003a4ec24acc131246625642c985d70a8e46f445194591575439614d817703ee34a41fd8795099212fc61581bd036243948e08aa50d3258248895345897e444e299910e853734a40bb81f71856531c0de81b1053601f49d8429b82ee34a461581f7037a06c487291c105354396a63815f27610a6e0bb81f7037a34a40a38c4f07f61e542649345053625ac8e1951929d2444a14dd345037a1e1c14d95fb0c96470c3af823f21c94ec6098923312b2164ca674c2b985605da9abc21925db59d494b52338eb22562872c61323bd34a6ac38176989f07dcb204c2b83ee5ae2580d4c729a62d82415c82b028208f4526c3b107521da41b9482b82c2513c9d8456d81222c020bbc177149a34a42b6879703fe496c2d48703185627744154c2b87120d0c88d4aa380da349a2b6cd2903fe15b492d87970b52) (ReplayFast.packedGroup 6 0x179448d831f125e2d1e4728b2c925f1664238831f125e2d745778767246a2d1a5aec92f08e2166418f85d50bd6219c4389677168f4c0c982492f88e2169c2f2891b08de59ca48dc31f16ba0c7c75a891b125e2d1c5779309162d2d1e2ea891b125e0c7c2cc85eb10ce21c4b3b81db165924be48d8471012216b40b0819902620c7c97c8b2c923711c418f891b125e4ada48dc31f1f2a11c42ea85990bd6219c43892b7260a2d1c48d4f9588e252f49a54eb5863e2c4a510c5990ba61d6498994069147169c0a4934c88e33ad418f8a2126e2281418f85dd02a616849e696150a3a47cc5898675165a1d6409d877108e2228445188ab0ace21148de92710a8e15247ca85b30862018c9608119277a2c929e6c31f279a2cca9b8c31f140a0c7c9b8847d163d288675a831f144228142d0831f166e0d7c28f8121023a018c06595e3834e469a510c31f14424dc45025467963e5a745964a21863e28829e6c5a102a617bc431886723da4b2c9a981790262018c0dc81a327994ec611e8290a71f191422a535189922c6a75ad3b1063e4d442f2961502ee2c7c28e91f3153e1c0c34c8677140a0f145968b13027601bc75a938f1a054d461e287032d7d28862f28a212cb93ede1f78af6965f0c7c5978a9916ba147c36c92f526a213849008acb248608746bf8fb7057a3dfa9d8c31f2762288459b53b1878a0c7c5028f350f365b8c9b8c31f16ba166458f96a92315444eb0a91129de30adc77c4b5d82ee2c625a5cee704a63bc25a3c7552729292e922823692c7018c14c44b98cae477a18fd3b114960c7c25c89630cea1674a33496382ee258cac28b4692c705dc4b289631696516caf68b5c968f52143aa8759260a2d1a889c51d037a1734a224f4d89be2f9e0208be68487090c0304f478f363d1255bd18b02ed292e18f84b90b3a5a4c1f58a270cea069c5254aa585320a44345922a863f0c7c55284b903862adc1fc83eb011e326423781c10292051c7a684771e8e3d2428f844e9e9b3d347a587332c6d2ade552831f286a0ee4047835f028e050411e95e305320a448db868b2c6248aa555d4eb26a616dcb534aa59442444c18f83eb07be069c200932b114a236c46f96d50ba64bd4b058a1f2a3212dcb44488f8aaa4f24962431fa6e20c7c44784b90b3a11bc5558aa52b0a05dc5584aa5956e2a94a33c1a707d6292a9d8caab09714dc618f84b914422aec555d6c32af11f760bb8aaa863f12e4237831f0d32223c25c867b1eca1e6c2f2958502ee4ec45a8431f863e12e40e183f907d619ec7a68f4b0e663d2218fc4b90cf6223c1f587dd26e2288418e831f2dde2b9a3eec67b0b3a5b6c3ee946708095b6e0b0846f063a0c7cb6d4a4b87be46849408a4b10495b6eb6d96ef2bda2b8ab77c1c12c621b6c17381472bdd27764ee8866ad5700fc11349e5837a070437285cd028e1e3c5f384de93bb21c4872488f8972223cb4996ab08de28844f289dd0d3217940bb89df0a3a3d52b55c4b908de223c51086990cf60f14796488f897211bc447879b0d323d9433a867b1579223e25c9693078a27a479a867b1e5a1ccc79546c38d8621cc44751d787d65aaa4f1d4ed15f112e625c89e323ae56142f2817716755afe3cd8f34ac1316b40a596089dbf087476f53098b261d649845351837a1b94a2644b993c612e49a8879b07be3d129a8c3eb034e02449a880cb2d7d519e41385b728cd12e64f184b9290a1d6459e56db8b4e0524abb8c2b8372173497a4a218f26149c2fe49e3ad26278c8eb8a0c94330a2c2534a0784b256c24f1d69f140e05dcb498c2b141e0f7cb6b89e314325b6c51096e3ac5e4bd2b6dc32d0cee4dd250cc7550eb24b0c50c56d781260d1430256d58b32209c95c85eb0baa284ab69d68924215a7e2cc969ead8721bc4148510ad7f07248f688210a215ae61219658ad6f032c8da56af80f659a60b59668ad470b9cb4ac03f2bdd281e50396952d3f1444b4cc827257217ba503d693140d5a562cc85a1140d5a2e1cb831888f7116423d567382c25a8ab30c059049d59760bb8b1aaca7098c77356518cea19ec54d5637811e58dab26c34d024158de1af8120ac5f17340de562daa2a045ab12d24309bd469e0a991a70389490602d9240a88b511426d561f8a3a47ca8f7d1ef02054dfe9bf81c8ac33147c270560b8a3e582a222c4450ab5585e09894c4932b20a4201417b82f65a64b4a8994ac170d7c0dc94c9024101162238044ac131104022cd3126160112b03c7e5038d581633d8770a91710ecab6545bac5a169c0a4956d036206bc22380232622516aa37c5790ba1509e3d295a4a6eb4dd43b853f98a0658dc9e2535786620344b0f53358a0617e293bc28f1ea92c06a5d8b012d1143963ac87709a534cd44564b0f8ac64fe2525c56b28dd206e78c8ca704be3b9a35ec56324ed14461f591a087ff0cac202417787fe43940fc96410a221af40bb8b2c8a231af41ff90e503f2292c40d8b0f2c8253345b18b03284e205c2888b3c961f0ffc87281f90b56206c587956d029252ec21581bb2c86594c8e18213109d2c3e35e881b29da2c0a40dc3ff21ca07e425f85ab02c2206cb518a4b0d7a2c3cb258b63167a19d46944b0f87fe43940fc84bf0b56058440d96a314961af45b18b0f156a0cb49b84d29a9162702587c6752db5206e52590e507fe))))) (q (q (q (ReplayFast.packedGroup 6 0x48440a28a4d116603ac6284a97aa3e48e496144b9952e054c8c68867259658ac4388863108a47b429b85990bca12e4528817926a6018c0988a990ee61dc43b085670cd6500c4b98909120e2aa455994bb0b4a4df40b59218953304c43aa8387070a48444fb85331f8112e60a9918d10ce4b2cb15886307e247b42cc8a5102f24d4c03181312a3e2aa40d383b5038a032c1a1823d12e612e418c4a97952e26645288677136a169454c89bd156e219c43894c526e658a254cc5992a3e4b0c098875526a649cca0343abaa3e4b0c09883aa952f0ed40a9859914a226d454b89bd0baa2adc9c4886700c621c49658343047a25cc9a982910cd604c4a3889f6952f547c96181312472471c5554a518b3219d42f788672c2e4aba50cca1903f629440a9918d10ce4b2cb1588710b324ff455a8771257a05e250cc1fb14a2463443392cb10c647b49fe81532c56166450c81a70832106c0e2817926a603f41c2907894a34ff44e0481581d6205250cc789156927962cc85ef10d2226418e841b06861e444f486b92db9258e372893da6da06fa49dc5cd09bd24e6a158b02926f161403049338b324d4a424c06b27b11ff637182e70c9a137a3f0c4b30a0251723c4c3f128f9115e25986e50f1a1e4426e850112650d7606881530b3224bc0e28b510fc247b41ae92cb10c611648ca8b4116c62944a8f435d8fc647b442488632a6613a2133c2670b960d740658457142e237c46d834b0df613fc233936f0daa1576a54873a88af069c2cc81530f1250ac9bb83e708ae1754a4487fd293e2acc9f1855d15511ff657f93e30aba2be222bcb4515fa4f8c37d949f167613fc558806b0cf6115c9a3962a8f1316643f091ed2596218c2f585d5168a4f8c9798b3a86bb099c2e581a70b320d745098a170baa17ac431886723da20e4a1581c5039227e42b483e72c9e527c50689e900da19ec23f435d8b32054c0e287e123da4b2c431962b0bd646542ea8b49168a2ac48d3806300d6540459d42678f1a1b3436d929f034e1e24065835d285624dc1338a1706961bec1f885e1062e480415384ff036251ba133c78d0d9a1b6c94f859902a64ddc1f3949f04ce17542f5948910ce2acc965834b0df60c5c153935303625ac2133cb4515ba2ac41a586fb00d258ac19083190fae08c43fe821d04cd24de57e8aff13f217542f0815326ee0d2c37d948907ce2a3c99383170712480415385371d490d763c686cd0daa1e2c94f85990fc247b496588630bd646542ea8b491426254c4a8875b02a6188cb1594ed15620d740bc47898f1a1b6c0d38937285607140e4815307ce27e44f9949f06961e24a8989e8926f1e3436686d50f164a7c0d385990fc247b496588630bd646542ea8b491426254c4a8875b02a6188cb1594ed1562469c1aecafd06ba0ed4342824512c5228e2cc81a7125e0344509895312a2054c0e287e10fc647b445192cb1092218c374962b0bd6465455885b3169213a49ee845716761a3c99794ed26de4fac57e49358b96137428b89338b9e172c7a681be8b731d842cc81a7125e0344509895312a2054c0e291ed0b72218c59d919516924cbc9b794ed0ed62bf2498c599034e24bc068929f0f1a1e2c509895312a21b6c36a86cd02a607143f087e323da4b2c42488632c5617ac8ca8ab10b662d241ae93dd0eb62cec31194bb29da469c57e8063076a0914552492f8baa17ac43191ed108a24b625680d12859246e21d84da91471f8c8f6884910c654d2263c5d50d721b3445184ad0bd6219443388412596131ca09935291fb1e343c586d50ebd23ee96d84da914724c449986228bd316642ea85eb10ce21c43bb867713d111c623888a3063e17a41d6808300ee023c47d958511fa062c54c867b08de27945978acb044e1c0c10e86991f6923f6ac2893912764c5247dc91b08e2228c03b8083075a17a418f88fb11fa023c098892f2ca211bc34c818b00ee020c4f28acb127a5acc94b84b7288a044c97c8a970646420247ec46f0a3e1b6497a94b109c212dc229860f252d23ee48d84711146023c03b8083075a17a418f8c2b2ca211bc34c89e503722b2c11388fb238624dc58b88fc91f72bbc47d48a3863e11c42f4958516660704098891b114611c418f8147028224f497c89350c09228e23888a3063e11c41d6892d15e628640a381c0962f1d648ca92832c092bce54d92ff152d27960de85cf13c9286618f83ad125a594450c811708de1a6419f8acb044e3b7a577c60f0c4224d43af8759043a3fa250cc31f125a11c40e08131028224bca8a893da5f224da496c5e90a3e5932495cd2b1fb6095480e4605868a58b21d6c4710bd2561418f892b075a18145799309164d18161d685e91d6a14642388ffb012224b4495831f0c0a046449e8131028e5b5c04883bf125e4c6406c9428927b16b40489457269a4d2450c43ad9d6a11c42f49585063e24f449c83ac927b11c475a80910b5a05840cc8131297a17a4496892b063e24bc1d6c0910b5a05840cc85191ff60464b3483ac925f24d447d8a21127924b675a84710bd202441a68604925711c42f4948b08e217a418f892d1256516a2f4c31f163e17a40bb491bac8211c2455c4670b1517a618f892f0bd22d745779433162d17a649785e5123611c418f8b5d162e1d642f4960515264beca1a45e98ba622ac95c85e896bb) (ReplayFast.packedGroup 6 0x85460751af8b3a4b628d3c5a127f54566a8d92e0a243164ca0f4fe98b2a4ed20e2c46709fd04ce2f28133038a218c8ca8a1d0bdd0716099808d23da44847f496b7038944862f294e1168617bc43392cb14522d940a992e6826702340998863231a28a2099c08d23da44840998fe99fd22d6a890c08d1686165c514815301993fa606881c5834e07140a98a288b6745648ab870522a9157e0688fe90bde16dc2d9855f03925004b64510d905210124cac99510dd3fee36e84de9fd317b40e588629f2b1b7428b84dc9e9b1bfc27f4edf85c6492416e4eb588ce591a69cc2c91b0134ae0108011029d314609596d098574b3c8c64c1384820a625dfd2cd02e52d1e968835b0f1d1116772844524552cbe6a580ff1c812c5e320827125c916ee3e892cb23da219c2dd47e1a36a0bec3f046bb896652722ddd1890b6e4dda0e5c84523da03440e581c90ad216ea263c15303950d7609892108273166435d408d86ba16640468139098e22c6a4287550eb24c145a44139811a0d742cc8139098f1754b6185ea82735a4c509408d86ba02342cc85e5027207d426385ad165e2c7c2ea85eb162e218c432886723da21148de8871165a1d64a7395fb026210c4a1d8a9f0ee219dc3358773161e4d442b38c1311612cbe26385ad0b3214dc9828755163e17542f58b1710c6219c0b091ed108a21c43b98b0f0ec2159c9be88b1935e22c459244c7965e131c58f4b2f8b324c143aa8b1f0baa17ac58b886729f621c454f87710cf62c4a263cb47162504e61ae808d0b3217940e18209165e2c7c2ea85eb10c621944338845108221c49658a0502a6519c49981390b4a04c40bc93510aaa4b1403184310eaa532c3b885670cd64e4c9db8b24827314942cc85d50bd6250449f8867259621c40a9946712664cbc2d2813102f24b1403187550eb61dc43359393094e118c263834d02712cbe0e185e5011a08241ae8599165e2c7c58985d50bd6069c4318a0523da21140a994670aa64ddc0e28a9f14a20f9c0659351069a08f418c86e90df651245924b5da21a11dc88b4b598cbe1db258bc599162e17aa555c68915552cbe58f8a0523162c5e43191ed28562bda579c433275d2bbe2d6929103392ade07c8d2295571a0c3114a9987da101250cc6e505c9279615c903893c7054c98e493b830a0a62491d6c323291e9e2cc91d70bdd0d76b4f859906ba17ba1d5c6750e190d7649187a710ce21c443291bd075602342cc85e513ca2cb43ac835d29c6581449d8a9e9393137c27084b30a6124ee0988431037e06bc49d86d90dbe1e6c4f191b70ebe1da44e449e5811a24fc49187a710ce21c41d593050b4e55b40a484470eaa10acb028a9f127248624f1c771224211dc0c88d38939305841dc8bbe92e7183430f875e927301f4a674923811a0eac3d3892310ce21c443291bd0b322c4c59685d30eb2151c1ae8431026250ec49c86d9267d24e659b9459153d24c636c851709b1249e29d875e924755b421d8b128f4f070c2f2808d0412219c965887110c647b42cc8a0527fa054c596935302f204c4031951f16264d6c52881a7153e2cdc0e2835f0a3e1e9a48dc07f2389228e25984fa8f4f032c08d476f8dca1e3a388c75927290eaea7683aa8d77174c91045e989c213742a894208b7316642f744cd82a654aa1d5d69f075512e649d81be8757023457b435d8ba6150a133c4b328de13fa09ec23f2cc5047e347849e811b07dc046811f027a1e5413389310b72228a09ec13d0119047e2f281f707f6070c0468703023e07ec4de813d8f2a1b6494f89350f2102360fb808d144e054c2f281f707f6070c046811f03f616644e48b5127fa2d8c0668b412586547c099875502622d64b5685b706b904ce25985011235033603592e2811b04cc2cc85ef10c647b40fb808d285627e2046c599075617bc434889910ce20e443191ed026607dc0d383f1011a283433a80cd0ad6159c0e2847f019601b407e89e90e2208f41a1963e819b49ec506408d83ee04cc1d585990bde218c8f6808d0a6e069c46d88df108a52ec2d2932f019a1d842b58567038a22c40658a170bc211849be816b1166470c25d91a9235e1742066c5990bde219c438930303ee04cc1d58599011a4cbc1f881a72586284c49789e5142e17a41da9211028a4b0ca5d88db11be08f454c83a913e648ac1b9832907c63adcaba408d87e216642f78867107221c450f8759280e27a41c4823d0686023450686750ede1d842b3816508fe184c03191de811b0fc42cc85ef10ce21c450f8759280e27a41c4823d07520d0c97c813d026e174c43291bd0a86218c8f681a7071a237446d88d911be211404687610ad6159c3b28165038a22c43be874b0196033c0668a170f1e0c443d391b51d6e1fbc3fc8f670552087c9118f6c811b4be409887590b3217bc43388710ede19ac4b9808d010248621d5c1fb03ee25f4099c1fb0b3212e449c83ab231a219c96593530266463443392cb0b324d4c098815302f2019c032887110722aac432884110c647b429f89e30b4a4844a8f92e90eaa2bf449189270ee61dc42ea81a70eca1d8c33881c5019a03e49dd86bb09990eae0a994db14a226d42d283ab02a626944de92e910ce2ada49cc4b9231a218c8f693fd127112e60fd84b914312aae0358849283a05ca552c09f0d3221da54cc23d2976)) (q (ReplayFast.packedGroup 6 0xae479e51e7a3ce3c0415c8f3ea3cf0b4415e8ef89677479c59d51f98c8e46144fb51e7a3ce0b141578ef8a3cf35a41568d6296773bcc6b282b91e110266237809892a3035c5a948b182a6168433a806b26f24bca06bc3df01ad133631991f923cd035e06b8a71265622c4509443f84924af20bac15502e9035e06b8a13255e26f42d083fb099a07ac5a7843f0bdd13360ee80d707f60f04255c3df1e4d035e06b8b4f274a0f9c0f281ad25360f7c9528b4881af0fec4a98951254e035a21fc867259620e443893fd169210fc59d806b25e6503c587443f8b4a14dc437882910ce4b2c4388b1f0bca16844a98951095604c4266952b1e46469c538815115fa1d54b4885e3272e4aec56e843f26de5682255c86710e2218c8f68b1f242249f43aa864926c616c457e87610ace12ac9588a708957169429b8863108a254c4a885e3035a05a41fb939726fa078c5a280cb09d212ac9ff55ed82aa4ba2accc5772b3150a61f581a72851459e697847722cd57aeb35844ea8cb07e4a3253eda7da06e2a08d411238d54163ca9504aba74f3c2c55359a1024d6478855bf8292169c0ce559981c2474aac2c1e5035a4a6a953c1e502ba474c0ee80e701da4a5cb2b40d783ca51942d580d70bf605748e9852d01de03a494b92a6989b1c1c3858c4ca54f06b49535411909a2114a24533da67a05c226dc50309b517f63cb85fca81f5044a075577811a11c2abac3df080d556e0ae954705ee4e92a75d61d02ba551c0a38141288150a609d94eaa5f750a40cf524f835a493c0dc52b7a5f64adcb35543d8dca50f2aa4d62f09bd122e2c5848b033d4f3610c821507513ae63158eb8a3e3195435093cc910b49148fe91f10c022212495d5491eea097449555498436098c495554783ca474a33ec2372b3219f2737ce6f1cc211dc63e4cd9a0be11dc66c4c63805a318aa9ac08d02ed099e2f08266a38302548e040ef82be03baa99d36b0bd5498e90086ad24c60a9a41dc67710754b0e29792c30a61547e01795138d3e029c063931da4520a7a54dc159263926ae29d8372864705749da432180a656fa0bdc17b15960c8454d8329131d0c861908323135553f66b280f91925483e90780c6a9f711dcac954f98cf226caa7bc0ab035a03d2a73c4c52b253df615e8f7ca9c7085410b831483b30764b6c4be58cee2f92a70c06b2cfd473e32c91cf0d313a1e89e91390e0a44ea4acc95929f253dc81649599f263f141588f8091233a1c44889589f470e0c7d154db86f22ee2a65cfaf06fa42faa5ec281243d13b622c80d109d9064e0c981810b1552a60c594a8847300ac11c8b87230152a601c8289020e5b1aa4fc633059e563aa3ec3f503d21072a39c33d084951c607984bca8df07ac97b546783d64a5293fc3df24fd51962d585f8a8b70bdc1878740a8b305a494153af87ee4ebaa2bc78d216e50b2a1dc15f00fe4702a19c1311e4550b68a68fcb056e415aa0fc51717cd50762cd96990801500e0be8127029d4a7e698888ea4af54bc94f8862a4a7583c79350d1a4a622127d5cf271cee0e147994efb85521b9a5dac57707463a425d9cbb51766162a762cead1e6e0f1c1ec8ef89d5b0f1c1e78efa9d4f1974748d257049e01742c54e859d0a4344753838306ea3ab2742ce851d223f241bf8fa49d230ddc1c28faa9d0b3a1474483791d213a9e8688ea706fa3b12868c38707020dec8684e1d9e32387407d8d76a8035524aad82d1057635ea9fdc7072b814faeb63804f274a03d29f1c18b032206ea9eec4990d314cbe016932f00e54f663fd8807279b08dc002829ea77b18fc34b53bb8b5217da979c59f25e5495607b806b24a94ede1fa94fca227147488981bd0382173402084daa227587c88952ffa37a4bfa9dac1e723a54ebe0b480f3271306b40f15371897e14fc21991a51935306e3c98c1a840b0814acb47d38fa6471a0cdc19b28ca065a9adc5a7256e07d497d9576a3cf0adc8f35351872a0db27d6c25504be3ff273fce7f06f63c92757d3511d5e3a4c1bb8fac9d5f0e041ba8eaea6a33f2c763837b21a54d2e68c8477226d4d1e23184a4a2ff1c24385917ea67f1314901532faba6087a993d243248e190425253198296545298ad24905c6089a989d0b10e1245ca984c5a702965a82981c74b06dd4bfe94e91c6a5f707d4a2d52f58092009c07c8072a5cf18ac4368435105e1fd292fc28921ef064404b4f9d9f3a0c0c16e4f9d807e492418182e29a733e7469c50c78ac615a423f4bb9a18e497c87b4bb7976e2ee42e852e58bc657aa970c1472b0d4b6601d822ca5af0984ac752cf80a609bc04e52cd9f223ed412d8f6c9f3b3e7496682bf0582378a966cf9d1b7a0b2caba4f9d859a0b3c1618db29a733e7469c8d7d05a255d269cc2c71a713e767ce8d8b058a3f1295ed27528e54abe0d681e703791f3e1a08bdb0e7504fe3e7813ea53f176c2ea94548acb5b1450944e58aca139442c529183fe4a52941c1eb232549ee0138627098a3ae623b84349d630b649594e879d623ae41c18e86a4e70cc499b85ec8393069c1f581c8826704cc0fb9271811a2ce2910c3eb246947d61f58b248abf04cc2af808d16b5157e04681f723ea48842af52358396157e431855ea443072c8fac3eb1671477e96b95d8a3af551c1e051c78b2258d28e2c5ad2c8546d638e91f4981f) (q (ReplayFast.packedGroup 6 0x7e470d80d111990c8e95887e30f96054c0d383eb00d60344276967f282a040c384896c863f0c7c4a4939f0f26146c191962111bd0c8e4ab832307ea11e4460941911d111e62f2847902ee22ea23cc45913de23da1fac459129e231c4f788f28647255c0f581dd28ce15dc8e980cb08b20c8c27484ad12a50c8e42392cb119a5974494431f929225ac4ac895712820fd44bc85972a5e218c42296110196219c432831f03ce4ed4191857702a205a40d692ff12c224a497488de863f11e418f88f688f354d447b43f592d625644ab85972a5e219c41c84bf08b225042158011003214ac561809b120a2b7c45e867b07ea11e40378433117255b44e04adfa6762422482c8c7120a01b49334ac3919a165ca978863108a51243748867107212b425f845908565b2447b834725ca2b0c3c1873d0cd60fd423c806b23062b66ab688de958742c439f83250db624624acc9411586186c00f89f1054e2504008860d29621b6448c83e115b21ce4915895895b324641f08011003e1834a2b822b068e186c00f82a712320f8482b909905624532561c0d7129d2b0604b84a094c71684af14a41a92617ba51fc15d114d28f6b1192d12c050eb604683ac93e310ac2178ffa823f10ac21685a90a42047a4f7c1a702a65a5a4f6c58f237d27ae79b8ead1e3d26860d3946a933710ac217902493033d1478183cf1e492456af8940092272ee47d194ca906f069c1c6883691630044010801f003222fc91a9644914348a4ae24857a3b211ea41bc96b12c239cc494451b8a3652c23d6c5a70aa91e2614392d88de33bc476846ef885655b223ec5c70b82162a1fac59726710d3611e836286931bbc30086f0862f18a423b803483431d2c98191b702ca00840d041f385aa3f9a0f8c69f2c4d078677f8d6e83bf03ec62a41b5a756491a070c3f5071a178c07081f103c20d240ef85c9036a15dc2c48e910c22198c153831683bf03840f8834906220c640da935e81c7144c1a680e282eb0f7ca0e40db82ea1eb423e931703e6077c3e8878915d2244c48a80db106e2b64994915915c120de0f9959925a91e260f987d103be2bb407092eb1142205c191950307ce466c4f9447d88fa05d43c481eb0f2e2b2c3c981df106e268c5768aeb274a5614198867507ce2b8c3ac83df26e920de56f81de8f1311f40ba81eb2a7a07bc3c447d18ece2bb23d6c47d159105d63d681ff148e1eb423e8acb03f207f40ba88570fa253b44d047d1959607e40fe817510ae17943e889ef13da1e4c56588370b4650a23e8c7d115d61e4c4f847d18fa22ba49a08ad28fa3056497994990fa1215e0fe81f913362c2c4f59341158201acb3f8ac682eb2b2c42b8ac915960fb44d18331153205d44f9485793420cc454d8ac68f5b11f43d68a4715da077c2f284710f2e5534a9e94ff10ae05644f9876726f63cd41c48a8a90af05dc56147ad88fa1eb44d18ac9148e16ac2fd954d1596077c5768aeb0ece0cc49758a6315311eb623e89f31346077c237859f00d622c45228a3d02aa4f7c9f787670f5a28fc3c98c1b177a2eec42b8a409163260445881de95bf1e4c458caed1592268c4f9949715d51e268eb8f3488fb4b7c576878915961794523817715ba27c43c98aeb08fa077c18f89a3066222c44f994650a062b7c98d447d8f12291c4f8879315d62b2c0fc81fd13e611f44d149f18bca05dc56e8acb2c4246b44f98ad513e207f4a7089a293e32b2cb1089f30bca05dc56e91ad15aa260418f8aeb1162268a3c4c7972a9a0fcc0ff83f113e6291c0ef898113e21e242118a8915161a641a4806f013e34da70eccb91a62025a4c0c1df08de070c3818793273e306c4c0806b24aa329c1a38e1d009e53dc9f647d380d61f4a4cfc3a10b1526062f28981254e53044cf509b8bea426aaa3c1fd08e1466e0aa919aa82f0cac20351218eb21d9c8904b87876e517a521ca432b61077e56a886b03be1794aa68add170e05dc57652a7933a05dc4d04b879232245c9538a468ef30574aa3447d8662278a0efcad513e611f443585a92d521794b0a8add1596268c1988919122e2bb40bb8a4703ba2b240aa969d15c64ba43bc81de94872e1cac8447dad52505c4358ad908fa4bdc521447d93de11f457456a995aa27c62d4925a93db27b40bb89f0a833034422c815328324bcab50d30b1dc928fe5218a450cea28fab4fcce11986094c65752fd9e364bf4793530f84024c3a75cc02d1d7159de80482611fe959ce2e481bcacd300e40a7565d82aa4bca3e9c13b0fa5349e2198d26acaf04ec09c5651aa821fdc3c8564d8262213a21fc3a3074a10fab21c0632cfd578e03495e2a55b0fa4956542993e62b8c2ca9428ac7f0e240ff953c90af116442b563781a61f1c3fc471b8d4e1c6c37356358ca219fc95e8878ac63217c37656298b4e4aeab0fc25d0ca611dc016863125ce21b435f959a8fff1ae46b14035806a1ffab0bc2a90d61583e154803b044d582e1549542a7d70bdc9f5467d8ca6013433e51e790621b026b1d1e71ad2358c15d8d709da33b4477082bb1db158162ef879a9de358141668ef0ac0b3c041598f3ea4d71cac93555fb8512062c1e24fe780763f9a9bec03d28e94d8e9b19379a6f23b441658ef8a6f30ae415a8ed8a6c70aa48f3835b03814cae13e9540a57b49144364f519ebe11dc7a84eff9dfe) (ReplayFast.packedGroup 6 0x7600f801c887318e421c483780c6318a077c1e501dd00d631a80348f9700ec967456382d6158a3d3d601000d02ce05993e88a0b1414003459d8b3a21223bdd4e329290a6e2e1829a8ee3164c57945458b261512388c59b1e851bbe2eb93d2803b0074a4346918b261c422d8c59b26a5168604995268ac70204b5c4439806e10e2201c3312c0e100c2b196988a6b092c1d844ed850a57ba275c0a7241d13a631584c511021c2c41886ca89cb18e473d821e896318cc8c0446d9f6a09747b6445f84b25a7a22ed2950a61109e2138cc31fea09948044427884e096412d8d02884f338412e90808843109c21092cc884f59dc7b6442184a6095c84042278452089c304800b054d0ffe319959087c315f42e843d19ec20f4438387091ebd0f4678987051e210f2e2d6808b03310eb626e8531087a137a1c9c16914990c9e237846c8647182c9c141a98b524a4209ac0bd1bf5001e0038978805353d48ed4007864e04d4014800712ae1e540468599034e2eec0d4950513e21dec92b89528353186c30f8021003e0a9c1b98980826b25d40148327026a16e443191ed285624a209ac1a9064e00a40468599026a16e443392cb11be001c008861f0042183446983b526a60dcc923964c83530c8c4ab8327005202340d481350386007c00c80f50a5e386406883ad11710c8e4ab832700520c8c09a80070726237c1d6c5b910c647b44d088cc872702344cd839313361a4430f802111a6103479e8f4b06e60f1c79043938cea2522193c1a912d50c8e0d481350052001c193896b011a0c8c7b2825111510c9e0d481350052001c4ba867712d60c8e0d3808d0b72218c8f6942b06460f9c9bb88de8647108448483b512510c7e18f86750cf6240a18fc9450cee23fa0d4c007171a25cc0ff87972c7904d600388eb0052070c0038957003e006407a8135119a03441db81f71c2504d6aa6842b2ada04d41f78836826b070c45f81351162248209ac0d103ee187c01083731c220f1c70a40a1850a410a014c8f72a72001e014800712f20c7c4a08135014225ac0d481f912ea0cc44f188de835321ac08fc17701ad028608f80a1035207ac47b41a9805225aa09ac11f0052001c4bc831f128204d44b58f7925be22ea09ac42b085a05dc19185a91ef22304435851503f21284b2188b8823f00a40038979063e25044ab811f026a05dc0d483239186266c4a641a99ef2233209ac13529da2c2a09ac0d1039247b441083eb02ee0cc4b1d8a99064d047e4948029000e25e418f89410ece0fa408f88f112ca06b42d481eb11d223542d081552592205c8cd411f92820c7c4bc80070052047c1f481ab104a4b2c47b896b0b5207ac47492e511be3ddc2d09432823f23347bc896a8053001c4bc831f1282255c2cc8029026a22f42d688e90bde218c43788290352047c47888bb03570cc420241a9a3da0faca1581cb117d04d6014897912820c7c4ab80f7035216e4237842b10ce21c4965813512c2169493e92bb02621d54587952b11bd04d621388df1252174c29a886f1052219c965887110c6205c2cc85db0ece0fa49b0815527be3c8c42a92a5080a0e4c1c8826508be0f4425881348353266c2cc842b2ada0244aaf866b0352219c43887710eee1d643b3891e835354bc8ca894a823f0044010801f00320f9c1f493a52c8900a60038979063e25044ab811f035207d401441a98b3217bc4378975119a0cc4191922111ed047e08f88df12f216644a085ef10c647b4958800712ea25e42cc89410bde21bc41481a911760cc4aba41a992f216644a085ef10de20a41fb81a9119a0cc420383e109da24620d4c9790b3225044ab85ef10de20a443185e5000e176c297879b119a254c623915b066212b42ea8407079a0f2c2de411f92f20c7c23783ad023e079c47b411f863e25e423783ad0143077447b40298b5a592c955400792f20c7c4a086ef023e028400388cd232e16642f7886f12121f2c41483ff06460fac47b400791be255c4a0831f12f21bbc08f80a10f4e05a42cc870308de176c2158427085e24c4972877b119a22dc06b84ad0baa54bc431886510ce211443892cb07ee4e2406584eb09d215a42b3845d08be1394a9592792c561ddc2d881a9035600a431480068f4f25044bc811f0f4e23da050cccb12ba166446f80d72a5e218c8f692b1014223da08fc8ef023e0c7a477c31f2af625aa377c31f12821bbc08f85ad2af6465c66589211202230c19588e9153623ba474c5e3147d047e4b59615023d1bbe4bc89410dde22f649483e90ece16642f7886310ce205c43892cb272a237c0aa8f2306fe0e423f1c5a525751bbe4bc831f1282465c66586ef0fc6209c95c85b88fc70fa420288cd0f970cac48446ef885655b40088021003e006448f88f9117e174c19585ed10de20a419183ff07d6591208fc42b002210b400c85a9023e148456044ed885610bca874327885610bc48e950f12150c8e9d283e722190c7e4bc83230dde0c7c191832709d9146e477817712990c9e4ba88df14a22522191c323063e0c9c294842b0f36460c8b4432792c225244a0831f12f213b42e989750cea57f435c86e52c360c9c48c44ed864625aa23cc53128890c8e19183f5a5ca07acb2d4323863e25d44bc88f712820c7c348895712921674aa383f5064623321fac957003e006407a88df0cea)))) (q (q (ReplayFast.packedGroup 6 0xfc267860b248d27ae4f58ec517120f2477a491b82be246a60dd08104be3ed2601c8630bb130068c5815327a92ffe2b4952a97fb0aacb3c48318c622fbc41886c894a70fac1f48a5297f743c484083fd21fd2fe636f84de914b069c1f588a508012fde0b483f728852756b0191e113a92fd62cf883925964f925f8c7052b812fbe318803108692fb638293f297d33c3c64e80ff1ad92f76279852c926324c43d84bd38c5a098c8c04bc1856a0ae45e54bbd8c0e57425dcc25d17512ed60538255056a23aa5d5c6e512ad2ea60139344974b0e7c2c54a1d8c820a0434a45958c820a043494475943a11d42c7859514452e4e44884cf11fd2e267628f1c96df44b45b790d296eb085410b831296df0f6482b4a9b95363312574cae911fd2bce231819295d3061c7424ae1876a523a56fd1010e0a440a561c3b52d812b06af6886695372a6c8074abd861a405254dc2631edd26ae29e89aa921324246224a9981fe032251fc191013d27b624893da939303ec19b499b85fa0a624c0c63112e71c1c34e84c50d891e763ce826104be2e223cecb6f04ca2f4a301c25b2b3d0836026820d248a1e7430195a692db096c7dc959e92bb0a4c2108a8a91f322143dc481f8caa488a403c6a12b5a1c243288807103e1baa312c03b050643da29cc8350f820322205c1052d8d0b862e485370a7a00ec0a78185037908b6acd93ac81870a14116403397e214ec29e837317da00cc5e0853706f2535c60040338a6e14f45f780c3006625945d4403397560b845d2803311f22fec29c862517ba095c329804d08162722312c0c3021e2fbc0c88289013e105447c85790ade25cc01e849f0b9215f417881e31532082229cc62504360b72170c62504360b845d582dd17de030c0c88bf7043618944b6804f11f22fec154853b0a7215e42bd82891162027c007846f17260bec179866917ba095c27284c5233a2ff2170cbef0186013c01e895d05c125b608382dc92af00f49c742e1818600f4312821b0a6e0b84229849117f10b8632282e0929718b412b86530cfd23e64a58ba911f20e1c600494b818614dc4b68bee84f311bc04f40c397f209e45f48bef1296030c13c8be90e6e26043cd8c0281872dd4312821b17f6030c5fc89ed05c9030e5fd8b750056098c4e487f110c218b413c8be913022fbc0618bff0ca219fc3818c03082e1e6a061cbfb018603dc5ba802b04c627243f787b504f22fa44c08bef0b9215f44ab8ba5009201d45d5816f082a082417c81e292af09e45f48bfb16ea00ac13189c90fd249144cd40c396ea00ac13189c90fde1ed43df827917d2260431282a917f22a6c5ff8a3f0e4a11bc5c98957097e030c0528ba5021a529a4abc46f12ae14ca54dcb75005609e45f4826313921fbc3da87f117f21eac3f492450c4a0aa454d89ed111a2ff254dc0730092266c5d24a3f80e601240258ba505e62f7213ccbf916ea00ac12f89c90fd620343f787b50fd2491418e8ac308de2b045fd827915362e9402480fd00e22af451f8bdc957b05bc31282a917de08cc199838d07f60f0254dcb75063a2b0c5608bfb04f21c7c237898109e62a6c298427996ea0c745618ac117f611bc015825f13921fa49228bef17fe281c5ee82790cba27c455e870717f92b0e5ba802b04be27243f787b5063a18945f7821b129e2e945c982e101fe01cc0258bdd15862fec31d872918f52af65fd8b750056097c4e487e9248a2fbc5ff8a0717ba300c13c873315792b0e5f4862505522e4c1868bff0e124c1a560c625043627b41704a9b82162eaa54cc5f5180528fe38f8bef04f21a624f8c63b0e521a524f6c53708de11dc5fb84d729d12606601898117f1272631282a9230218dc3168c0111f22fea4cdc2fb05e62ffcad88bdc930317d45d546258c4a0e0c5f849738a7214f410a8053004617242e28097020e02d24b6c53d12cb062cb34495d91622eaa45cc4771171189660086250f0e300a4a5c41517551896312894b17e123e629d853711f118963128c0092b317240df46258c4a2fbc601841717fa18cc29d85370ebe18f43248bfb12b22fdc01b8bfb0c4a2fbc5459181051209cc3f48b75257a2f724accbef04a2098c1e28b7503222eaa312cbe917de14dc5f882bf0c4a2fec1308a8b07122b2c1fe8bf517de14f41ba838317da30041ca8c8a8c4b2fc415f8c0317de14ec29b895917ba094c545828f07122dd4015895d17fe281c3fa87eb23020e0c312875f1801257638e80db0f3525665f882bf17de09e4545825f16ea57241cb837517d9255e08a8baa929f012407e8072929b00e40c2814e92970b341598bfc928b15bcb5e49318f760302494d5a912431fe43e380d4923f0ab46f1491d923a247c6cb82bb1b65247e16882bd205924766de90350572424a155c2ab05820b241578f88855724746c582ab1b4d247615882c31af5244e4a88b1e92171ce42994909898a3102482c5370ba1240e2c8930c9203171427b48ff91fe532c5dc48ffa9b6244a47cc63d0ebd23ce4e4853291e311bca3a48eb8d4223aa477c6a1014e23aead8922d053d23a63b4918e91ab36fc6db48c388ee34b2460c477086d22fe3138651111a4fc433f48bd8e4a542245dc589176922e601692e6819b167c06644e5806e139245bc5d5271504f603e813c9163043c92f485585824b5a424c5d513d9) (q (ReplayFast.packedGroup 6 0x2a4281bc417082a3d1281ac2a305c940ce3c48d18a05b10342089078a04b41e41608faea013338c07c8e3a9ff70abc6b44fe5a8ea0b9a49dc18712753ed6368919d0d1a4d1a694cd290ee53eae035806d13d122fe38288be926b1b7449a423984aa08e20c6c18b03193e8e78095229f13181ca7847418f2a1d025f8c62717e1230631588c0917b043445e48bb8afa22ea5e9c02b17a52fbe2628bee9efb0b6c99548558c5a215200ec01300393c8e2d38f22820f041c9f5448b8b5a122a7bcc46f26e10a6e12e963483b317840ec418d831a0a6a274c2c909d124ae031892a98d707949274bed8ca22fb20efcc6b29fa03f40ef4f7787d627627b0c0fb19013d7e3588a3c9e9724ac9334f43a14203ec72f48ab8bc21dac45546d5885a10bc36a4cb994465a4c53f46f3a6de1bca3f2c7e526ed156629b8cb90ab13cce988962c9e4b0fe4b19912c9e47052c0224e1d8a6e3872357d1e30d5d3c7695185d89e0f541ca1785ec9dab13e40034ed1800e54522edc5db28a93a3e2e795a09c170b3c6b44dab82be01dc0cf4d3585da415a371c6e32b451f5622c87d4985b140c9c34c09923e4262572c0e315152b6e36e873c907f19dcb15856b2cf91f6e3ed883e875755a41d54ad782be067a569c70b1ea92b3e53e852e958f373420c8de8937f172c3c549958f2e57d24c1d1b722a10e461c885ec92c30c1c08d48fd92c2257c01147d181fe3c1a3a0c35708451b5627f80068da71b4c15182e28adb1d9c4b74425a13210647844391866226521b2c331266d0d860b4939a840308041b08fc305a236221b0c2cd059e3782100ce031fca0b2c8a0419584ae330a071cd191f96098c8a340e183ce038a041c59b2a6500a6212820106c234d40148729024200a4212930f077615b469a86d50d2e196c309938113061e54041818b0306065423e888f11f900a669a86db084a4c3c1dd83610f2a550401480e11c1642f47f795df22f903863ca84252a9a0d84100856d261e0eec1db842307ce260c69a86db2a8200a43a080e1151630b43ac92b506de3a3c5f5867b159d038656d8ac715a62b942ea8c2d01c2165c1b28a450bd6056443188170fa20e423a0cd350db6109498783bb06c21e54aa09564805334d4212930f06c21e5410086d51306108c2b680290c261d7c12793a10c2e185409081170e324c649a49453061219a2127c5a703164a7a014c0290f2a109469a871904020d84211945b023900a669a87850db6109498783bb06c21e54aa086cd0daa260c1db87410a26001c0148217054e02cc3118013016214ec12795e10ba100a63ca83610e82109498783b71a6a1b6c1dd82012a8200a4b30824f00ee045a014c315021200a23b6c7470ed9260e212930f077615b41b087950a3e514436c8c090d2e4ef431e8ed48adb10941b082010ad923463af8c2c884b36ac21248cfa5663b943c8433984b60ce240dc04b0ca6543219cc3392b3d1096a3483e711ce04c47688361084a53d406d87951036514479188cf25422b5c0bb8ae4919f07ec4c189bf0f2a06f48eb8beb078606bc46b86cd0daa06c4a348ed106c21094a7a881b119e234478e4f2383f6260c4df8795037a475c5f583c3035e235c36686d5036254e4a348ed106c21094a7a881b11c2238c78ed4771e460a52212c81b1da20d843ca83fb04263c94325842505621cec78e8f3329053c761b0881b0f2a1094792873b0c9648ac01d8423061e045a212cf250c9648ac01d80111e3a084c40d83610f2a1b340fd842502420e24136871917d6365c3118f378ae615d43344f239e4655c2792c6b10f2a1e441ad8f249e672fac5ed49e5923e42644f28dc09e4b3c742ad8389137d3c8e216842f000e144ca6f4f21a06636ec15c90909e3f42346db82b9205d3c763ca96509e370abc162904e9dff11dc5dc491f923e415c1628dac90370d8477f881b03f6575c090481b9da2260c1b0879529ea3c6c54581fb10353c6e4df83611dfe0a3c0fd81209e073eeca3c8d0a969752fc5a593c721312d2e87482ad1f41206e5a595c910353c06216842f09ee001a77fc7291a6b07ec3ca8d349deb3bd477f8db1058e374a77fc2d1058a420a77ad0791b9a0b248794ef1885a10bc003851328353b5e85b878c9da31e540fd8d351b561b3474dc2a7016206f2481c5d7120536ae3ca86db2ded369e10b8bda98131cfc32b874297d71df43ad878a97b71bec0038bda973340dc5cc8de7055e41525ccc2c5055a36aa5cad6e71d35247e15782ad1bd1247648e8c0917320ae45f5491d923a2fcc1628b94923b0abc1568b9c856324741588da7055e247a6d3c2b120a20b146d342b1858e0b241588d9c9d5b18843b48ead00453b161b583b29d5b0dac3a94e978c261dacb464b4b96963c6273dc03b256539de2d38d96905705844154bfd8ffe3c02155c2ab17f9365e3588d969c370abc74d4e119d2e41141bf903a9b2f5a8495d4bfd97fa365c1678f7c9b2f35f415b8d969b7f539434b4dbda4ea53942104d8ba7520a9a377c271243d12b625686ee9af70c7407e8b2e9a5b19043494a2d80d628b2665cc63037931eea9e9621029d2e2663d8b89188a48e46234b89971231ee7938f1b25fa0ddc1bc8e772d2a3cca631c5cf2a21311e7938ed7070239da622cf271e660e0c76b4c418b9a58925c4cb891f5646dc00695ee9713) (ReplayFast.packedGroup 6 0x1c648a7888b0f721efc8fe881112e6267472d804f1362288e084809a9363094419b499d8c8e482482b833705b20944115497381ee03ec7a28e5b009e189487c488b807600c49348e5b009e042404d852b850643e21a4c47f0e06116c6f4803113061c9484c80670bca55942cb87e90fde217c3df92691cb644fc08487190a56453c27183488b2f3f2c10f885504a2094c8a390150c76197434b447f9306019c2f2913f08fe14ca22dcde90062260c3929099229a0b2431884c5227e26c4381845b0b2e03dc064888b0f81165e8a6863121320b2401880670bca14ac2cb8e5b24d21f043d589730df6453a2cbc03b009e530c143809a88b726c489f8de90e4a260c031806705ce116c23fc1111e89116e8a684c521320b2456685970e0644fc31885e5133a14ac07d957909c6396c43384f3298620e48a7866b0d3a25cc23f888308b658c24d8d13f1bd2453426286310e4a426416480311306019c2f2853301ee042408880c91cb607043de80a502624834ac988810b2e174c8ca8865237a26c42a347d98cae1f624d8c7550f211f6614387d89307288c89b9227130634643929099144644dc9138fcb04be5594215913f136237a401380ff229a0ffc3f787bf24d202fc72d80a70216415c0e091a5042e01040a29514944744fc68c8725213237a4572914d14461c0c8c7c7290e32451c400914e944737a439290991a322b948a6913f1362009c07f80670bca14a42718a231ece415c48f80a7017e1ee48fe87c32b5a453c2798e5b00920352511cde91a32009c84c8fcb2aca097c31c8a23230145f66f48027213203fc7e5956504be18e4a9f80c895cb44fc01380ff00ce17941648631098a03243de87b90f8248343e187ab1d7225cc8a3914f0e3e14a427184f31cb6012405280d493631c9484c8de91a3203fc03385e5136244fc29987290e321c0c8a3914f04ca200489b92271f965594ad788549003099407f880120ae009c23b862b2b56206c43f90150f6a4bd417f8e5a93071914a3a8fcb23c20034763838713063aba4d8cde91a321c9484c80ff00ce4534164918f0e0644fc4d89137244e3f2c12f95af07fd26c60338d19231e0b2401380ff0862131431889b101924d2c3e091470f561c7c4b9914e8e4b45f48cb917d0e062b9403385e5229a44fc08987250a56453c34e91e31f96476c89b803d2bd6027c14490f8a3c709fc01d809f0136015402784ff0b9a50c40de51db9bd24cfc12891d2a3b306440c581c0a3a7027c7a2819121f12b966f4917d15ca45348cbc731227d2b963818d1900ce179489f87370e4a451c8a7919709c614ac07b835906be043472d80a5237e44dc9138ae4a37f189c26294faa32f1a748a386511a32465c89b92271f96038c16783ff2c621fa28cbc69d0c4e13148f3927aa207029c0529102a2fb019c8c7917d227d463e2f28533227d45f608a8f44a20734d472d4ae59f960b3c57250e9898a44fc85ec491226d420617990149f6f0bcc8a78bb520293dde1838e5a9e4b029407c80be9a77410c0df4cb981fe37a2588c65d0fb126b61c38ec6935311bc295483f907e2972411d553037d047e84c8d3b1cb5019e03389ad023d19be922922e823f019c4118067023e0fdc9d293af144a43e40038169035a0fdc0f180ed01ce30d44b48b4f16d65a7489f8b610a5652ec2d296890aaa2fdc241812f0736498208fc067023e32e4337912d1622271472d89a9213234ee07d8de899733d140f48b3293530d2c1a08cb905ee44b433789a899730d1c1a5877926d126a658c89a9217a2b2a588c1d71e892c26183873a945b0aa41b149d1a696451a08fc067023e26b60f58f44823f047c7bb882300cd047e08f80669047079c7a2411f823e03cc3bc93af21d119be1f48b08823f07a47a2406780ce420457d89ad0cde208cb499621023d208e98092ef2c42434c11c88230a1e44fa337c66f14c119ce51689d100da2732337d2ef131a5884977838d26022764533806b1a32027c1a3823d213240541928a8704a243e41478283228e3f2c337867324462c1e3fa87eb2b1e37a2516c0691459132e79284cb14c126b65838afa90472c744d68b1110462c8a583d62121d12bee4f78a808fbb1f7455c49ef969e05dc5b549b795f605dc583483f963205dc598482388b227ba338c9c30cdb05dc4db44cb87f23edc8964067a206420465c806709965a4c08fc11f1451132e59c823982ee2c7a033ca611a7607f45428a871e4a276487c838d122626341989099080e208c412884110e24b2c41f8a3b05120a2c139827d1a32451c80a8fcb2d3a019403580670ce219b49d682390fea1afc05e882f086e132a69dd53d1a7645848be9136a1a727ec0bb8a0299732a047a290d319722cc2874c3c121f1420684090e8a3070ad46f4517d94e229ec2198a66a21b05dc4de5103ac4243a287bd1e30ba143a67a28a8116d6434ea9a8b4ea17b02f46f44f778a5e44fa13bc2772029263e85e898f147626340348f76931f263c4e750bd87d6263c5025083950a0fac59b508183fe3d12829c1a728f5288e07287ef2b6e396a507d2292b59275e50789d702ee288a3ffc7ff1e7d4116154878f216e245281dc2c11db13f1e6e68faf056a4102705cf3f1c163b62548c2591ef514d63b58534934f3f1c6f282b520a5263e548898f00de269a548c06b00d2))) (q (ReplayFast.packedGroup 6 0x396c02480a501821ef43dc920d0f863ae48a3865701aa138c380420d80b237a407f84d7226e00b42de91470e521bbc80a804b04b2281c3fc87b500e611bc87c82850d3101c60d286371a32426489f8059097e135c89b8de9005a03fc06487bd0f721efc3d2920d0f6647f44088eb9228e083480a804b04b2281c8a7807120ae56243008236841b37a426b9137097e197413889f108de10d42ff95892ade415a0d2c6371a3242648a68de90592009c02c84bf01fe03243e087ab0f721ef43d287b30f7e20448fe81f120ae12fc164862f229e01c63e180ff004e0c1c72d8049014a0c0480a825904660834038833301a605540d283ed250118be9fd8a0717e218c43179015228e44dc8a88271008657ba31bcd1900b212fc31b917d0d6344dc351c4d7227d18de68c90991f96097c0158059097e453416184b10fde1efc54c8de88c5300acadc8bd28b7b1c2440045478c62539a273c48f244d139638f87d889131c64a1243db805a18ac4a7950b2b550e961d2858a86931e7c503429b85fe40520d1c25505d2405202cc349034644dc14d81a3226e01641ed804309124264758891f1bd20d2402c81a3226e0f6c0218eb120ae029c68c84892132139407f8213004e10ac237913f091e451c05f87bd0f66151c0398629008e45448e4921889cb09449244489834644dc1ed805905b61ac21edcde91a32009c0d1913700b20d242378fcb07b64264ab280ff04be12247e591810c6e45448e48eaf0e965b921ffcf2509ce253a1edcfcb1bd23464013864508de0f6c89f84e5091e18b48a343db9f96346415482b50e36415c8a786ad05da576c9358e5b0e06451c071862d0ca24bd4a85867e80b3068c89b834900b20a6e248913e80cf09fc9214059a29a068c89b842b069211bc6f48d19004e0f6c109804316aa019c84c80ff05920ffc72d913f091e451c132870b0c4e206c80a805924325a2405682e30d61019e1a481a3226e37a41ed9617034644dc6f4834907b6346423780670bca44fc24791470c4e0ffc72d88bd229e1c1414d901504d6490a1ffc1a3226e19340218de9004e0d242378f250f7a1ecc97a8251248d0f6e68c802708de3f2c16783db213203fc12f83ff09131fbc3df87b5017e10de002807287b73f2c1678d19004e11bc03385e5227e123c8a380e317a61fbc3df8f251cb622f48a78705260d068e1a48de90346122401d8875213211fc8a689730692068c237848910ea37a484c847f229a44fc24e914700ce17944199057014e0f6c72d81090eae201c8a743db8c56029c41a84c10baa00c46178c3324d21ef43dc87a5241a47f43018437053e56b480a91950d46453c431830b0b7a0f6c896483380763ac223fc46f21d218c45f782c90a7220cc41a80fb111244fc0538e5b08fe415a43ac489034621d48a6887d8c8e0b6c7f348758912068c1a4846f1bd243a489f849d228e582c5f78833111218c403385e5106a2fc4052914f117a396a392d14f1eee415a244c1a31bd200c41a4846f00ce17947e586390e4a453424490992aca44fc24e914710aa09843f787f10f7e218493495ab1cb6453c08487578e325422244cde90692068c392914d1f96019c2f28757056a415c89f81130e62122443e852e8eaf37a41a481a30e4a45348818fcb08de019c2f2913f02261cc4244849d0a5e451c43e905710fe453c328875710ea095c84048758d42332410f4757a29e1a8431c820b1bd200c42148e5b09fe48242e68803037e483443a8131086e1d5c44f487f917a0bd472d901504ae22143f4821e90fb0b5c1779647121d20d6018920f08691c967e5803108de43a45f782cf106620d444487c1018e029c05290571cb644fc23fc49d060e451c5f8914e834710c41a4846f1bd2346423f909901fe1c9429c914d034630247b38703231e21fc25141a39bd20d24237847f2132346407f80310346451c132862b0a8e1ef493480bf1cb60014053807320ae1edc18388612b56453a2a3c26510fa1eccad58073129e453c0258abd1cb5068e6f4834908fe42642378d190e4a44fc07f8539229a191c109803100ce30c46178c33186a19ac3948f6720ae029c05f87bd0f7248348fe95892b5a17fc35186a5229e10d421b86570baa163c8ca886310ca21a42de91bd1132068c38681bf0262151c3aa878b26de473428688c490ff1a3cab7453980620b24262853917dd1c966f4909901fe00c47e5956504be087c99787ef000a56ca23fc47f0e4a3df487c472588fe34646f48031069211bc8a68631098a2fbc419883510fe1f043db872505520af482b82e9202a52f48a3825d0ca64bd433f8e5b0e0a0c1c8a747259e4a031c72d80a71a6911fe68c8de900620d242378fcb0c7211fc8a6913f0e62139415a905705da576c1748e5b0c76405407c914701c62ea2272d10300ce1794272914717a61fa43f791fd0f7e3c9472d88bd05da453cad6905689cb1cc488180670bca18ecaed905709ca02fc3de87ed2b22095492e901489cb03dc07c852f1cb613cc7db447f9f96346401884c517de0b3c272883504aa1f0480a8f2508b70bcc72d43499bd21c9484c8983069244dc91393db007a55cc7e595652cd6451c01788550fde1efc9348e5b227e0424a02434993061c9484c8de908b611fc1a4803b111625ce15492b292430294301804d1241222e01d8703227e) (q (ReplayFast.packedGroup 6 0x97c68941f188de14b2083c1911e7d031e1cb8c8a814711bc228407188ee0f6a02cc0c700b21a8c02c84bf00e2028c063810705b621f468c94bd228e0bd40f89014820f028c03880c71f96041c12882f5202a095caaa9146826f0ad429541079f96031c051807100b212fc0838d19026e415c6f4802f056a14ac3de87ed2302087c3169137228e0a3424b9258820f44fc7e580c700b212fc26b91371bd218e409b9057056a14ac1c59590818f44fc0518071018e3464083825100b245346f484bf02260bec1778e5b20ae029415e95c5100a1efc9038031217a474a083c0710146453408391471bd20bd480a865305ea405417d8e5b05de415c34f82bd21a1031e0839147018e405402c8de9004e12fc0f98e5b014a03e406087bd0f4a21b20f9c07105f6028a0f8c8b9226d041e8a680a300e2016439086571bd207c450e810700e2028c1779057057a029c02c84bf004e11fa0f8c0591bd2453425f8fcb059e04dca8f9056826f01c417780a2820f346413d849709c1031e05182f500e1028e0388059097e028c063887d1a32041c8a38137202a22e435841a3804e03e40f84137820e451c03880a3018e21f468c82db00b212fc13592051bd244dc9a591030c56564c07c845a820f01c405180c705b652f2063c0711f96031c0838e5b05da553a083cfcb020e451c0f9901504ae082c051914f00e2016425f804d2b521fd44178de9220600bc0d1913f1e8a135c89b842908721e8429f8123026e253476341f39f96031c106954e8347451c02c84bf1a32038c07c82330d464d2a083c0c71f96553c02c807101463f2c266925d202a1cac8a784bf05da396c0268de9220600bc08380c10f7a1ee43d287c32b52035412890f904aa138c68c913f02261274ada93dd082a1172083c72b01f2346489f828d178d031e7e580c720ae453c350807100b212fc08340c79f96031c8a3862d229e01c41768e5b041a405412b8b072b51031e7e5914f00e2016425f80c703e5041e6f49103020d031e03880a31f96016425f82ed1cb6068c1749015009a43e46f49103005e031c3de86b1241a082c21484390f4614fc091813712ca3b1a0d1cfcb099a01c41768e5b229e34640158de91e4a1ef43d281a3151656a413b44cd8146453c0388059097e0aa416b81f39bd2415c88186a1020f4c7429540a380e2028c08382a92a8645340f98fca820f028c154914f229a13340839057057a37a2083cd1900e2016425f82e9202a165c8a3825d1bd2009c0838e5b01f202940f84597a97a01c2266cfcb01460a6e8a681f3859e37a2083c2ed00e1028e8a7914d0d3a01c402c84bf0536451c328870517e2220c44391fd10be483426685971a3209fc01d81f320ae4824ad686ed1cb6028c271810683e709fc0f982d50c9619348a89137249a5aac7634597a29e016425f8bf111121efc44192450b2e21b480a459780e2016425f82e920ae37a40538027018d13368a78059097e2fc444191fd248a01c47e584cd20ae482472d82f3202a095c8f8452b805e2432266c059097e2fc444387ed1f96083480a8257293e37a214dd14d053640cc0388de900b212fc01384cd05020b5490f44cdaa26415a23fc8a1018d0a6e038914d053611fc68c44cb935a454223fd13f07db0a3439b8bc685373f2c319914f00e201641f69057053612fc1798e5b099a48221f6c633041a0a6e80a8255148508361748070840b0aa473d956480e301c489f41f1ab523ee4060407180e208340f8803b12e607c41068071007601646f484d7226e00c484c84bf0536453c38c86a704f6451c31583ed20ae029c06388350f7a1ee423787a523fa0a7c300847f202a096c30192231cb60e3408484f3280a14c40f78205099511fe01d805304de198c04d85070e010fb6038820d0536453c13d914703e2191c01d80591bd2135c89b803121320b64183822b1cb609bc934896d20290a6e0f8820d0c8e01c401d80591bd2135c89b8031097e0a6c82b82d90a5608aa14dc0a7141e031a106c1f100b237a426b91370062426425f8fcb2aca18e410687bd0fda48347778596841b0a6c8a781f100b255946f484d7226e00c484c84bf24d2031c72d80a704190a6e0f880592aca3f2c6f484d7226e00c484c84bf07da451c13088550ca21fa43f792450f7e49a40638e5b000a029c82b823705350fb60f880592aca3f2c6f484d7226e00c40389099097e12742cb87e90fde49143df9269018e396c00280a720ae0bfc80a82532b4907c60f8913e841b0c1c82b41f1a29a0fb48a3862721321c2c0f8807100b212fc6f482c908fe18bc8a78637202a096c329820d20ae0c1c72d86eb81f6562a31bc03b00a609bc04d851f15120c04171462fa29a01641f68de921320b248a3870b097e1a743288bf10b7b220c272c85f0dd511fe038909908fe42f2258c64b17b50fb60f8878900e10b0e0278a2284f71274272420d8d3e52e49ec41f1a27e453484c8fcb00b212fc6f481f1202a09ec8a3870b04c2480c34e869f229e0c0482b41f1805e4264161863300b212fc12984b10fd21fbc3f891fd0f7e1eac0f8820c84f701c424e80532b9209ec87c8397034a3aba106d26927f61c920d2c18b2ac501c684c8d190c6e0694038820d227d08ce01380a512624bd2106c2a900b212fc26b91371bd2247c01680ff0d5a08348a78719060e) (ReplayFast.packedGroup 6 0x8cc22b806916822d447bc8b6288af284450d8a0900da19ec69342338cee5b842b28aa3141905e62ae806f075a27bc1d683fb08ae2afc1fd8457034e02342cc85b9067a219c55889e9259624bc6008153019a05e42d88ab3019603f45548ab500c6118411985a529764c9c1c08ed288af115c2a9ca291dde2d4a22bc457090313245a844578b32069c19786771ec217bc2b587650ec6218c43489bb23da226446e88d91426520441d84810e250eb642781ff075901be2ae84570bca07fc488925b0bfa1e5c42785a927ba027c8b089991cf6271c037899088af15741fd83ad0cda272c22b89990cee25f44de815326ba17548c589c10aa6219c4da8871298a16949b994068cdb19b44e14457899226e21d6c6e5109e106420a951108ae3df42e583ac909f1b9466581bd0382105c7dc455d83ee213c1ab87950db654143a088d70f220b8c3be929b060a15743af484f867a4b847de83bb076e07dcaa68e7914f226241b3884f026205244db8b6713862ae41978f04936f531c4f78a6b29a629da4c4c9b7149d19b6336898894f30eec1db81f71f8204c40a48a7916162c3497c8a8d299a3d8253cca79150e39ce0d383ef1ce62d9253cc767224253b453c8a332a8a2d227e0ce79109f06ec7e095ef109d3f069b692491d093ef60fb83bb037a1b94ac38fb9ad464db21bed0cb1f7a0df48954fb791ce07ec0c58d6a8f331e64b1f4fad829252ec7d649bb8b3601a497149b3a31a3d84433856b296926464e089bb136626446934fada38a470a73cd2b51cf20db20dac8b503692b062d28ac09f3b19745484f93aaa243727b0c5990cee4d942f74cd1808234d2548ccd11ec23eb45484f7d8f2257bc173489780de329a3bbc8970eed2f2e5e58a289eef428469180ff1bdd33467b08cbd04a633427b0ccef1f5a3e82792c4d705cd1f763ee8a349e3328ec0468abe9e0f27640468a289ddf054c7634ab595624d7455a4ed589922ab2763c5d529113afeb5385b0916f29c445b898c9d5b132450846bd8d7a219a1bdcfbd06f6432a73dd10d1319179e2cd81530bcd2efe2cd8153177e46226d3cda70e7938d6164908e827b03c409e47c3ad2a1f0c0cb4e25a05a43e209ec469027938568ad83c920cd384e3ca96ce89171a64191953b091526464c894f89bb71c148564d6b9f3a045a6b3cca71e3203fc6bb4d35a44e3f92212d037084915b60aa856c924303ec49049ed8b224d521a7c34f13d910b6216952499e7009c792407184ca01c2121c16b04852606164898084630c74118444b8eba112a21cc26f087122ee2c188ba8ef71b543bd481b84ba206a415c3b910552b0e1f88ac289d70af427546af93561aba664c5d51e0d187e30f8eac99170b6c6204831898a20c233ec3df2559117e12d867c846308c422f4c8781e6001ca204c35a9ea243c69c4c3397ea219a225c44b0ab530c69388a60942b294456a47db87d210022cec06b10e220e4965940f0b39167e0bb8a1488f7167c3ed847a985f3d846344c0984ae33425f8c34707892b36b198acc97bb0a84b2f451d8a3a13825e5c9d902ee284a5e3c5ab28bd2f0654e847114552ea65ee83d0847308e459c4ba5a4020a9c26f8609288d2c1e7858d6b01fe3262572c7d105ee32546b380f91c251f4664a87d11acd2b36ae58af6957b0be41d446bf87422e9209ac6bf02692a6e06584c69533324c78684771e212a260b09648847308e45304a43a1a6273a505c1eb250615dc2fc497b83d64f2c2fc406f80de01a40368a0a80df26cc037897a94473eac5544a1d9c5203e46c34a0f9cd203e46fe46979b4603e471b43a588de1a5a1d1c3a3074927c671a82b51c49260e4c18c5e936332c4643837b19e5230601688c0825b04b41b649ada272344423b912e933b4dbc3a9919c9307335c15a8cb0929b36446f08c5f1172377249bd04f056a3f0a498c03b248d247e1578dde921b06b41fc442d885a10bc76a48c5802652ba45ac00d06d9228627880b291172f2c60382c117351f663ec81c0911335646ee85411bcd22160198bc1173521fe7e18de1056a413a43acfbd20920ad46ed485fa6f235a21edc03907b51f660df81ad04110836106907883e707cc7c98ce304c64242365c271093a00ec94246c78fb2325a1c5d5ef00865a541c545978d8e17fc36541a98352165a419c589126d08de3298005046d08ce1198f08900f4134aac8dde900311bc29947f1822a3cfa3eccd6901f23852028c05111691f0e01d95ee8f8314c435d85328f67190491d47ad99ae345415e8c5e8f57105437847a38c9a010c923835324551d5e7d7825520011c9690a8bf08e4344e47e082631a21068610c81a08e0341247de82b722511bbeb55841503811a8e3518a9a8d6339646a382cf1c491a8e351825704ba32c2351cfc31a2609548074637a2763f041678dde8c67029407c91be8c5f49f48d1855a8b2f40246d944b1842612c2295d0cd1f820dec75f44cd830e082223fc5e32ba511769e781e288b703fc6ef4233846638521b8c75106e110e601d95c2834722cc1d740c9814a068a062c04309bd000e0628003019109ee07a827b247d0f6e9c680968717535c3d683c4835306a462f80fb18ed06a607e80ff1a8d027eb1081a9013d09ee02b80f484ef47f48f8423381fa325a106d0f104ca33ea0f9c1f3196209947e141f384c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c96593b306221bfc37e818f05b2088c0d0835d0f1d063e5a985d502a62b849d880632ae62efc8cc81310c5e2d920b2c9cb0266154a0a8c1511502027c1d681f702a20fc419e806f2942059411e83f100de46449e6833d12d62bec37286d305ce088c0d0835d0edd05965b489c5144a2aec57d8be500d2063c0e686e50ec2338419182e7087205920a8c565075a15642a48599013e023419e806f0bde0544433435d8efa4dbc3b58ac282a308f41f891910b3252849fe8a7b0bce2a5c53881510ec215ac56187110eb60d720a8d2cb10e21dcc4b7875502a248440a28a4c8acb027c0fb808d13b1156604f83ad03ee01bca50808d0a92276478c89b31509152604f808d131914062d39243261657bcb1441cd8cee0732245d30b05cd0eb604f81e9075a295404f81ff013e0eb424581e9150d122e04f81e90a02122c1d6833d00de0aa454088f511ee54b45338549150a1e5436d95050f22447484485cb0efe1df43aa89352c9e2aac9f38a71116e29d488b80fd117e33222a4c1550ece5b7c8c68a3b10c6219c40b8871259615b41b3947e8a03027c1d681e91319122e04f848b075a07a44ec43ad875a027c28081ff16d5140604f81ff2dd90eb604f848b011a0fec4e581330759122e0fb809e82f353b45b6409f80de122c04f855900de05e419e81c78c0a2bea04fc09f00de0cf4b668559083a1814037841d07ce29545388a870baa16642f5886310ce205c43881c7281627620e3ca55189e1a4453d409f80de5b34037848b013e071c5b5409f838e2c340e38e732856027c8f68c0316a5071e03781c709170cf488d41c78aca14042b2859900de384c2a48b0b0bde219c41c886323da069c19e841d0c0a0f9c57e923526ee071c57f89f902a215a42f0848b151e47046278af9160619d44f645498aca19b4280c9ef0dca027c0de965b03821e3ca26954916c25bac098875508622f9c2c985490a0221340e58b568cdb166452045658aca272c0e1806f067a1074302866d0b32269494689bc8c0b1b940de965b03821e3ca26954905ce0b8c5f38491091e266cb4a45658f2e1592245c251065e19dc5d7848b1e21131e8f784c68bfb16ac0a192968bcf2a142ce8a668b1b4c7c8e345679f5a4a6a2b2c06f28e515767228c2f01fa03fc6a8445788ae06fa2acc06f067a51f222bc6dd2899108e2ee90532bb10f0e47f92b511210eee0409530828701f456b412f828604ba1d5c3ab0b0e11a425443aba35213fc2e6845c86af1d5c67d41c58ad24f0a0d2c4f30625063e4e2832f16d105e6b5a806f80de07ec0de85c306aa5bc447392af02f20e241da83bb031e58f42a79519038a45620c7c179076a01bc0fd8e790712546c0de81af06aa5bc40c787872bee0a0c08b860501ca001a0c7d6f12a32456400380e5022e0a0c5ec417980de07ec1aa817908463edc1f883c282f301bc47381790f0e5a54afb41798f2e01bc0fd884f255e2bec037835511ce07ecb3a96f1037a170c0d7936d02f21e5c206884f026200a495783fb0786063c2cd81a52a3608cc2f58867259616c45438a3b150a288453d41a5837a06bc2e192af029e069486295151602045c03183ab06ae3b545288aa887572d4c54385d50bcd069600c842b000e1f8c07281a5022d0d5e35c81bd035e170c09892af218a5454580877b0dd20d5c5338a8514e20eacb3743578b6212043eb86772bfd063e0de936d0d7204c4b78967511be43140c7951b14524be450f418f91be06bc2e1814f2a2a2c0408b877b0ab2018c374858d145227a4756818f0cee159c3868a0d289e22720e2d4f3114d063e75686770eee1c320bcc1fb076e4b840c7817f114e3cca037d53900dd04ee3a3858a80df01bca8287950db61e443be813b07121d740bc88f511ee0d5a0bcc06f02761e640bc8b6b00de04ec1da87992dda05e603787950db61e4409d83b52a0a24d42ae8179038a0eb21abd36f0d0a1f3a0e2c06f0f2a1b6c46b808d0e8206ec1f38131254105e62ae8a2902760ed42ae94ed13f104ee037855d038a04ec540855d00de071409d95050f2a1b6c3c8893511ae56ec1ab817905c6085c22b89d90aca1d742fe8a39131629bc8c5886725965ac4a5945fd8eaa27642cd8f19131a23dc538936f23163b1c3b5886702a215ac43887750cd619ec39d8a670cc249822b2c7910eaa4a2c53d41c58f2a07fca9e845723ad04ee03795050f2a1b6c3c889350eaa1df41ab855d05c6085c2b28a250ce204ec3ae8b6b0b962aec4b58a6326de032c0688b5717b6071209dc1530bfa2ae45af8b4d00d204ec2eb8fe88bfb054c5a7935d16c1159603781790f2a1b6c3c884572a0a24d42ae808d0aa7272c2a98f1888af0fc43a042338baa174c5a441798aba0f0a037c55d00de0e241da8179171a08cc543898d150229544ec952d231a2b04533423384662dac1d6ca2916a65a945864233846653b44c442338b3202342f78867259629044fc931f126505e6372809f083254449f087910aa2503204fc6e52a9206f40e0855126d901be2ae83ad00de05e40ff891124b617f43cb85a927ba027c8b0869b046619cc69b423392fe262c4c389c122d626120bcc06f15020eb4037898d0aba28ec1fd8a8702f21324536417993662762037c3ad0aba01bc0bc81ff1222496c2fe87970b524f7404f82331446329a119d161112e) (ReplayFast.packedGroup 6 0x46542ec957915c62b74a458ad482a705d45658153134607ec48b891907ba036c57693fd15c6456401496af142a2baa0a9c1751596036c2cd85ef07ba0fcc523815301b6166c431886723da4b2caec83e7269e2a2c1da8343075e10720bac17507d60f9c1ee83e506c2291a1f2ca4707ce0fec1ee8aed01b6166c2f2816f0bde21948de81692712039c07689171232595c57196890fb10f761ee8ac915da2b2c06d83e527fa2b8a1f2c0db07ca268c95792bf148d0f9606d952d15aa16943d495ed2a52035a1eecaed159254e4a768a46875f0234576439daa364ada0bac17501b7036c57343638b6e16d41ee421d80d630ccabc419ba976226c930417b863a05ecafc4173a85a05cc7f682bb1f1905ce15982cd20d5017e02f83a2825f04bc29b85a702c215949cb412f8c26038c0978373002a08720a5cd3704aa409a097c1610ed64a640b983af07e2052c07183e506c604bca31956c825f052c1d783f102e60f9417b82eb0c2e184c303836317b6066c1ce85010ed6038c48a8a8b025e1ce439a866908d6026c7a5440f8bd251340df412f8ed6185c30a80e302c2169c3c688d70b9611f409780b524610f960cd839d075e052c3b580e306820be434c83e50cd1066e3b58161089505ce1d783f102961dac30980e302c2169c1db84b1081e10fc5c38173033512c61db81610a6910fe20784cf03350ebe2d3861307721dac0b08245075e133c49c86170c2a038c90c43f182c2185c30a935a85231c148b9424fa62645da0a5c76b0c2618440b085a70a6e052c73b824f04960ebc14894e512ba362ca7a42918ed6058429b85a704960ec445585df17c22e44545895d05221a14343808f0a6231241f8879a849f092c1dc83b7029639dc2d3843f0962093c2998bdf2b7a062c24b85548a67052c73b83b92bba10fa127ce772bba2f7cade824f0db21a62258c5c30b82177c5eb878d15161e6c9f18b70887f0ee40a58e770ed6185c30a80e302c2169c29b94e50b1611ac21f8d39151621dc0c59218887f038c0a583b90a6e169c0b094e50ed6162c23593050f0e39dc30b86152432062c43b95651515052e3b586130c0e05842d38537029610fc2ab878f099e170493a83af0772410c173444b84960eba21fc43f00de052c2e0878d2c0a15fc30994a30a021a142589408887f169c29b81610ed6038c2c583e588d6087630b861502924862101d0a91bb642aa0bdc70922e9056672780fb1ba1052e2d3853702c222ac3b580e30db61b940a58501077209140ac83af0f0e05ec9cb94e5111e0a6449d808f0a5a3d720bdc5c3247206fa0a5c6e505ba052c0acc6e50db601bc0b085a70a6e155cb148cd1272e1704b02878a8297038c3c285650b4e14dc0b088ab01661dac30b8615272e162c2e8888f08d602c499240e38b4e052c985855701c6080c0ac848b0f0e087402c415982b2058429b85a70aca1dac2c586610406003c008930b0296112c2ab875b01c605ec698800d24ce0f94172878720ce3f8c8119177176a380210ecfe307023b2a0acc5a7001e0044985814b0896155c3ad815901c5080e071814b0aae1d6c2258161261258247918011001e169c1018165233a087424542038a6e169c0b0800f00224c2c0a5844b0aae1d6c2b280e302f64c24b048f23001a22ac10186db087e528a101c529040614b221fc2e507cb0bac74b421d822a17d4485417ba4ea0566311919d2069038e0a5844b2c1214dc0b085a702b20ee42b28dbf0aae1d6c1db9309261634c47918011001e07e4991935b0b9a479410e8acb15160ee41db80e30f3614cc0bd40e381c60f9443b839d087e15842b48c8306ee337a2b4c3fd04c232ca2b0d35907fa347221fc43f0ac2097c751837720e915867cd83fd1f9d10fe13282631d060ddc7c743e587ca1ce439893e087cb499c495843f05e64f5a071c0e303e61ce4390421d8296155c3ad96091e464c8c8f285a702c205641dc961d261207e422585370aca36fc3aa83b7261634c40058c35063a15842b483e501c61e1c48a820105d2087495489b08ad330c441f45618fba15845498a9d2a6a28aa2b0c3e5080e15a44138561257217ac2ea9579154115a62038827257215a42ec8aae8ad31664694417b86c605ec85845658b864c8a2acc5591a7a0b447154559859a0b2c6a645538aa60b341658d708aa7357c1688ee08a930ab46a985411b4110e616282b91d2a150481743ad87e220aa1aec2d121710d569bc8d76867b35946b482bf1abd05662d38158864719048f54207a6f2552c42f41c785de0bb436a417386420eba0acc14b2b01027e28f8ada80df05cc0ac809f06aa01bc0fd92af038e10720b9c09f00de081c3cb95f282b30c8c04f835500de07ec20e88e7026221741f392af0c0a05642cd8173150e2954538833d281505ce2dd8173126617545a9415993f227645148a1302b21664978833da65a54ba191c09f03f606f40d783552de259d403788d325c23cca0b9c59b0b7646240a9817310c6018c8f68a9b022d0c460728ed0839b10ac960800683431434674418f8dca544463181bf281a1e443be8f6b24c905466788375195d027e03783ad132a027c0f4815082cb4dbc96e415182a22dac0a88a8702a2027c1d681f700de5284783859b07e24f3419e83fb139625e40b28133034e464411e918d16a6300449788670196)) (q (ReplayFast.packedGroup 6 0x12a2282c007233d140e003919c89b7001c3114023800e008a20bc4172ac112c68de858c8897177c03780db24b61e5c2b781c1037a173c96988d725a2498c1034445800e4bb21b0c00706c10f761ee8636887f44e41688df887bb0f7416682d11b0d10be88b8fbb04c6342a215d0b321220b446dd441180de559406d440d9d7641e2204c46f0d290d56708840906fe0d52204ce1b1aad0fd64d590f687e73e2c1658da887cb0f94159918287cb3f2c15c8d8e85370a6c7e58d8f05a23fb214dc29b059a0b2c70343dd9fba0b2c6fd43cb8aa6382a16fc06f05bd0d8e17f811686af2f3c5e885d086ab370c83642df8686089a06bc6db01b50046008893f06aa05bc16f8011042e084c0078215002e0f7cb4988f501ae036c95794ef06a60f1404b8357120d035e1aa969311ea0f7c10b80d7080e5a4418e88c903ce0d8a06bc0d706aa5a4c47a859b07be05d4492816f05be004410b8213104e4ae42f585d512a21b641fb81a117e24f321aac3cb11ea035c1ef835511b65614952895e879725dca42875912be52143aa930511b50e76a7780da86ab0f9c9d288da867705841d942df8676035c00885e507be3d1c1ef82df042e084c172878700b10b7e109821915d2073418e82de867725dc1ef80d70b320d544b888db067605a4a0e83e7273623241b2c3650bdd0d5606b85e500221e6c31082130c1e0864ac288d0867700441e082170426086487c88ff063f1e1c17242df91ea278c46d42b798c6036a155c73105c907a619d80da81af25a400880d703d224fc0f5892504320f7ca4641e9924a004449f821907f219f206bc01103d225a40e692df11ea24fc18e83df034e1f9446d85ab28ca58840fc873912ee25c40bb847101ae23241e5935712a907a64b4801104320f9c49f867d07d62494a2c88f4839b085c10996f129ea036a0d0c2df0556036a008c1a1042e084c0e6831d0822102400841cd80de036c10b821305562d2c1098219081a07a20e3cfdd1fc21e1c7f141a180de036c10b821304320f8c0d081c7039a3e9415b903d16de105c0f4c78711fd07360e3806f01b60f8c1ec90eb082e44b20e3c06f01b60f8c10b82192082105c5b741a180de036c10b821329e903860f593c0819b001c10b94ac805355041584021a47248dc267401f85963e1a00cc007037a07040a391c2802301bc06d8fbb1c4a0acc82340078022008400f8019019a01bcaf380070a0a071a003c60d00220334037922b0032008400f95e701b6186c00381cd11a61b9c3d582aa800f183400880cd00de48ac00c8021003e579c06d8173005210ac3068011019a01bc91580190042007caf380db000e178421780e10f0e1e0c2ad8905026706dc10340e181c20064010801f0022033403795e7038e183491580db000e55943f0834302650336066894081c303340f48940819b0d54066969311ed033606683f512d50336014842b2ada237c1fd8979000e0334abb81a101c223da066c0cd119906860d0802912f225245288974819b0c7c3aa835512f203342dc897906aa00a4215886710e24b2c8d3813124fa2522066c9792af21af40664355805210ac56c431f805210acab688df005210ac2ad81310fc62524abc806b26d5068601481a1000d00a600383550052143c1ce402989620d542f2831f0052001c4bc8941119a25d40bb833112a6278c281946511bd0d5621f88f7063e0044010801f003225ac4a0892311f905ce0b982ab08361bc218fc029087e0064010801f002201bcaf381c70856001c8d580db0c1a0f941a187e1045604cc20d820682670f74008860d00de08ac45480db07f601641aa9557063e250c46381330d350f9600f801100de036c306922b1869071e03780db0c3618340e386e70f2a0d2c4f241c780de004430682b107ca071a014c0110c3618340e683f300de00a446986e7071208ac0e343f3839a10fc22281fd07e6136c47b4445839a10fc222844b2b2e0fcc25884dbaaee25e2258c43f11ed112e77887a70f35111669581c0887f4b9497b928703ca34aa0f4c1ad03d2001a20ec78705610fce28d8966867f0cfc06d43f1860e0ac21f2c343045507a60f493b6838f036c17281c71a710ac615882e385c6036a1eec007085610bc26d43cb83f24cd21dac2330bd90e7637d8f0086c73be47fd8f0885cb0b9448a80da862316640bac3e90fb60d9c4108827103a4ae41b185ea82a70c4408b40db82ea268c06d839d02a607d448c891706c22b8c8ca886310ca47b48de942b15922bb4abb8139076e04c4a1a8b88875f0f7c452415382a627ca1cec15313e6246448b8c6b01b60e74571919510ca46f48ae8131027229121cec1f5255e546c47188e1256d0d860fa839c82eb05d40a98919122e53ac4f941ab87d206aa0bac0db148e0ebc523815313e605d41b08add10ca46f406d83b515aa0f2cb208ae2879714fc481843327a246941c28f38876b291c0a989f302ea218c8f689171232159c57183b502a627cc8e28917123206ec8e1942b0796058456443b581b605d443291bd07b90d860a989f302ea21948de886323da036c1b08ae30ba60ed40e083dd826204e457643b581b604cc2af83df07d607241c880cb287e2baa1b0c15313e64c140a48f23291611143aa8ad515da036c0a989f302ea219c41c8871011a12bc8d78c4715920ee4545417581b6) (q (ReplayFast.packedGroup 6 0x3dfc6cd82cb2081265629683dc9327350469e82b31a8d26461598d8892ff264c0bb897e85570aac16e498b9b3636c41568dcc93130ab46dd49878576381a4c2cd9b056635fa4b3c207104e0f2a00fc01f1b491ac635689668ab31564358497986b60702209c41303810b3616682bb05663f42166cf83059a416a1aed09906ba3702014c02905b925de39b872905cd17a63c585e90f2125d618081a0880b4cf4202438b844e0e2a377c27d0ddd25c698a82dc875b00b41d646958d2a01ba4b7c1f90031027e1ac809e92d700442a945fd842e17f206dc0eb01b5259e153806e85bb53d416e49238a3606f2454c2190e96136a447c51b0ba1215e40e88a88c5f1b8431746ef8dde01ba428c06f111d21361fe90b09087214442b88511086213442284330bae46e407c96108def1bdc49145e98efa17a24b1d1b71d5d257e2a9878c85cf34e4173495192a20b724aec1f92c81255612b8cc692a753d44a8c72f05c9252601f897309c1250e158835b29e92506030802292731b74270493583fa444a0acc15920fd24ce02780cc925f15ac117492b84420b9a494c56b24cd0cf6494833d058a40ea494c33d1e120b2c7694925815a085c06685691d89248e23389198d0a5022129cc8f1926094c646491781ae1cf248ac81d05b1244628787930e7d243e6fd82c71b71242e37284e08fe7012c3f98a06920f1a1460945fd8cae17f20bac3df02e9240e183811c91fb013449448f79e7635b41658edc91d341946d184c520bd0276237809c91cf3f6423b8cba83170efc1e0818b05291bfe2f186fe91c756e48c048d9983623641318f9091c31d3c26748df872e0e5418948dd8ae2160c0cc48db8216082246cc265183523567878d6d01f638620dcc1ad0ef2079407680e70371234e07f8d5a837314d40dc481b8b36477a371cb05138115ae6bd8b2f01f236e2101c345045505ee101817b0e1657e2240c30508b90ede33484da875b18ac23b881a816b0a8405a41db89022db20bcc6e303b605e458541db83b60edc0fb83ad171113261f1805883b72cdc37181c3099207e4b20908307be49fc200856b104a21c45b681db16c523462a985030f1d13263cd84c8919f061403e80890a6519b66d584448993588402c866d07be2c6c2648b348cdb0f8c0c742a9855219b2338c2a90ce100a6154802881b72f7406d48cd855230d2245c48b01b5198633080da813f027c06d418f831e036a463cf9501b5115e22b80da916f3c9406d48b39ad6036a037c06f01b522be69a80da91530aa45d2462f8c5e036a453c2a92ba91bbe15486ee914b0aa474d4899855239da244c2a90911225e1548f5e911f3a3c06d46238c46036a310c62101b5186e30d80da9113544406d48698552233a42fc2a9177921761548a3c909f322c06d483f9996036a41dc2a91b2d20ae5d580da904f0aa4931481d8552243a1a6c2a90699205615496aa8ffb0aa490f47f7855247e238dc2a90e351f96a1e80da8fc70aa4a5e47e185521fda3edc2a9216d1f5e76f80da8f9f0aa45a347ab85523b923d4c96301b51e9e3fe80da86b70aa41ad479985523ada30ec2a90c391dee3bd80da8b1b163406d47978552575a3cacc0f01b51ddeadd80da8eeb0aa4aa0477385524b423b7d4a301b51d9615488ae8ec30aa48c24757855248123a0c2a924010da615483688e430aa48fb45038a06036a368c6d101b50b6e16d80da8443088406d4713855248aa16cc2d901b50b5616a80da85af0b5c06d42a38546036a150c2a101b50a9615280da84530aa4114422b855208aa1acc35901b50d4e1a980da86830d0406d46dd8dba036a153c2a9054d0b9e17380da8dc31b8406d42238446036a36bc6d701b5089611280da85bb0b7406d435186a2036a388c76f01b51b9637280da8dff05a49cb416582ca036a37ecf6b0eba580a379c343044d1bc62b692c48dcf286406d431187be0c42371ca850ef225c4b0e81470282321a36dc77901ce03b400886d38a6a587234ac27d0d2a106436946d5858e380a369c2a90382596c5a346bd8cf60ddc74a82b91aa91ade1bb8d528d2b0aa4467800b0ce22792160c695044e01bc06d82c10d370b2c1628f908d2b01bc06d82c10596089c162869508323b4a160c06f01b6089cab28227058201bc06d8d3929ea1ab474d841920f10b0603780db05821a54113806f01b653d469c86ad1f5e106474d469580de036c11395648d1b1974696467d9aca0b1c6b8467b8cf636bc1568d988cf70b1415c90288a93152416282ad18b119d633a82c5057240aa33acdb1055a366a339cd1919ba0ae46344671921e3b5a2a4cc5b0572334a113c06f01b65944aa082271ac6106c1584439973210e484b8889055e3a642a0904a887310e42a488d48cdb5aac0e04277a48a09da2fec6b309b5001e00385fc8acf001c2b34661800e1ada0b2c00702c918de00388148757001c1d5462f800e26720d1c007034511fe003847e88bb001c22e4623800e3ed2310c0070de5186e00386e28c2b001c5fb460d800e510a302c00711d117a600393668bcf001c97d45bb800e4f3a2dbc0072da516d600394c88b27001c580458d800e43122b6c0072d1115a600388b28acb001c9ff4129800e04a22b0c00722b1157e003868c8aaf001c9d14553800e4dba29ac007252d14ce00392188a37001c8e144a9800e) (ReplayFast.packedGroup 6 0x7e4b3a80070b5617eca3285df059a084c4d9895d149e05fc29a837d0716226c19d813ba9ae1a5409d438b90d61b9491295488677084c29a8007028225744b281f91366030c2d585fb28ca2d5444d84a50a5a04f40fc89b3274a050c2d585fb02f21794924833b0042422c8388379213d0df60fc8143000e293c0a0895d12ca2c1c4d7433b94a20cea166c143059a0b9a19dc33112fe265a166c01103f259d400385ab0bf6519437282cd02c20ee42c691d9269a051c5238534859b58843c381f91cf20c820a1c0070b5607e42fd94650bbe050c00882cd2cea1b940de81c112de17240a3817f1136162c2c681e9077d0c861be83211fa60de47d3432187060dd486d42cd83f216ac2fd8007028628b44bc955b077206f40d8890d103a2b34159c2b310e9050e0fc8f63000e050c00883bf059a09244b742cd92ba16ac0fc85fb0286519400383bf02c20b34b3a81c10022051c0a089650a6a0184b2c889b17ce5522166c1f90286001c17b82f305da0b34527802106761da40de82e507164db218fcd21117e347a166c143077e001a0a1c007077209f40a1955b03d20bdc1768acd05990b0e61c8c3d0e0a30ea0a1c007002209f41398289028607a40fc9349028e161c4ae85ab0bf651940de896f05ca06c444d965910ad050e003801104e60a24b31896e800f00444b785ab03f217ec0088007149e19b418f87c3028e5194009815f028650ec44d85e7145a14b419082c313720b6c47049b98f1e00842e5877d08fa13fc55e8b588f87004400c8143145a1b947b1431f83f20044527895d2c421e1cb3a853513720c7c5419548863f07e40088a4f000e16ac2fd866d0f8659d44dc9465028e179c1618535113614b418f82ef2c5e13fa18fc7c3149e051caf7831f2c411f0e00881f90b56050c4b74007ac42001c3c381f90b5625bc17381430f852946196832f135d238647088fe800f001c470ca4f03f239e44708bc7031a06f2003c1f911fe06f4527814703f206c49b680072491293e0fc81c09337084c10b81a092ab25544cd4a4791362eca51cd06d06f241e244dc01508d2226c2964139811a4a7409c49e98c6e527401149c78f0e0b9a1a3c9e9138d0d061a3834114361dd451c4a458c120a9a51cc347068228e450d4a3d8c6e3e8a30ac1ad0c2928e63f088151279288eae689ae8e931d244b5812f0ebd28862ba85732709287e10482069437286c3988a1f0682286650c913e943f0d04397c7390e5e0f7250dc34105361ce41ee4a199fc60b2c7004a15921a06fa509c9532ac1284612e8f6893e727cc7f9825519b527ce1318257197d25564aa901904aa34724aac26312a927b613182571999266e4cd8fce93870bb4172499b9ee20974659434b86963f1a4c5c00b045526167f58f7b04ba32f219dc3bf06760f124a1cc31166524265298a5f07de2bd2380c2ef05c91af66718db32126424471d863321191ade7c893311fe90afe15f888b058a0b2c5e146b185da1c02311c909173d13ae4ac84eb06b60b6a275c9590b8e13ac3c781e92d2913ae4ac877309d50b0631185370582193449346958a6e14eca6b46238582585c29b8b550b8e1c422b7c1e9248513ae2e3878e882300c426284eb17dd0b863948f66858317240df82130b8e14ec29b85790ade00fc17084a5264e1904389875f0c461e3a0fbc2c10f0e0ab4367806f03ee0a9c4f8434b930a0ae44cd41f7855a0b043c281b1096e00740de81f729b224141608787171601ba159c9f31f060b2c15942c1855a1b3c03782c106862e4446682dd071206c425b88a503ee0d2c3c1967086970d0c20842c180de0d2c5c882c105ba0afc212c8270f0655921a5c2a927310ab603782ad0d5a1094154834b1ece229420a89c286970d2c212c2ad084a1ac40058eb0884b109433dc69b00dd0afe15f888a884b109415686ad00de229420c86952ac91096113806f2aca01bc113841906790e2694381bf06d3172441342ad93da0b741c4806f0ee60da4212867b055a1adc037842513da0e2416e877306d20b1435e4425855a27b416e838900de1dcc0e0905708324102156c9ed05ba0e240378773038210944a182ad158d250e21289ed05ba0e24037877306d21af46d9436986d201ba212c06f13da0b741c4877305720abc212836917290e2603789ed128627b403782dd0fee2d5421c8b49038207ec4e080bd00de00a41c4898a86ab0d547088a11055e421a508c3551bad28264c982cb1c4127ce43a82b9056527c6ab0806e93db0aa4037834313d927be4f782b505723a224f7ce9905963a024f6c2272ac127a678f82af058a412a4e3cf1f055a36824c4cda513123782159c8751b3e0acc6c142bf972e0afc5c749c3a1f237641658fba8d37270c34d9024938736c46e682bf1afd269e384913c923f413448f908e87e7269c1f982b90566363202ec42100ba36f24dec2a905b9099e1338a7c930b26146e649b9a87614d220dc1c12cb61dcc3c742a98686106c03782a9137226ee32389b693730aa420d806f136a106c103806e936f26cc11549b58d5a22924d8cefd1e760acc76e42a993620d0c20d82a900dd26ce01f81c09363106c1e5806e92831f6c2e847018afa15e429e8940859b0b3438049a39bf60ae4832499d838206f401c851a932327c44c9487f8c8e00fc115401f90fe007c15c89909337)))) (q (q (ReplayFast.packedGroup 6 0x1c407b8de3014a1a34375803508e22a9c588914103ce34543e581f51e7d079e01384772266489c3ab84bf230d00d634686eb08e20d7c20c91b108de0ac46f18e5900e244ec28c852308a22ab4059885316d234542ea92f50bda1ec431e886703ce07d44178757259628dc51391330b621f8401a914a8dd7378c1af8e59083201c433e913b04e22c44237849d1a2a1ff431e92f48d1b424c038913b08a23454132868d228111c613690f288331064536901088333cfc20c82e708e20e2c879447188e2378c0888d15004e424c12c835f1cb20b9c20c80710c7a253c2378a6f0f6518f63d887bb19e511c620c835f07f6046a22fc63d11510cde546833688333cfc8a084190dd6345220cd09306be396430187f90f6a1fd43dd825b01ee378c1738027014a4bd477f846f2266489c060c4bf01810d7e3db913a86732f9c0e0407188320c74038835f08e20ce2038c45f22660d7c68a8a8b229a450439c8723212645240388e590f6f042c79f445f88be44ea238c9970561117e53c8525229a489c4cf435f86820d7c228c1111e7d0d7e1af873d07f71e24173435f94da0ce653c901108a2345419c91332ae60d048a0909304b6194c1af870301ee0b9c3ab8b73151d0ce680884511a2a1edc541914108a2345484983391cb20414084890305610ce631584511a2a1c0c07b804d0c060ce422f87f907f61f1c89d81111bc611c444d47b79296404422887891a291c768c38337000a509c407445188a2096412e90930e3a4502228c35f14f21edc228846f0fe644cc913913b229a267e39c82e69297453439a82e68fe71c0c07b83ad152e45023dbc02d00561fca228c04b06be1c0c07b80730f6e21842289141075a252c3f9d13324863f12228c4510e3b1cd48a6445181ee424c3f9871c86bf0d7c173870301ee11445498d15152e45044cf826d151a404254bd13b15171ccc8a6499f952634541af82b1212629e4335829905fe396408d8525229a489c4cf8a8a95273cfc375c111227511461af8de321261c0c2288d1504de0a1c80891410dd62a3e72c81051e7d11466f1822306be24ac53c80f721e60a141369141202211445dc4a8da2820eb4b0b91328e3b452438e914c88a311bc23b845122652a2e899807122912a0e0878f3e94f3147c89d4a1b84b2286a537c28521e529b618082b094d730b4a2691cc94370bfc80845fb8ee61e1cab2457b8022136a1dbc57b076d14ae2fd852a88330d0484944138832104a4c3ca1b05cd259602c896520d60b446d649658572261a46cc5530f1d1c4e153800b0e25097e684908701fe375a118c25f04623db2236c8d912c90656ab5846d032a32ba236c26308d9298e6828cff098a3172498c2831261293e05283e091c7293c8bd91790e0e42d21f0c02f11c5078e2f181ad07c2078a529c7412c2e137a528c1910781293e8bf90b90e0a1c2c85d49a3807e030a388c6130c16154c38848978aea5182336c2e7112e07f433641ff83fe017a336c1ff00be26cc225d4dd038107fe0ff844a86bb19b41ae4807858a381215dc80713460b4415d8da2948f05ec0bc48d39912234c74f49418e8225024f6cc11189a30343828c14937b1d6c3ae84da93130b14633486b858e0b4462d4853822e2b3a34dc7330a6119f684991410e1245222adc9891e363c82209c2a900de2cec03782a906d20cf40de81b112290da61b48f3f1e260b146b8436986d20b4433e43699e120b246b441fb96aa21ac91241a580de1a6c1ad81a506d206fa0d2c413055a1a6c113806f06b61e1c15481c10832007442981fb2c2e25cc390855b087223ec004803b138219d40d480f5047a0692209c69b00de0d6c209469b93da0aa403789bd06d206f420c869a945b1e0c2e843698b9e170c1b449ed85520b9a481c9030e7926e601d8972934b0a842b6499f8e4625824cbc2ff023525fe5688ccf0e0a27b4770495d92ba26921dbc5790a760eda4bccdfb1bf21c146fe496f8b3630aa4b3cadf21fd25966819595195d25762cd817490af215c2cb436385d20d8a493c289067523867ee87051fbd120618384809137029406948898a6e249a43ac631098a1b1442bd2130005187e057805b0c3d1f0e0188631098a485a346c2710d191a5615491b28cdb19b470382c71bd119b616482c522990e561ca83f88bf717ec75583811f5117ee1bb83751d19179e18e82e68b8f16ec306438b850a1ff2097c75d0eb604bc26d437d8ad20eca19dc34114590b3644486e5281907e682a82b51bcd05fe73a875f1df6307209dc005265d017e0fc800700be04ec0de94d5035e4764008814702870cfc0a9413b83f2177c0de81c12cb617243e7896680bf07e40de805f028607e42e781b103821f3c466405f8286001c2d581f90bf651942ef967500be04ec5278147028205fc0088023113606f42e4899f121904ee43581bd0dca55240e0936d05ce1544912405f828651940fc805f027622dc37295488277001c0fc93a5059a2b341dc8161002259d42d585fb28ca177c09d858d23b24d340a38535113659cc2c5413b82860b9c02fc2cd002225749d281f92cea16ac2fd94651366293c1c585351136017c0fc89b3000e49241dc8acc80bf51942d581f90bf6001c0a0895d12ca26cc0618b55094a05fc9d2814302f2177c09d878f159a171c02f8ba92cc504ee2ef813a859b) (q (ReplayFast.packedGroup 6 0x1e3204ac09500bd1bf617f82dc8bd7426c78545d3a8ba017a11acd111a360f1c11a45b99c96075c793405f80be16e43e38b3e80bf007437e85b9167e017cb498a0c8b731bf42dc83eb07be174c9528b3c8ba716e437e9693141a4c143aa9485168516e637e8a670ba628340d68947168616e443788290bd60fa457c939d01ce03b49fe8b3d0ada06fa2f5d1a10df916e62dc8b428ba7561459e85d30b1e17ac43788290dfa4e941f391a08f8f51bc53343658b320d923e2c2fb060e40c41e4908e8f8317d40de47b7828a053430a46fd803a2c4a077c6fd27ea168c95d879109ae2752074c77901de587407485348f6707a417347ab909a456a1b2c3df06c91bce2fa8d188ddf1314375c4771bc11b9e68784c518bd1b2e01d82e68d8b1b7417346258c4a179a346ccb921311a061ba90e08cfb00344b1467b85420b721dec01d0ef206b49ce83bc8c7b00741ca968a88bb06b422e462587060e0476645e79fde3f2c1c28e928b7b039c15091ba8b6337a4b4280ff1a3114b638c82b0828707f40a14529803a0ef220bc2c905a20b9c292922721321ccc1b4811102161af21a1c4170686001a238c15f2479114600e81bd107e1b940e0954910a25134a0f879a883b06b40df4415882a271cab24415882a1eac0058671082a1e1c5294415883a2792209c213042e05ca1aac17d037d0b7e00880130016536429942ada21244442628dd08553051c0a080db0c6e527429a41f783ee001a113c757137655220fbd1470e0a453a0d2c189127605f493a406f858a0b24003401d80de00740d282a90ce20b7c05881bd082a07dc11342a9803a27c437981a5803a01bc4f2801d00de19c400588692ac9007615484130cf6104c154806f1dea0ab40d2835b0d9e1e1c00e82a706a910664358cea882f105c71a8dde882f0b444874343a1560b146fd4227855201bc1a1822705350fb63c78773037d0e3e6f082c908550dee4c98991057228221afc4b71d490cde54f83eb1475096e56683f9056507ae0ad802282e705ccab086e682e71b9caae81eb0dce05cc108c5f5040d07ae36c8739034105ce3cd86e702e61b9c16e841703ed079e2d6809508c6157c2524125824a0dec75e41b5825e0efa092c1251d160ddc7d3412587023aa2083cfb3070243ba069c62d04ae1a02050cdf705724182038d0690572381201ac69d0caa16f436240279b220af47f84007800e4524013830505f20ac2013d12900e2009c01a80a11e7e07ac5114071814245343cd800722921c8c89d4047814a0134b1b8602804f009c003914907e2009c8498e5901f6378a013c1e7000e45240238de301f23cfc68a807104fe009c8794071800e1c048a4404785f63962013c1910789001e89d80472126009c68a80d321e6009c68a80472126001c03886e9020e0a14136867d2022281c922880b066d041e00380351331034e07f8de281830bfc15840a1a29a104c8794027808e0ac40239093000e01c40508de30182404432a90f301a63964ad380fb014a1fd43dd802681a700d402780d2818301c46f1803b008e424c00386e9006a09bc94286cb08de12448a0867d226618acad588611026272417f8e58814301c4050828321e50286b078070808f3cfc0f3914d0bea1ce43cd4027804e01c2003c0071e7d009e05f8003006212fcac69132800f009c89d834104a200d401380a103ce0cec0608e5900e20b54828920910061e9401d82130dd2041c02380532022195411d838d000e0ef487940078322001c03f87c0820f146c41140a1804e01c4050810705aa4142083c027018239640508d151bc6482440287bf19e50286128803504b5009e8798071004e34544988071018239648498de301f6009c68a80a10dd200d432091410cfa562c808805301a7189479f40a184a2583a013c0c11cb2424c6f180fb05620944038804904ca096401390f32282404432082fd014208a47618251018239646f180a500e201bc06983970369034e89480351196433c10881250f421f1406981c3144503060838d150182424c50d82b0818301c40838251018243cc1af864106821a4a1afc03500e21bbc19d8d1505e64044025835f1bc6184c17682f720a244a435080a7053e200c3d2823b071a0e3c86792c7018503060838d1522820974060410780e2094401a803b2d8e041c879435f8caa0306179901080e3179c84989c31cb23f146f182e705ca44ec03880c11a2a1cdc02480f9005e029401a82e92022095447e95a909c61fe43da807308de14b425f80c881830b9c1f6807185ca0b9c7e291410182095c03840c1818244cc8a08de305ca0b9c1af8d1508ee4bd43d792452b5201c21afc2e505ce0ba47e291411bc600bc1738035202256a43fa87eb277e079c49390f281834504173803521e6030468a8491051228fc79f40c19f8a0b9c01a826301821ebc3d892450fd656a45e9901104e6096e19d81e785524532060cfc504c6378c07c8049005e01cc2378035014a079c80895a911fa1fd427187eb0f762f4c4c380c11329079e17282e905cd03562378be680e30ba48084035806a1fc489d403585ce424c01a901100e2096412d8d150f124502038c35f1cb2013420c91492b521fd43fc87bb0f6a1f1c89d84511a2a44ec1af8e5900e203dc6f18117014a009c97a968301aa11bc27180c10a5100d61af8e592126) (ReplayFast.packedGroup 6 0x412a1bfc37f0873191c356871286ff01643c1888b1722209a192cb8117060164114c783104d076e37187fd0d1a1b8c22d81db10f21b8426b87fd0fee06a443d841511660b7448e8b3b1732191c3c184d303a208240db889908720c9474e837f20de08a439083b920f10c961928329101d21ee2fa968701fe35a243cc6e303b606a415880ad082a19c63ed878e83b71b8c0d481db056202b43ed82e708b621e430486190ce20fb43c7841b03a217d410488990ebd21e637181a903b61e7c15841db8dc606a40ed88b305b9076e37187fd03b61fde60380ff1735076e371845b0c8e1ff443d891d10f23bec45787870d52076c3718db3017a4d8c3fb81b716aa10e45a441db8dc60c9419480ff1ad217d40ed48af90f6279243cc7fd10f2116a43dc6e308b61ff47b388798e5a1a323fec1a919c6317c16482af000e22cc66b479f815a0a9a370c4d70e521cb437045178a2e017a38ed42300bd1b8628b89d100bd1b662fa879a8d831c1468b90132c3e44d21d6cc971e7a11dc79c438f99c6272c84843498c4e1b0201ac6d90e5a001c39187390e060b9c1c783ad0dc61b8401a834921224254272c69d0c4e1e7c436434981fe37846f286270d3a0d2201ac70319c6344c68b86270ca61a7438e8043006a22bc23795ab09ca21e201ac6270e0612fc01a471d9a2e189c3738034875b1c0c07b851f0a4a489c02f89c1138a0eb46718c5f1a1e1b9c018871c875b012c3379091075a4232337c66f2b4919fe6ee83ad1bc10e3e36c872d0e720b9c0038723071e19fc02f82c908ee1ff428f8417244e3772164cce30592317a3fec6e30e721cb4003838f08ee1ff407f880b1bb91ff6405908c8cff001c1c786270e0611bc29286e310161b84329867f10f221ec922887310da338c6878c5f1302345a370ccc51fee03fc6c846d9935a0d0437086d90ffa046c26688b3815a207243fcb910ba11b661a086e10236245c38b83f0813f1b6404f86dd12c20ac2370c3410dc6116e688845b211d173e6728db501f238f2293c11d11aa1b8a222c3b3143509ee18182dc831b545c37141438382050c4d981bd0b9e5a54924878e828706f443f876f028607340e0818d022e09ec06e84450f360f1479a427b82860b740de887f0ede06340e088b306c64bdc3718b07066e077e3cd8a90822f045c13d418d837a07340e080390a3621fc173876f0286170c2e492f710a21e6c0ef858d00a206342a7844a83bf0efc50d890d220d050e0de887f119a0b9c0a186e1037a070401c82e7035e07fc2258c7b0b4647cc37289c7069e4aea0a1c1bd10fe233416e81b103fe51bc0e0814306c622cc0ef81212c2a149c1e2869924a6065451141df8dc6077c58380f50a1e58e45528336916722cc181827a86c70d8c17f827b83be1b8a129c3c511fd050e0e681bd10fe06bc0048143119a1724a3781b103fe1b8c16e85df03be0c0c58380f105fe0b9c0e68a4504f616a419b898f04a529162c68a1a919b07044d99695248e26cc0ff864d2c06112a43fc1b1038223344d9887f045629141584a5d809611ce329825708e528e62bb85691d4d150676091310a8245124e5c4772119271668b913508ee450a4e0ccc5201a11dc80749ad894626b402f49af8a4a017a0fdd1f303f50c7e18f8d1c931b28e4843497d88ee017a4aec81d11930a9c73a878e86ab057c28d835503791ede0f483c48dc71b8c4c689cb1382257446487b714ba297c3ec495d94be25f44d78a5d12ba27124e5ca5f12fa272c52e93fd1389297e371898d119206e2371ca5d138a26bc1f58a5f12fa272c1ef9485254a1b8a52ec9af03fe25f4b498a5c94c31b941734a5fad2626ba52ed46f1319296eb4d805e94b3020402f446188c2017a52bc2a305c5294e2d4805e94a30f7c87c4a49a776017a521c021037d11e618382fb05b90b0629b85c50b920b04a2281bd0bea042c23c46238fe6188a51fc28f0a5128de1a084cd87e21cf200ec01d099906d600e81b494570074528425b803a096a1cac01d0729242600e8908942b007450a4a1f803a287a4d7c01d135d250e00e8942831700740c548db803a236a511c01d1781286e00e8acc866f007419b4239803a08e2506c01d1485243600e890c8fb300743ec498f803a263a489c01d12250d3600e834c94130074b024a05803a57ea501c01d23e9280600e934c877f00741df433b803a0cea104c01d041127fe00e8af693fb007458f49fb803a2c524f8c01d14ad276e00e8b1c93ab007458c49cf803a2c8a4e4c01d1641270e00e8b24933f00744fe4999803a2a524cbc01d14b1265600e8af0932700745964963803a27fa4a5c01d164d251e00e8b2a927f0074515493b803a2a7a493c01d13f5244600e8a02921f00745004903803a281247ec01d13b50f1600e83c48f3700743cd48cb803a24fa463c01d14bd226e00e8a5c90d300745244853803a296a426c01d14c120fe00e89ce87f300741fc4823803a2ce2409c01d1661203e00e8b288e57007459b46fb803a2cca287c6fb06822444287880f0e4e1c5439580d70bee15cc27b85cd137e17ec0df480f8f260d04a5243c1803a0f02405d61705cd1ff6b0b82dc8db31b64b0b89868fe714dc16092248fab06bc8db40918122017a256c4ad28221c143ea47f18946017a3e5c5cd118e173426f84dd244a1ce445b47c78b96))) (q (ReplayFast.packedGroup 6 0x26d2069c0b7003e076c4d6811903ea1a5402c402780ea04cc05b8027132203e437181db2aba04549bc40b780ea04cc00f802703b60bb4179847905ee0fcc15980d3021a1b8c19d80bd016e0ad40fc904b117224dc145834a816f094405b91d1106e3efc7c08f6f08521a8402586552b621fd43d0812307b23e940f0885b0e8a0dca0f0c635236e3f22069c02703b60bb4aae407583b607846a382f303b607846a382ed1b3a007c6ee80271b0218e41058429026620dc6c8804b04aa08046f084770ca60bec6f295b1129a1a843fa87f90ff620bc42d87b510c2230403a80d30ec65342100c1db03c2351c1008203067508060868dde83c3007c6ee813303b6078407b833b0402017c23b82031bc108060ed81e101ee0cec237820104070a2c6e6420183b6078407b833b02663784100882d248a21b46c882731b99080601681db0266007c01382c91bba36040f080f7067637841008de70c860dfc0658eb9097e3ec477d84890d5619b2100c2511b9a09cc6c8959f0fea1fec417886111821d6406941e183b61b8c12d86e30196046400f89ad0dc637a40ed81f50d2a3732016c02707ba009c09981db005a080c17286e301f20bb42ac402d85921c4c01682c903b6078429183450d31078601382e506be076a016c01f004e001c01682e50266076c100847700be0784108852306bd096e08a8d6883c3009c1008133003e001c016847700be0b9416481db0e420ba415e402d9bba0b3c7df4027803e076c0168027064900b60ed81e1067609f46e6402783b60c7410d80270d7207841698809112a04cc12d8d910096007c6ee802d01ee04346a3826b1bc219fc23b825d00e61ebc92295a90e1d09ae0ed8115050226ea0f0c1db0266096c0f087e3003e076c4d6826b067609f480090f10dc602f445c90ec84d703dc0868e531cae3bfc71741e18266096c00f81db01f21b8c1a4826b135a04541c38eeb01f22ee40f0438783b61b8c00f838713590d2601381db06730d14ab740278592009c38942bd85da1b8c15e80f92c3e38ba013c01f04d626b4013825b0266076c1a4805f0a461b8c1768339057a03e405e8e53117238ba1a4c26b004e076c099801f069237741d683e58dc603e41768e52875b007c4d681db070f04541d64349803e09ac42e8027000e04cc0ed84770dde378415e851d16920d1440a87e10a810af637180f905da395a135c1db04d61cdc39a913e84d7076c140833b003e1c4c14086990b2a148c2d491fe804f076c01382810676190415d8115136d009e00f800704d6096c01381332c3e0e1a135cddd057a412a12dc1db04d60ba419d825b069204543ff4387a09e0af46f0434983b6007c192c7e31359096e0ed826b0ee904ce19281331306007c0ed87e304b50c96099898303b60cec13e8cfa82670c9462f801f03b6001c37382e9198a0e1c68983e504a20bbc09986c11a2e1fd434e88730691096e12d89ac87cb076c00f8c5f000e0e1c4d6825b06750e1e0ed82cf19620a0419d8d1104b7045464b413385da567c63b401f83b6007c09986e30422096c3d682ed0d8e1bcc1bd425b8422096c6ef8de90bea35a21afc6e306730bb4363837b0bea37a212dc1330dc603e419c825a869b17d414d43398422076c09986e305da1b1c1bd85f51cb5096e00f8007057a08445fe82bb0bea2592108c1db06821c4a099c1db068204ca101c115079504ce00f81db0266010402181c1022a0f72099c01f03b6080c099922508a6113ca2581730c1219c445281152439080e00f81db0266080c08a840f244e0f72101d6750672585c822413380b258543cd401f83b61914164801f0a6e0d7c10882031df6096c20986a9069a51d402c8787026648421a6d51b022a557212dc1db04220d143ab420384220d7c00f864503b6111c101817284230b240ed833b06be007c29b86452c2e05cc209871b0f323bec35586a9035a479412d834d070e0bdc1d483b92ac2287c108955c870f260c37186c713220dfc07c8acf1b3a17d41f2435f803e19140ed82c92bb6135c29b80590f0630a4413401f8c8a007c9128453089a002c1af437b9a220c8e1bf8e5483f33fc415a8d90803f0b2432281db08de0c8c26b848f10be187477d95db271e599c5aa801f0aa61aac44289830012002c01284130ba207e46c083870dc60cec07c825106f63b6417981d11ede03d4436804b0a121fe410487b502de01d21c3c1db022a3b620fcc1db2bb6105c6ac81db2bb655843c3838703f119b63718acf0d8e134e2fa9560882f27bc15a838720aa1e1cab04413973a2fcc15a8bcc86ff03e46ef435f903a05ca191c2c9064601643cd8059087a13540ed8935067616a42ef86cf0f06104c1bf888f06be0eec40e828102e50dfe2bc853b0abe129a191c2c90c8a076caed8b552ab90b261a081da855f129402f41db83b60abc00382c906460dfc02f84d306ba19b4b0c84170e661bac6ee466d8cda0abc370c79b06b919b6157866d03b5134e1578342871747a43c7437f855e1fdc19189ad05ce0e2c77a432390160abe1bf82dd0dc21ff45ea87fd00be0dfc191855b071e134c23b82ae8ffb1b843fbc1db0a4a1c82191c6e10e52076c19187218a461c4e3cd805886471b841bf81db0646042c59d432386fe1b8439482dd162e0c8c18a42af98be0abc66b46e186fe247a269cddd055e) (q (ReplayFast.packedGroup 6 0x1b2c4cd8185250e14cc3c7807d0c9608aa037c3e3003a081403786ad054e02c43a0801d07c61e0c4dc82bf10fd01be00e82dd13720f8a016c5c50fe61362014c01d00de028431d81cd00521b343938729005a1a1426d85e90e9617ec038801f01de0a145ca82c51ba101c63cb828f04d100b6050806f00520074393863b2aca089c4f24029803a01c4014806f003a05fc03780a10c761ab40168efa80e300740cd807103fa1e6cab2419b80de028400e8797050a00b400f8f670ce9027e251805f013e339a0bfcb91057e1092050c0a101df007415f806f05ba2e4421240a180de191c07780a107c5054e0e781d281df01bc0a989b900de00b400e855b1ece1ae400f80ef2cda1cb4403415380de00b402f821b003a054c23b817f033632dc2a48f670e5a33bc1628c68833726e4037417f80de26e400f415380de26e4037802d2c2e007400f83471ece03bc3968df7058a0daa077c06f0d5a00743cf811a80df01c400e815300be05fc17383e52c2e03bc037417f80e207f400e835d06861ccc3cd415380e207f400e835d02a614943cd4153803a0b9c06481530f2e0ac408d80ad0fb623220a9c07103fa054c00e86e082a700741738525099a046c049960e81df11dc1a1811107b2007a064c5a5107501c600e81cd00e2050c0de89b3035e16d40a940a18126229a038c33d003b007403880a114261e6cab040a1803a01c4aae84d3003a081c038c01d0682079c0e0820310fa191c038833b0eae04540ed80c921923bea038c20303ce07041a28281014201c43c385f50be64b14077407181420a04101864710fa079c0df81af0362170c9438341003a08a403885850b0e1e2c10991ad033605fa114c0a10502080c43e82290b52585c25242298502080c43e801d00e3017cb0b8071003d028613e8281068a080c43e801f03ce06fc0d681c1003a082444c943904522bbc02f826700e3028403884770ce5099e1a0879a84532d5491284d72435080e0f381c1250e0d0400e82bb0f1a0dfc08a85f506761f64140827d2c2e2bbc47941e7868200743b987cf2cb60d6c11482ba8233135c9c740ef90fa007406483f32449032625182b900bd00763a0801d0192080c3c18a19003a080c3c287830fb6006c005928706821dfc17782ed0efa085c08c81e703fe053c3b280ee83cf0cec00d800b06822b3c28284d71d6a4b0c29881e7029d080e064801d0682596c101879b0535080e1a683dc819300741a092872cb61dcc06482292c2e080c1a2881484531b643c840c9803a0d6c943401d870e10e41c386ad114a0bb419c82cb0452085c17581e30412233c19c8229070e1ab445282ed05d6078c17482ef06820b2c10b83570f160d7c064838906b200740db86df052e099c1d6855f0d350d7e1a08a0886af0e1c17683390dc61e1c1af8357174e03e45d1435786ae0e1e19c82290f1a0e1c397879a870f1e3c1f6877303621f6444c895c86730d14165c33b070e1ab408c88a5021e007c19c80c917420b2c5e8438786761e3c1c381150fc20f72114c229067607f4209438788360f2a114c3450bbe0e1c20a80c909d608a4b0b8202882b17d4209c1bd038226d49b6877307950e1e2ef878d0f160d5e35683890c8622940db88890ba103261ee86ad071222940db85d10192309a168d17308ee45a2101c33b0502104c13f801f070e0d5c02f82d10405074e0e881d30951104e21f916c8573007c209835705723362209d1391bf20ae483143e387c6007a1f9d617070d0eb6309853b0ac90d7e00f8c69059632f2037c35f075a01bc84643e5885601bc36a8de087b310644358988875b0d7c03782d121490e1e19d827f0502128a1acc73906b10dfe089827f06750dae05090a70e623d9a1afcdb71be60b1c6ee43598a5e0bb41778a7c86af37c46328df90697128c4be43498a12017a192c6850d16035c46c431585460b720d1c7690076006c1b5893103450b4e1a0852d062905c69658bf5282605c2167c50f16b50b261f38a1b23220cda15ec79b049d0ad623285632cc60f02159cd891a7a180c6bc428b8fba28bc0468aae84e73cd4061873a84d7179c31284ca84bb1a3468c425b99f241dc07f8dca8487351407f8c72846316b402f4227922a262c16c42118cb6195c27e420b84621ada101c8c322c903265cf82cb06ad01d68428db119c23fd40648e38805b00b403a851f126a1e6a100c0030f7a1e94906888119fe41f48028a07221507e680591191ca234140648dd283c344148758379218101d603a81db868a00b408a81bd044e213a099cc811cc611dc738407580ea063a091c2131366248a05bc3c5016d034e004860708d6491c121824707820a6205bcb5d1a1501d61ae841506b64a22016c02d00ea242a04fd0a308ee42a203ac02d129223ea016c02d00ea51340df9617016e0d640698be72d2a1a3c04f40d380ea02f6925878e816f24d43cd80750f8e137203ac6e5008625ca016c213007600b42da9249042600b42da8c40805b00ec10981bd037e04440168eb109c2137492184b7012601e42b69224805b06f408782b1037e0d6c3724027a0f2373407f8cfa803f00b40ed8027003e01d408c90ee80eb007c05b807502661b8c07c8e4a803f009c05b80750266007c0ed80d30dc60cec1f280f9017a0a2c1398e2f1172395a069c02d004e076c0698119822a) (ReplayFast.packedGroup 6 0x14a2055c5cf015603f407f8d488157318407d8c7880e30074468406f80e202ac1e08b5500861934921827d04da030c91387f3042600a4094806f02a6120c07791c90fb214cc0e0810b056903be00e82d901ae0f0413e821313ee06a42df85c10b8603ba0d4c01d0b1a49842c9839f02d259d446d96ba82a7007436885a504262e1425383bb034a154c28189bd0afe187c447406f80e22d54021864d248609f406192270b4a1fcc109802900de06a40a98b8525260eec2a9888f01660ac20d4c79111ae066e8e481be82a704a43cd9227090604a403880ab0782193492182130a4a1c8c48c85530f1e47243ec406f808601c45aa80c30156489c2d280290afe17042e184a70f1e1e348e48a09037614940374107820e3c52094c5df00e22d54021864d248609f406192270b4a1fcc109802902a62e141dd81a50aa614cc094856c82a7177c038801d01560f040218b550186490c91385a50426066c0a985f52392596cb3a878f0b1a164a0cdc5df16aa489c2d28071003a02ac1e087f309060204b0a86e300521934921827d0426198494a9397073e16c40aec25b078e3dda038cb5502ba489c03892430c9a084c00e86870eb6136c281819b14ad057603884e7033619349138b55042600a400e89f724861a3c34386610aa628243c781a50f3607ec0ae81b71209057600e86d1015e12f407880af0b6d04a6057888e80e319345aa8213003a01c4330819b0052304c9214071833600a403892430f0e0a6409482b105fe0692094c0712392489c05581290bea0702094c79b0a4a1f62038c2130c9a010c913819b005201c444b81290f1e154c3328299248d04a600e80d70f36148c2fa87d10dc501c65aa80430c9a27dc1099227033600a400e815d01ae1e0c50481a90906498409380710bea04a408b40718052010c5aa92270c9a066c4fb815d0f06007406b8a0900e206a600e85a504262e14253862f08ca04ac01181b1120a02bc0d2c92f0237046c3714071803a035c5aa804313ee084c913848324c2049c038812980ae04a4011407196aa489c2419261003a0b6406b80430426066c0558029022e06940148b55244e16949c989f7033602ac109801d036e2414921951d0532004c03883a7048a18ba0d2d2c30412597c2dd415d93ee084c3c785c10efa154c267846324c2049c23192610b4a2e140d285f5022e015c0ae41a5856216945c284630f36149439186e30cd20bfc0d4825f131a0de412180fd19e1066e021864d248e056e00e81e882a714cc0e085f50775043e45f8f3081572d5491380430426140408780ab04fa246c29940ab8052010c3f98b55244e193408780ab13ee1d6c28085a50426054c0ce891b0b06056c01182b1003a4774152878112d6157c14c86630335054e0878153032f170c0df41538052084c02187f316aa489c280810f13ee02ac0cb82b10eb61694a6781530d662d640d241538052084c02187f316aa489c280810f13ee02ac0cb84ed04da06042d294cf039e120c0c9876d0c22066c158875b04a21694237801d0f0247742fa879b2a02168401a84bd0dc624140a98a15083e286c18f88d306ee41c407f8dc482a7054c0e89658839f1cf452341a595e626f20cdc73b11c605e20cbcb55244e084c2b3415d8562033408b40ab93ee1d6c2808213003a1b4416d87850a06157c231815d11ba47149d09453032e045c011826d015613d4334415d93ee1d6c109801d0a06118c28086d10abe1e1c16c82db0b4a0574109801d183240e46e080a703360d5493a419b983233bc12882991ffa064c475865f217505764fb875b0426007428185a50a021b442af8b8508c61e143c382d901ae0b6ca67846f02ba09b40c0819b0bc607b40f7858b0dc614bc32f855d03b20c4a0cdc3f914363ddc691915f1bde2ee480d415da99e067414c815d0cc60fe450d817922be1c248b14129825202bc077417f8c9a1fcc109801d01ae1e8c3c785c1034a154a087c14916a9041e65180ff1ae503be3c58a09120900a6014803d2bd601fc077818502820044b3a802281df00a401e95eb00fe032600885328163041c75940679fb60e0c8b8402980ce0324014801d016203bc3d983da81df019c01e80c908aa192449e40c980ce00a4064878f250e1df41738a0517250326014803d23921d6c9e481bf23ca124429540b180ce00a4173810f037a07048e4936c8143238412b901f0e0a4082040c39b0731019e9be8487092200f44ab802900ce1e1c8e496e90f0e4fd400e86d1002226f42d28537078a0f04049858d0dfe028410492611dce4e9c73f406780ce020404983c48103004400e83c10b1a16940508e1d24c20a2433d856880cf019c1e14071a58a4abca79406780ce4e6400e961501ae1e6a033c011003a16342d2853701423874028926102d215a405893f50f0647740f482dc805300f400e864d0fe62d54913958d00520b6c16c80670fae24c40408070816308242b040a18b7e17042e1806f176d01c661186e3003a0b6c0ac82130a6615b4057888f0f064452033c01d00520b6416d9227007a024c4b8402980ce00a2037c5e30bbe0822014c2b1244e2d5401e8213003a490c04089a50a650076037801d05620b9c1f1802900e202843c787db118a032416f40a180e201bc00e82e70992106c01487730fb217d41a1407180de0074173841b07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5402d805706da02045264123822e0c3c5838719003a088427981cd03e20d6c2ef85f102464bdc1608a452481123e1f881168613045c1868d67022e050c1cd8271000204dc083848f05fe1cb4073849f1e123bcc08b8309092d127e07f87091add1266471873b01cd0e6e1cd8ed305ce359c78483830f0e3c5a1cdc2e7000203fc6b48d5f1ace0e0c3c38d748003050c00082e7191a0e6c6b340018002126411bc2850fa100066538ca10562324c09b811700020c1c39981070e0e039a000cca10562324c64b8c55058a088411181370912327c38580e70e460d8c0838c8f046e14fc64b82c5117e2234274888319364914051959d097e00040028724846f1a7464b82c5117e22341a688831936491411b87c28933327c6498c9718aa0b1409b82d91922329c08b872d01ce1c24083830f092f0f24583416382c603d21cdcc9707061e1c652434b887204da08ec1cd02420474027899c84ef024c09041379eba04dc13b8489092e3b7479d83811cfa2814795413784ee09441cd84971dba04dc79d8c9d06960954776865d24de127a13bc4991dfa3cec1e484a11e1e3d2413b82f91eb109de24b8edd026e3d3c24c89b1043e1fa477e827705e23bb2250c49709320c740d08edd1e761e1c24f449d98961c321cdc49709320d041cd4137892e126416e849d100a1efc25084bf092e3b7424c8efd026e35b224ec499092e26c477e8f3b1ada029c14f86a1079212747ac44a1892e3b7479d838307023d6c8e48e7c893f0e0c7ad449b86ae294a24bc01d092e126c13f84991dfa0b6c7ab869f1ada029c3e192431e9d126e24d8f2a893b0be47a4449b89360d2c4d181c08937125c13e924286973d5464e834b1e9d125e0a1849705063caa24cc3350936039c1a08527092e050c00e830709310cd66b688f7066a0bb416b81e905de0d0419f8e191eae3d6407380f90d3a1c1464e8f55068a095c4188f4e866b23dc76e8d6d1e7612247878527092e09ec0a184791e9212747ac83fd0fd6203419a8f2b0e1249da24ec8551eaa0a3c795449b803a0b5416c8f0f092e3d5c0a1828715a5126616c828702f5125e5f48120892b0a6c073449394a617e2248c72705cd123e1f282b0891b1064073448984a2050a0bdc17b090f1cf40734485884a115a241c01d054101f60fe807c890306ec52441db868600a402f417987c6063c212879a811300f41a3407d94a605e200cc08900fa076c00c409b80a2162c04d82b4864b0c94073446facea1b4a1fdc72707f511ae11093b088cb10ac073437f86fe1d743c844638c920d320c6c33f0319114e10d858a88a3036c011444f863a050a0ccc23101220662226c34101cd111e1a980e68887490c1734441867e050a21fc01d067d07b623084fc82f3073c2fc417581ca046a073c72b08822da40bc8a270b36039c0ba8b0a81cf10fc0f681ad273a03b40738447002215b4395844116d20f7caf28b62887f111c0bc8a27002204c418e81ed035a11045b4843f273a110c07680e70ada1e6c0c7823308724fdc0414447883a07b2221c0f3273908b602f895b06790196329806500d608b2220d46f03d910fe20b81ec81ef118427c409981ee026204dc0f7013507c607b81f0887b03dc4d4443b81ee20021adc0f706b5025e07b8096887303dc29740f581ee03d213cc0f704f1082607b820882430484371411d823a1b8a15fc2bf0dc50aee15d86e2810f021c371442b935e1b8a049c0930dc501ee03d86e281230244371433f867e1b8a212c51f0dc5106e28386e28833144c371410b82161b8a08ac1150dc5043608686e282130424371411182221b8a089c1130dc5021604286e281cb039437141f583ea1b8a0fec1fd0dc50d461a886e280f301e437140dd81ba1b8a06fc0df0dc501de03b86e281b303643714105820a1b8a20bd2af0dc510562c8884288271b743e5415182a233ea207c01d08a10fce10b848087db007431743e585d20d8a1f1c35f081d011e07d804687bb17549c843db8682241a1ecc01d0c41063e00e818e8797007442843bb803a29821d7c01d0e210b3600e82cc875b007448543a792a625421cfc01d0edd0e7600e87e4873700741ce439986be13721c4c01d10550e1e00e87a886ff007428142b7803a0ada1b5c35f0f190d8600e877686bf0074372435d803a035a04dc46f01350d6e237853086b311bc2d7435788de11321a6c46f08a50d1e237844e868b11bc34c405f894e017a1a1c49f00bd0cf6250805e8677110402f43398a16017a18fc48f00bd0b7e248805e85a310ec02f42cb887a017a15fc51900bd0aee286805e8573124c02f4087810e017a15ac48700bd0a9e242805e854b120c02f429b8d1e017a049c09300bd0a5e343805e85131a0c02f42698886017a133c68900bd097e24c805e84af125c02f4245893a017a121c48d00bd08ae24d805e8453125402f407b80f6017a03fc07f00bd022e045805e844f169402f421b88ca017a103c46300bd08163b4892482cb00740b2420386c21b8a0f6c1ed0e5507ee2338f4c83df04c475f41ed950a05e4b498a2683cf08cc1d741db830a14ca0ecc2511e8a3c9c141826d050a00d20e9c2d11a65052e4c2814b04c630220e8c01d0d91073e02f85230dc506ee290805e811f023c37141a98a2a017a0a9cdef156e397a094ce5d1bd603e468d40ef8746) (ReplayFast.packedGroup 6 0x6400e84dd28420f8c1d686490ebe1d1cb17944d037e0104a018f8901aa12dc2e2818f141200442c5821b054e14d403a8a6b02f61edc1af8019003a0eb426e9421289a06fc06a85c507c619243af8747031e2824b1780412806162c1538f8900ea29ac0bd81e9018904f67348e650e0a399a062c35f00320eb426e9421289a06fc06a85c507c619243af8747031e2824b1780412806162c1538f8900ea29ac0bd946f096a22a4073924302e60bac174844512cd01d63cd818e803305fc13e864b08a601d42688043003203140d482bf05a208742f181ad091e1742062c01904fa01d4021817f0c960d7c06a834d03824f842fa849702f1006613e8075008605fc325801100320afc101834c803305fc13e864b00ea010c00c80458462169c1a640198022007413e8075248600640ff82510086114c0bf864b018a0b54022835f0312065c9f085332c3a533c1aa819d050a09b40fc82d1027a00741ad87030e4600d450d83f911a60ddc7ff8cf521aa436427290d683f30d343af874702bd062613e807503fe05fc325855101aa145c3cd830880eb007413e845302fe192c06282d506be004426f84b928da0b34aa485bf09665a542fa807503ea55b40c481850a6a061c0fc87470ebd07e6238815f05321ccc1ad4075859a0d7caa485f5097205fc03a854f06b20e2a03ac27d06be12e40bf84df096a12cc2df954928da114c06284bf05820da421281110216039c3258075024e05147c4839c80eb5a54128803f0c96007416a8011029e008c29f89bd0eb6091c06984ed0bfa01d40fc8707040237521b4c2c104fa05fc1af801d09720b34aa485f5007e137c25a84b30b9a16fca3684530c960314008835b04121ccc2dd839d05aa0da21cec011137a15ec9c68747064e162a1b4c03f2d2a00441208f89028a15b42e38615190e0f040698063008e0f7c37d957910ce05c44814047838643c483c85b91b9a011c80042c1859a0d7caa485f5071509f61af83bb04fa0b34160954886cf06240c285351066057a184c48f06d509f61dd835f04fa07049f082c18bea0ade39c879a84fb00740bf80c50022154406a804103520afc15282df05420bb417582e908ba0874b318534843b0824225417f818a0d7c00e80110f2250849b6817f043a09f41c381bd09be0adc1dd80410e7204541ad82a105da0bbc17582a908ba082213ed243073908761af936d0f821e420bfc35f0f224db43e0835f0f224db4a108011075e011400e84bf070e06f426f8431056e1e6c21287390e661c8c17387a702fe01c4120827d0df6087448142b786be0e2c3c8427d8e0609441ef8007006a165c1418883217e43d4800924506ce207a062c35f003a05cc184827d056e508406282c104460d3426f42c186be05cc15b94212c490ade0b9835f056e5a5492184b884fb0d7c13e83b304fa168c1af87910f361ce4158427d82e60d7c00e827d06d24aea13ec48106be0b040b995ef06be0044158801904fa0d54adf448182e60d7c16095ef09020c240c782b10e72125c2a884df2a9212cc2fa835a892f06fc0e081ad0bea0822240c35f003a0d441584297840e0a5c1574309861205cc0d4851709025a5415bc35f003a0ada247c77d0ebd12061af879b0f210c261c3817306be0c2402184b8861305cc1af801d2bde0ade0f482b0808b011415b835f148501161848517008a1e6a229c35f0b8a1fcc26f430988a61f5418444538612114c06a81be88a70c241af923909710ece2a5854f09710e6e39184f306b50c261af83088717145c3cd404586be0114184c021070d01161af80110612168c01091b7008a005429943698ade0ac2184c74b061219243af43098e961d7c1668bf90bea58ba167c3c121e10b0698582e483e3022c0f842738f26120212fca5308c208b211bc50f01cd07c603f8022816b14f42e285c9016a008a0e8c3050341057e0af84528243089c2aa4107857e048207fd46f14ea05dc16740ada96e2d1202dc041089500060e8813700020e6c184805b020e02b407f8f131dd20da43818d670e66139478840ff82860da4110870301fe35c46b082730e660eca0e8c0ad058204da091c01d05b102b61c581430002039c02d810706120e6c00e80ad05b2048c11b849e815b0e6c2448143003a08841118d6701ce07c402d81070612000409b8117039a0ac41e8825f015a2ebc7748d652d1e123c02586550d3a01bc78684c50c6207445258882891f177c9fc81a92ace196c32c847f248203d212fc0ff0e0e35c2091cb3b0912048a0f8c13704be07c41c5c79b1acd07c61cd814303e20da4110822300b6041c1848001026e1c0c6b38733071608c42d3834d1ea22a6407f8d61076713946b7438b83e2045c1588303028604dc02d81f107360da41118221091e359c184873305320f041588f37039a154c2bb85750ae20ecc1c583590f1e26f435a83f48717089c1c5448f8be254f42d5844a83e304dc0f882c18e5a359a0f8c13703e2097e2f88d6683e304dc000839b0612016c08381f106be10ea0f8c0e70912097c00e849f05b2048e7798ee911de359202dc3090736050c09b8117039a13cc2478719003a088416c8d67061e2c1c091805b14a60d7c21c405b861e016a0b1c4d700dd016e4f5805b17620f245d6405b89e6016c0f8801b02c507c64d5837300461d44532405b9356)) (q (ReplayFast.packedGroup 6 0x3ec052830519fa0ff414d82c109ce1efc67f88110a8e49441288408853703ec25f82bf000610243df825110224942138c271053631d2138cd010e2a1a9c6708c5d01f609c420d934284e3338467d8c5d058a0b3407d80030f7247f43de920d0f4a029468087150c76195c1708cd505ba139c14f8cff0bfe180401884350812094413895a719850b861708cfa859b340438a80e70d7233ec37484bf053631d416682e185c232bc184c3831a120b3e3c38d0a859b338462e84bf05821ee48fe80a519f60b143358b7b16fa335416e84e7053e0f541eb8cff0d4a130c24e429b98ba0c1c16e830f05350b0667d82c52b9e49a467f802527710a6e67e8ce119f60b1416c83c919a909fe1c18cae84fb0f241858cfc84eb1ccc685425b8376039a122cc7519aa482468342038bbe08220c4c053012d05f60be820882b7343423b9122825b001c6a38e530d3a21d208fc0f302b5006e0ad80f3003605a420b8203025a4ad408f412d825a0bbc0c44235846a01620c4c20302b6006c2c381890f8e13fa101c15b0036161c2be8189025a16242bb820304b61ce4122425b85de5482122d46f0f35080e10b82e7007e09d20c4c12d042e056c00d81670b0e4e9420b80f30312080c122855d0e2e1cb427e42458072026419c842c8407006c2c3815b025a03cc0c4821728de105c091879b2aca157415080390b75062616b82ef23522072096d46f025a056c00d80112afe16ec01f83a70f3504b600d8169025a05e20adc2030682056a0bcc21916dd056e20b801928de10e410181790036059c9d2815b018206240d68244840705e400c801b02ce161c2bb93a5035a105ca3782dd007e080c21c824505ba069404b8099050e076a101c20302f3006c0d68179048b07540de4179a8de0064059801b02ce05a4093857d274a06b420b85e30ba20dc40bc811f0682047c21c8e011cda03e40ad8d32823f091408f4179803615f40d680190166178c2e8812702d20dc4a378167274a105c12d83410872056c0608179082d056e01c815b012d096e10b946f003202cc00d85890b0e15f42bb825b007209d6241847e84b7105c494843d08721cb439982e7055e00fcb0b85bd08fd091612283c71e8637ba122ce4920ee03ec6e5423582a60f1c7248dcb01f233e20cec23503130dec09483c90d2d006e03a80392712464c00d94a9274a102c141839f0489057684789a72271006e00d818902b9006e9c48075009e4e9401c84170132464c205801b25060a6c3cd4189a71201d49d280392326102c13782750df9057612293a5033a01d49c491930072102c13f801b04b61cb40ae8ef502fd05768c98075271200e49d2840b033a006c122825b0e5a013c20b809905be1c8c0c48c51075209443b0815d000e58341678bed21e9096e03a9389232600e49d2840b04fe006c51b87171d620c4a122c01b25061e6a106c01916a906769c48075274a00e420b919308164a0c1498341033a464c03a938900724e94205829305da55740f441c581665474158407580ea05769c480f303124e9494184752712032c09883df038a00640ae41c5921e258c97c891082bb05744ea88132d3a252a0aec5ef10c6219c42292cb02ba2d244e4894717fe4f0a0aed3fd12de276c0e289ce818310e49334075a74a006c9419389082e01d422d80f302ba1ccc0608251078a0832060c72d018200d20cec0f302bb006421c4075803e4e949419389082e0d0403a81e9078a03cc21c90ee8037105c0d693890036002c0068039033a178c1228059031e05742e883730c3251c2122ccf702ba34645b782ed0d1905760ae82ed04330b047c9419d80360104166418f9356063a00dc01b082e4e949c4821904b60c24183827d229e03b4176868d213234640ce8099048a145c19191468613086413e8b6e84b7086412d830920ba0f3c13e90dc86130c1c8b180ed05da3ddc8ad90a10132091428b832322bd096e10c83c706120c1c13e90e701da0bb412d907701320674122851721c60c8e38480e686130f1c1e48219207e09f60958c868433086410b8b6f04fa0b061e483c7207d09f610c821704bb3e4c5b7401ba71203cc00d418f983e0f1c61f40d7a23a445c382911e80374e240c7801b01ad091e88383c9208d07e66f78fd522c64c1c8af40d786820734643401ba5064e240d684170bc6006c29e812b0682067421e81f9048e3ddc86e912d048a0f3c82e80d71611091e94193890682105c0ce843d04060c1c123825b078e0972123c24506ba1cea101c35d056107e64a089e4833b456c0fc913e831f4a0c20b8439227e456c0ce818f025607e61e390e0833b086410b9654831f321c9c44189835a05140a680110c1905fe1a9822305cd05e6031832302520f1c062ce4701f2371a05ec929023500b652985a3069900661af801900ea00b41cc87c7017a1a1406240bd80320d7c03a802d0c26181c1a08da7056100b600c835f017a01d400c835f002200b41d68399096a26f42318043130d00b603a8011005a099c14d855306d6031639a80c4805b01d400c835f00220d040bd86f5137a01d41af801906821d0c0bd94b7003a004422b8939081e0eec20984dd0562031451b8041005a16fc25b830107e606941b382090125031600c835f08860eb203ac01906be063c26e83ad289a50840df80d500ea294c3cd407586be) (q (ReplayFast.packedGroup 6 0x35415280bf05820a741638341087213fc2e682f105c20cec99182d9041227ac2b082491cf10b862e68819037d0b3605f82dd059a0f9c05f82c100ea0a740f4834105f610e4277833700364a1c0f142cd858e004405f82c1059a0b9216cc341056e0eaa166c0d5054a0a741a084392c8e0f9c16680410036599c0a482ab059f08240de42cd83d201d420e8336858f02fc16e42c5879227cc6558a111f0d0ade17680f3058210e203ac0d5063e0b7c05f807510ee0adc0a542bf89fe10e203ac2bf01aa0a9414e82e905ea0bcc1a08075058a10e496d84fe857f035418f82df017e0afc05f80d505be090c152831f16f211b41d18251077d0b1605f82c189ae0b9215fc79d030f30345e1826316ed01d603a8187068212220c3c07501aa0c7c16f80bf0f363d94b298ca680eb094414e80d5063e0b7c05f8075032a061c104801b07ee14a203ac251053a035418f82df017e0afc2368187041201d41de42bf80820ba417882e5003604640a4820885530ba4172429d81c2035416f80bf053a11041a8829f86c60b7214ec0bf01aa0b7c18f80e1067e08d614a8142822b14dc40c895881c30354215879b017e035412182df054a0c7c08a841701c2286ca55833708da2de443b83a30f3a305a070c0bf01aa0b7c18f82bb022a042c15f841705ce1ae416e8431046a0bf443b82a881ab035419f80d501c202fc45b82e705ba073432286ad01460d5c01e8041038206fc08585cd053a0f4c0fd89bd07950a760e0810b037e02fc17382dd0d5a191435c88b7082e10c420c89770e321cb414e829f15220aa614a828b8fba0a2c2ea85ed10ca21041ee8ab2853f3abc454874b0496107a14ec8911d0a0e5431e8a1b046b3f546f78e5f22be348c052862881ab08d414e829f01aa02fc1ab86d705cd035606a930505510aae2e681af13d10aa614f80e1053a10f411a80bf05ce191439680a3007a01042ae81c101e6236a06ac29f053a08d405f864901aa152c05181bf09160d3c4bb82ab035a1cb42ae830305fe3ddc43b8295066d0a7e1a08234853b08d405f8341116d08d607080bf06b610ec25984d7116e0b9410b82eb05da0bbc15181fb0d7650dc2c3938904a6146c0208449007a0e1c454879b0469094e0de81bf05520822070c0e10c8a135c05183572a3617d405f80a306ae168c020867d258903860ff80bf05360a7c12980d501c20b940e085f5068207a417482eb05da09e414e429f867e0a6a14ec34502a6052c19b425383fe0a6c0f482790682094c05f946f05ca0ba417582ed00b617d41e2834502a6065419b405b80b60702129c0190b464b1402080a30c160a6c0a280bf03fe0dcc0f48252853702fc17342998c920a0600c80a284ff1c147a0427d89e610e213ac015028a14ca0eac4dd04ea174203ac1d500e909d63a6861a84e303940d2407583ae01d2101c5e30405091619c80e680430074001802118ba0b6c68282d519aa1a7c05387c30ade33fa0b1c01d0006008462e82db1a0a0b5466a869f014e1f0c3d18cfe804333ec010827f1a11054639c80e680430b3c00e80031a0a008416a8c5d19aa029c34f87c319fe02fe00c806e80430b946828d0b0006008439c8d0080430084681800301ce1c141778d06804300740018d0b0e6a1e1c682802100060b541408c5d19aa0d142088244804332bc67d8381190a00840a8400399c2000c1388d071a0202fc682870704ea039a05fc0bf00063404394879b1a1502fe14d8d00800734046818ce1000602fc14c827d01ce048c194870919aa341c6858c5d0fa2058c07d80a70bea33fc63a862b09e60e6c21c84bf10690a6605f8d0305320a6c67082511a0a1c2c0738cfb058e342c3918d07053a2234443920d248633fc5f78c5c853b3414670870b01ce342c3918d070d3a1944001862719f60b1c00c843d09c61b0c376429b8536342a14ccd0319c2341438580e70c4e33ec1638d0b0e46341c34e91fb19c2000c67d83fd19fa317415880fb060631d205fcd0305ce338405f80e704fb1cb468540bf8006317407d8c750e1211e468340038006335400e80bf1a0a0b64657830919f502fe13e8ce1008602fc073427d9a02045464a40bf8e0e1c2c68382711a05010e62e801d0006335438180bf05b2341442b800319aa007405f82d9097e298c680864d0086028c21540bf84fa02fc0a8427d86820b9c6578ce10e06317400e8cc32d3e342c39387171a06341c316866f000a0f8205fc00319aa0d0417386ad18ba32bc0178ce1003a02fc3f787bf24d20bfc63a40bf98ba33ec42a83831a06342432e845e8007007400180bf04fa33ea05fc29d017e0ac462e800304e20b7467084270532330c0a18d0102c6042c67f8c7511f2573a122ccff063e340205fc0bf1a0a1a7c1a8829d1a02043463a8c5d05ca02a43e1924319fd02fe1a8800319f61a9c16d8c5d195e029c01780bf0f7a1fb41c18d090c86091468193bf032a198c14f4245a36a342a001cd011a0e0914670829d18ba0b7415880a70c8e56b440287bf017e000c0128031097e33fc27380a31a0610ac19142459a0e0a741a0810d01ce31d41228c5d015220143df80bf000600bc01884bf195e33fc16d84e71a0a1c14681429f995e33ec1c181510af61d2c684429b8bea3252138cce118ba09c468282b105ce34043208cfb058a195c38f830718ea) (ReplayFast.packedGroup 6 0x35c5ba80750632000406e8533038204140fe80bf062a03b407e8959032e039417384db022a046408f88a9024a559c393826a824b02fc17382b901020d742358692823f02fc1ae879b1d5d046600681c103ea07f44ac9287032e22d40b687530b16152c1ac82b8822b0c9c15340fd8cb21814a9d876d14361d3c190400181da01d406b831305420c645ba803300ba02fc18a811501fa0a9c08c853700020b4419d8275004628f402b81c5024a160432c8605023e472c0db92c4824b015c29b91d52482170c0fc4119854e02fc17381190776599a08cc03300ba02fc17392db09ee03d400486e508a903f605f82e701da01d406b831305420c64019805d02320d5c07e86dd0cb6559a08cc03300ba01d406b831906260a840768115017e2dd418a8119032e4b140df85cd023e03d427b85870b0a196c45484450249047e29b805724825394302876c8233010414040018ac2013c00041158ae60ae407e854d01de070207ec357069a4f1400480f481df168c2d3820881db01d406b8319023e107206bc0d7005202fc1dd40d7817e0b740198303017901d605f8033016a01d417e82dc816b00f416e82ff017901d603a8215006602fc16e82ff016a14cc02980bc816b02fc16e82ff05ce00cc02e867b042a035c120823f0ada008c28d80b50a6a0d34b33805b024e1354076812904060ad411481d50b1503b6049811a81af02fc16e82ff05ce00cc33d82150286035c08d80530ada0e2206bc129030a062203ac3e700ea03560d680ab803606fa03ac337047a286a02ec6450c7e05ea019c0d5063e01840dd80e700ba00cc2fa80d707a207a406b8061006617d403a805d01aa06ec073831f01560f7c49d40d780ba02fc38080bf00ba035c0768061006617d403a80d5039e0c7c16f81a1052a51bc183833701f9035e17c81d080eb017406a831f05be02fc03a80ed10ee0be406b40ed85ea25d206bc8770d46255417782c480eb035403081bb01ce00cc2fa805d063e0b7c05f897f04a2018402e807501aa06ec07385df063e0a9416f8243017e035c4f680ef08d9035e05f805d055100ce02e807501aa01840dd80e7063e0a9416f8243017e00cc06b81150232052c17882e903ee177c21780ed0431046608a82f50295045607388e303420c0443b40d780ba01d406a80610376039c18f82df017e035c47181a106020a5410e40d780ea01740f480d500c206ec18f811501ce0f1406b411580ba02fc380403380660354121806100ba02fca3382e700ba035403081bb01ce0c7c0f4811505e20bd419b82c28067017406a80610376039c0e7831f05be02fc197818702320bc417482f5058600cc1e481f68233035405f82df063e052a08ac05d01aa0b7c05f895905ca010410b82a10d61017602e811900160184a3780d5039e0d2400480f50352599c0e085f5022a01d418f82a505be090c05f816705ba07a416e946f0bbe05e40a982f1029608720bcc3e714360cdc0bc8081085d059e16b855c80bb018406a81a9022a191403a81cf0bbe0c7c16f8243017e0cec0b38195042e0a8416b827500465b2c5f58165078a017410e4195817e035416f831f00c2073c03a816705ba07a41e281e305e2065410ec3c514a224ea0f1c24721f1059e2fa816705ae05ae1f2823482cf0b740f483c515ca3bda08ac645022903b604083c081573cf413f800680eb07fc030c075053a035418f82df017e05ac15080ed00c222dc05582ff11420a540b386450232599c08a8009032e4a1caf4830301ea0ce419b879b1eed059e030829a815705ac06a82df063e02fc03080ab052a0c0445b80ed053a0a940b3843909fe172c170817d8c8a19243c7416780c202fc1cf40ab82d602fc03088b7053a03b406a80750156046417340fd9e16326407e8e1681570a9416f826900820b9c2ae82e1250e1cb421c84ff060a078c055406181da05ac14e80d5054a0d0417682ef00c209a416582e1057d01860b582ed05d60ba407682a1042e0a7406a82a505be1174030851b2cc60872030c1bd037e05f410480610a6903b60b582a1042e01d414e80d5063e0a9416f80bf06760b4412480ed0872059c17582ed05b213fc155962f264608220b3c0d505a20a740768439017e090c16f831f00ea05ac150833b0492085c152825d052a0aac13a81bf0c6e47240b3425d81aa0b4414e80ed087202fc16f831f00ea05ac150833b0492085c15282ff05fa13fc1d585cd03f34c8c16740ed81aa0cec0b58075053a0c7c16f80bf06821c0c1508249042e0b9c13a872d00461574b6580ed06060cdc0fc4253937a1e3a124c21705de0c041828307052a1174055c337015505ae05f816b059a0b741a082f9017e0b0414e824901aa0b7c3cd8152849309f445e8719034105ae05f816b03371914172416b833602fc14e82c7068205ac15b82c10872178416680d5054a090c40c845512b20704006820905ee0bcc1a0824902c229343cd808104b909261b68124833702fc160829d058e0d0421c816b01e213c415b80d50676004428d825282d7004406a82a5017e0b0414e82c7068210e427f85cd2c8e07a416f824304920c24170819b02cf4b14982856d00c2059c0b5817d0a523112184c0d5054a02fc160829d058e0d0421c830909fd092606a82a5017e0b0414e82c7068210e427f82490613191432494208493)))) (q (q (ReplayFast.packedGroup 6 0x1a5c02e804500da095415c82a717a22f3c7d986bf00a500f60068001067e00cc05f803d05ae499c7a58a0f0d2e0174022c8eb0152029c6a5403d800200cc1a080e7067e499c09e80f912f100b60058033005a13f427d81ed114615cc23484bb068e028c30786490de100b6019897b001a002c000834101ce07a419f8033017e00b418d82d7007a0154022926700ba095450e405d9c6603e46c940558142177c7a591551d0e45bc8878c4322da0f1c14890df026e17cc458819100aa02042944045803255ca01ec00d005a0c6c00082d70682039c0f4833f006607fc19b85b3025209e412b402d801a00040f4833f063a00cc05f83e705d600f40168999127e07fc02288fc805b00f400082eb0bbe00341a080e703d20cfc01980bf005a3f7c7148f751f0a1954026920910061e9411d838d00a63f6c33b88c701a2273a029cbcf0c7e1a4c8e781371f660604294403d80020bac00681e9006602fc01e802d1fbe38a47ba8f850caa013490488030f4a08ec1c680cd1f6500b62ef800d001600041a081e90066014c31f8693068a0a9c016865904ae499c12a8be3200e1afc2948193026d014e05f803300020034175834101ce3d2c029809b0141014e0068033000207a48b7901d1cca443c8318655009a482440187a504760e34066403d80020cfc0f481ff05d60f9c006831d006602fc01e8053139a072c06887c9020238cc7148e691c6e2ed4081405380020cfc0f482eb07ce003418e8033017e28ec022c1cb01a21f240808e331c5239a471b8bb5098d00f60ff8a3113c62782006c00105d20bc4179800b03d20cfc019800d033a0624012c185026d003600082f300660ba4178833f033a002c10a80530a65002e000833f006600f400582f305e20ba40ce400b8082002c006863f00020d040f4833f006602fc1a28693054e19640cb81c112b2107410481930161002e0068041007a002c0048001068207a419f8033068a0a9c01292db28de13dc02e40258066003400081e906820d1416585e5007a0cfc933806903fe51bc5e5400d808200cc96d8399008200040f480bf00660cfc006819725b64a1c0e0803d004a0cec48281ad24ce011410480e3077e02c2022c06b03fe27344ef953513cd0096020800103d202fc019833f001a4a1c0e0803d0016002401280450be605f41ab946f00be118402ec0f512760f7c1bd40459ed6126c2fb402580824a1c012817d06ad0096000833f068200f402e846101821e6c0128033017e011202ec041000200cc19f92db250e070401e805f046208240d68944808b3f8c8118a5d22e5003601e8f4a800300cc05f8001001a011401e80b510ed0116019800d0002094402e80bf00ea184c06b86670cca092c0768107008a11b42948193053d011605f8001001a01d406b824b020e0934128803300ba03f411480450139041e12883bf184903f6019800d00ba000412880750c2602fc06b824b01da199412686670c2e162c16e8795024e14ca076c0bf0a7a1e5416e40d7806602fc43b809b02f503360ff852881370d7c014407580660034000825100ba02fc18a80752b7a21dc21080cd01ae14a40228183013600441db409b8b16026c15a96130146039445140d7817e0034000807510ee00cc02e83150af614ec16e80d70632013c10240d7817e0034000842110ee56f4019817b00ba1b9422a80a3044e0ad435f40cd80ba0efc1d0876916ea136a03ac0330002094402e80bf062a085426d80750ed25984ae380bc80eb02fc0198001001a01d406680e700ba0c5410a84db0a7605ec12880d7005a3a4412786e50aa61e1c0148753072e11b206bc2bd01cd033607385df057901d601980cd001b0004128803300ba02fc18a807501ae55cc22a80a30a6e0ae4153800d01da085426d80fd020e160c45d8a391e060a8460281a0820f085429b825124da11f45bf83c5077e0e5c0da875281fb18143a78747077e23fa076c2510d260a9c15c80bf062a2f7c5488bc91336068426d8553054203b42c587470f1d03b65ef85890ad203b40af81ea81db0944294820b02c5003603a803300ba035c05195730019035e0008251017e035c362834481af02fc00082510066017406b86c50d25035e12b800d817e0034000865d0512077a03ac00d000200cc05f803d016a0b9c54887270f35003605f8a61001a000405f8075092202fc0198001001a55cc32e825101ce0d1415c85f904a207fc0fe832f078a1ada03ad5731f39016e14480e6801b0004128803300ba00441ec8692800301d406b8313006600040bd8b75017e0c5402e83b701da0a8418c800d00b60cdc06680e7049e1e1c98283c521f903361ae817a80b701d406b8313006600040bd805d16ea0c6415080bf062a0edc006814301da016c1ab845500120d74073824f0f36294c0fe81db08c203d202dc0330dca05ea006c033017e0a4c14a91d9007a013c499851b0a6609d4095805b0316599c1be8105040613543b581d4800302fc18a803300ba01d406b831316ea0c6415080ed0002037407e82e7001a01042b696670a6a0334abe834d020e500c29e812b05720a9c1be858b14360f04610400d817e01d406b8b75063203b400080dd01ca0b9c35c81c103fa14cc08a861302321a143cd800d017e0dcc757411983fa10c408c82cb051504660fe8345090a0a2a08ac03300ba) (q (ReplayFast.packedGroup 6 0x9e02190f9004e034e0a890ee805b0044044801d01a655b498281490b4e48cc3ad80eb0059034e00c81e7015d034600c808915f502be04480af013902c6044956d0292018405f80b0815f02bc42640cd830a4b6a057c01913fa010c2ec8863108a069c8f6892d0112270c4a188232c8204dc4c988e5048902b648180190112275c0218089041204dc056824513b2010c1f59235142d02b6abc886f105214444ec408980321794a3781ff1796010c04480ad28320462044c01928de29c408c80af28de010c03580cd00324fd4699808914f502b600c946f046e179405680ff14d102260449320815b08dc5ad82370bca05dc05640af83fe51bc11b85e501a202dc057859f13a502be068946f046e29d4b4980ae81a30064a3780d114e203440ff946f13b2034c12d804300d602bc06b85a302e2209442396912c22512401980cb0dd215540a6814507be101c200831d07ce1dea06bc0d104b651bc02187d314f5034e12d804300d60344a378a8714aa05549f3847b0eaa10c4219960314f5034612d8459015e010c06880b72666212c3f381c8816f006448940af8032096c0ff946f046e010c05789f113f6506449340af846e02bc2f2946f132e05dc4e740afa8de010c12d80af1a4a2132057c01903fe51bc2f2884b0fce02bc50689a1008502bea37884c8153505c02140a7803223c2021c01d089a03d4021844d039a26cc053818d1245029e021844d028626cc0e680791245028613b8142813b015c44d409b932e02344e74057803227540bb8812808711340088043013a03b417380570c8203044af4057889a0ac404d8043082e07d40fe809d091a007407084650142042c02b82fd022a126435e89c5138200d4096958b04b2344a02bc01912860f7c02b8a1b2766244c1e2960c8143006400e8011089a02d405789d1016e0ac409380b3060a154c06b88d7031e174204ec09b089a046c04e80ed020d0276226809b0236027405383f0813b0064226809b0236007400580a1013a0c0c0c140a1892a07d41e280ed0151027600c809b003a113408d80e501b2071406e84170086004407680f5056219041518553074a136c3c7825304a20a14110853b23d20b24610888e808707d4050801901da010c9b6844d0136028c00e800b013a03340bd810b01ea0ac4069810107820f149ce8251006a04561ef89428203181c0808d3a81a7184c12582fd06de05fc1e081e08087006407680a301360074005844d01a6092c32e817f078205ec171804302160bf472690ff1b9e43ec319910081a70064226809b014600740058f8901da0044050817b1e6e042c08a855501ea034c4d240a18032113404d80a3003a002c04e80ed018202841e280a980320ab4489409d81da1e4424c8f890142197429f83c51bb24474b328200813703b4054844d039a041408882e705621b2c04d80a3060a0c040928159030202fc1508569030e482c1d885850686293400a81f50139061e0c883c48303583c1734159815211340ac8ef5032214a20acc0a9089a041404d80a3024a0ac41808305022228ac0ac817f882e286a092c01905620c0418286cb05ce0734ab986410f2e17f41d282a1012201ec01181b30346286c51f907b220243ec29c8dce81371134088817b024a026a054c111089a02a4076808102f502a60548283022243bc1ef817e815306040428079089a0734082811105ce0b740548305030e0a8401181b31436456a0c3c44d2ac9060622680f5089a06040c1c0ed0561060611e808500f211340e6801d0542088c01181a301d505fe088817f03fa05f20bfc019089a105c4f8802901da03d414182ac82fb070c4a14159a006393483d90ff02b2562a0bcc279012e086c1a141738222050a0b6c2fb000102f618380bc82cf075c00d40e785de0002021c04301cd058e381843a82bf1c0c1e940ff81fe039a0adc7030871054e381834a82971c0cab3413d8e060d12094c26701cd049e0bf80e6824b0fec073411f83b2039a056c0ad01cd046613980e6822b0b4c0734107946e039a01ac03501cd04061ed80e681fb246407340f98dee039a07ac39f01cd03b61ae80e681d72f6c07340df8e0649ba06bc36101cd03363c980e681831ccc07340b58e46039a057c71901cd02a638b80e6814f1c5407340a38df2039a050c68501cd026e39f80e681331c0c3cd4081850e0a34173407598e238fc23b8e4280af056c893405580f22672028ca53067900f623480df09f1003602880988003000400682ed007a002e000800d05da002c05f80550336028a02ac02d0bbe000400682ed05ee002c1a081e9067e00cc05f8a5300aa07fc50584930bee102c03a805f045a14dc02b80f501020b9202bc63f00ae473c34940818a6e06c40578a2c80eb15e410d80f5036202bc51682e480ab0004006803308c213dc01680f101d6002c0f4833f03fe025c12f92db002215b201ec0bf02e500b600083410f36000400682ed05ee00cc70a913e801b00cc000833f005a00f400680bf026e08240c281910161014e1048136807b000419f81e90016003401e955b012d00f6000800b001a004c00b845d05d6026c05f82e4801b02fc01e82e50066499c016800d001600041a081e9067e02fc10b82a105d604a402e845d066e09543cd8fe2807b003400082d7063600f41a081e9067e00cc05f9267141e) (ReplayFast.packedGroup 6 0x16c091804900eb03ec7ef4049804e007409182d70cd600cc04f80490602330403a8c6d196a315c6548031806225b493440758cd620dc03a8d3d1c3e3bfc7134075929e1ebc3d892450f7649a4159404980b63f6465d8e2d1b1a00c413283fe804f007409182d70cd6009c7cc80331f2e012465684770576022403a809f8216007409182d705fe08d203ac01d00663e5c6568fa10f0e3e7c6be8bc3178a388c08b8cf30f7a483418b8e83213a1e0c7d04049803a0b5c01381231f3204447694027803a009c16b8db90092316c0888d648093007416b80271b7200cc6db847704c64cbc0248d4302163592013c01d05ae19ac0138075013e03ec0004075804e18b4091801d05ae19ac01980ff00ea18b4335862907c221dcaca838106ea0e0c6418cdf19da04ac0634075803a0b5c0138033014a040c03a8e3f02163c32081c123003a0b5c335826310ee0bfc6384075814a0014335801d05ae009c019810308ee01d40858c928207007409182d7265e31c4080c10b02d503fe0f98ce3071e423409d83e0804f007416b802f004e0014052847301fe042408040ff9c820bfc7fc4027803a0b5c07f87870c5a0f84128802701220f1484440ff8c5a048c00e82d701fe02941f08251004e02441e2840c81ff007416b80ff1c76042484740ff803a0b5c07f8e410203044470740ff803a0b5c08480fd870642ba07dc01d05ae02f2026c04d08e503e621b83e08187294c1a480c2812b08c404a40c388c2037204ac0951511028e05183e901f2030ca378821102e25a40dc940b144903e6a378b6a814702dc2ec886f1052030a00cc1a707d6028a001c01902c6000a07ac0030032057a078c15d000503b6001801902b503ae001801902a5038600c834681bf00641ab40dd8032076a06dc14b0005036609e800281af00641164029803200a2069c365000503462568002818706ac00140c180322bea05ac019179502ce2ce8002816304d400140af803208e2056c391000502ae06f80028147100c00140998032599a044c0190165020e939800280df1dc400140698a8a000a032c0191031018600c91c880b71c2400140478cee000a021c331000500d61968002805b1c3400140278cf2000a010c0990005007e0f483df211d002e96d85d308f203da001c021004e21340058043003e00d42ec886323da05bc0448021041204dc01680030eaa009c40d89a11326280c4248244806b006401389fc805b009c41180030086007c005816f011200841048137003a00cc2ec8867259621c42ea87552d5a2c3c09892f30241008600c802713fa008401388228043002c2ea801f035a000c3aa96b12d59002e04480270df5000e02380ed0f1e1df43c8844d1336008403880030252030400540038032113402380ed0f22000c05a800b005a1fc403780f4805b006402380ed0f22000c05a80430016113401a801f02de00a4365809702f20054113814f078a3acc861837721dd002e00f816f00ca010a001c01901da11344cd878f0efa00840388047003a007c0b780430016121c32783c5005a01ac13c8002805b0064023801f02de0074076844d13361e3c3be802100e20f14112800b26da010c0168069000608ac04b92bb271a06fa016c027127500860238027003e010c01080691275008600c80ed26da5084023844d01461e4402d8487005a0074005801f02de008411592bb037e0224013813100c1008610382af144214a4010402d803203b4226899b01120074013801f02de010c035843d01b607ec06580f301e208240df809d0ada00b202dc01f02de010c02d80c100cb01ac13c9266808f0064076878f0efe1df400e80890086111c4cd8325008e01942bd80eb01f2121c07e843d040d019600c801d0446193c01494aa808f00740768447133600d43c7877d003e05bc023807104460f0447f404781da4db4044801f02de010c1678019003a028c00580ed088e266c19282411e6e4aec24382512842022400f816f0086011c032816701e610f41e0808280cb0064098801d0146002c0448027008607ec21e829700c6018603086fa808f03b449e403581da4db43c7877d1589009e1ef801f02de010c0448035078212ac10481ad037e006c1f381670262009c6e68e4b00c603ec2024035806a06bc00f804302de02240de81bf0412059c9ce4035803e05bc01a83c5008e0f7c87c80d301e9011e00f816f011200d41e2801100862e24104804700761852023c01f02de00d41e283df004d00d600f801d008605bc0448447015600d41ef811f0412009c1378789008e0e4a01ac019015601bc076801d088e24ac128838d050609b406183df003e010c01a8d19228e44dc80a862b00c902ae00e844701e9020e797810f1e59018600c801f0466020a016c01900860ed443787cd089e040a00fc02d1206007c36d8061145202ac18889f88157007c054c1ad07ee02aa030c089144a00b636d801f815a02bc06883df005a02bc00f80b1016e17644378829015203b4003801d011243e478e90ef07ce030405a815100c22fec87a90ed117e10cc53d40b1803a02c200fc02d150e004406b9641032255b4044801f00c202fc0a485a724664c1401680af0622295409787490a5630a41fa86af0d6a113446f40d7805a29ec0168043015e163c8ca95e510ce0cac4388a870eb24e5452a83b91475))) (q (ReplayFast.packedGroup 6 0xb9c35c87550f0e071c89f87ab222a0e543404037808e000403e802107be44fa006c0bf0002003496d803d250e25640e685e1111e00ec138402984220e92006c137000e191c0069115134624c4017400f8af22402006c00103fa0082003c029008e02dc00382b107fa011415689a3060a05ea000c0470086000400780bf005202dc0238001001e00dc05880bf0c460b54474800d07d60112006c2f7007e084c2f082f903da13f47d185730b0a0504095800d045e0dec1e780c4806f011c0078001006e02fc96d83eb008a0bdc17c84fa808b02dc8a99157098a37aa01bc047008602fc014c06b1b71003e02380b70002010c2ee801d05b6048c05f908f1816428c6dc9031085202e405d84c30982083c0078ea125b60fac0d383d70052216421180cb019e1f7c07b928f0866055c09f4029808e17740d381c907ae51ea007c001001e00fc00e82db0246084c014812b0c6d00a602380432062423c1e79072801f011c00e82db008602fc8478137038606940c2820921621e1c857960306f231448394001826e070c01b8001003a011400780410132029c077846101ba004402e802903d25552007c037008a191496d805d09f603dc27c86a70502037c2b98467001e26f4962405d800200740b68036808b0b94000801d01ce00da014c0411f4607b413a8054800300dc023801d00860b740148ce70ad60c1c0004037806e011402380431f32423c858878701f901161738037803a01d403982d7006e499c34b819d05f20bc40f68a0f00ba01b40224037808e04dc00e81e900e6023417c82f507d639747e69153202e033c01b84732aaa4552046c1ed09f6033413c40738112001e039800681130f7c0234075808e02dc17b80cb008617741f581a70392454c61b912526fe1f7c26184c1098a21648ab83d705ae4162039c0b71bbe1314897406f8bb202da035c0b72cf642aa02bc0790072223a023c06b0bca008405b882300d61664a978865008e02342ea801d00ae069c2ee8903103604dc7a28bbb079a00cc42c8f53098235da035c047038602ba02bc0b71046011ca9a80572c82264a02bc823008e07fc03580570b32290400889ff016e208c02381ff2a6a59d411880570baa54dc43291bd012a04e497c81af026207c4500406b816e011c0ff805710461754a9b88652a6a59044c984b1016d011e4118073109a02dc20b80470df6232c01085d52a6e03a4433890300d601bc29b822717d657b44ff816911560dfc0b2406f8df6011c46580e912064ff44c9406b816e20e403580b300de264a039c5e528de02ba023c04728de011c2f280ae808f011c0398417013a250c42689ff07de206c00e833f082e59d40a1807700ea20fa03bc1c1067e073429a808f031901ce37d80ed026e01cc076804703ca00841e0911480e702dc039804701d608242ec886300ee54d448481ca80ef02dc2ec886710e2011c46388690d2212bc582885280e703b4039809b026d01ce05b85d5139e54dc4338871008e265403995850d222722039c0b7008e26544e780d507ce1754a9b8863102e1d9c8cd899e808f011c0548942808f02dc023807300ae175403b882312060084a9b8bbb1e8a218c0d3881b079a176a03bc0b7008e01cc02b85d5133e07bc0e0407383ba2132023c07700e60224b2080951326077444d88c7127e465402389dc80e701cc044c1e5128501de0be807301d605840cc8147046202440cf809500225904b3a8557037a050c10d85c90b860e8c06b810d2cc501d605b83ef2922176202fc05f00660aba039c0f5026d019eb3a81c10a6a01dc0c6402783fa044c013405b80ce44e202ac04101c101360fe81c080970d242e940498c7600c632b80da805f074c3f8402b800a0b743238930804f01540a14005803a00c4316802704c20014527805b005e00ac6f28ddf0066377410f87e9248a180c1808d90805f0074018862d004e09840028a4f00b61e1c7008e09006637dc1808037009a3652015c01d006218b40138261000a293c0178dff006600aa017c383006100ae00e80310c5a009c1308005149e0e041ba8d5d1bae37246fa812b043e4d443f58ded101a0ff41994005800a012400e82d702e6021403c8111042e248a002c01d009200cc013803104c2016c03a8089000a00ac23b8bd30fd24914180886d1c6100ae0248005003a01d4019866b02661e1c0188c77070631fa002c01d004e016c0188261009200cc03a80890c5a0c040158c5318de00bc1f0800508e500ae3168bd300561fbc3da80f900e6012c69f40898cd631f47308e6f1a9e04ec3144075803a048c16b866b02010126013803104c218b402d801d009201d442a802f0fde1ed404480f901f634ba044c02700b6007416b8089017a459a044c0270062016c00e82d70cd6029c02080fb01e20e04764407581f637f2024c0310246022472a8e6d0f0e0e0c7354031809200a4013805b003a048c03a8fdf1b0e3f5c1808f75013e00c4714409f824601d40248089820a0cd203ac049004e016c09181111dc60124088802902463b6c18080490222009c00e812300ea3b3c0188d5e80eb048c024811102123832024c02700b6007409182d70cd6012403a803311ce0224180811703fa03d4271809f08ee31b462b89211951027e7b98d851242389a044c10b061a08d203ac02700b6048c03a4049804e) (q (ReplayFast.packedGroup 5 0x7e0ff802900222a040f2846e802f004400b81e50ef25874b3a804f0a69005e0ff80291501004e0098591002e00bc00f8035070a150a014c0290db600c4543402b811200b2014c01d03ea59d401d4019807a00ac037886323da00a40658019003a07d4020402b807e00ac514403f803a00f4037886323da00fc01480cb00830cfc0de85c30b9258bcb2d81c1039a050c02b8116807f00f400cc089003100f601e81c3018100f62f281ff038602d201dc33f00ee050a013c0270226073201cc00701125a1a01bc0a3008d006600c8046806b105405b403181a6011a017c0d1016d00b60568046805754d405b40298392011a012c069016d008eb498046803f526c05b4017886602da009c5d7016d002e2ea80b6800f010c0234005880e011a000c047000a001c00580432162000400981ed01ee4b6c17c801a802703cc003400b800e51bc0104007808e007c0008461000a010c029871d000e4b6c02580f729be0bec3e285ea800f0014000801f00a6294c23085e1001600240098017000e296c02880d700c202fc31f8537004615a4ac188ab00e1008e1e083c2800f001400f80530002124c529846114b2013c04680dd0002001c07b400b808e0014000801f00a6294c23080430186002c19e8039012e0a3c14696808017001400f80530002030c00e800b008205140088450803f00042308231003e0cf4012800108c208c400f833d011601fc064401f803e0004118846101ba002e10680010c7e0194005401f8002052405f800a801b079409b400180020014006801101d202dc02381ff001e007c1ef912f1bbe10cc261808314ed007e05f80df00aa06fc295860b23c9003e0ff8149260a55b43ad80bf053207e429580e3083d00360238005003a010c00f82791f56499a003c2112aaa02aca104005887e011c0e6800500fa105c00080a102ea024c03d8087020a14cc07b8131097615b401090b1137e00d43aa8a35113e28ca002c43f02ea10fc00282e7007610fc00282e7017e073400392db007a14ca002c00d087e003c8b98005222a0b7401580bf005d003e21f80230041003621f800d0062003c96d80e509f5003e21f8029039a105c072811b00f20204143828f010a0b7401f91150f06003a014c43f001a0394014400d8c7619041734001801a000421f402383fa0472006c1c3001a0b9c00082dd000a00dc01f802301b2016a011c047001a0b9c00082dd000a00dc0e1803f008a1e0c35c81cd01ca046c031808500f214cc00786e9005a224c44e91ed107a431c947400f8bc2003c8ee84fd0b0a008c095846707d9011602382e7227e45cc3d589bf009209ec27d403f808e) (ReplayFast.packedGroup 3 0x528de00040118005003a000c03e804d026207f4543802511ea29ec8f98561004e0632001c0050012000c003400980720012001c003003a1eda003c0891e510016010808900b1000e0b780018032000c00089d8800751bc0548417035a00040df801b07ce000c20b800b0055000e01b89f48003006400e81ff0052000420b81f511da019a000c01d005207fc0038011002e007c0048015000208c410d805f0cd6000c01980ed2ada03a453b808914fe439445688290009000e11880d7067a4c140a480bf236e14aa000c1ff000600340ff80030002007c004802914e6003c53b80e10025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37437 : (runProg 6 (evenMask 217) (s37437,get4 s37437 0) p37437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h40 h63 h64 h70 h78 h87 h90 h94 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R (R Z7522 u28 28) u94 94),(R u1 Z3 1)⟩,⟨Z820,Z5016,Z820,Z820⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6442,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z177,Z3800,(R Z7647 u28 28),Z177⟩,⟨Z1028,(R (R Z5306 u63 63) u127 127),Z1028,Z1028⟩,⟨(R Z1863 u40 40),(R Z6747 u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2652,Z7189,Z2652,Z2652⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4296,(R Z7744 u28 28),(R (R Z377 u16 16) u40 40)⟩,⟨(R u87 Z1187 87),Z5693,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2076,(R (R Z6842 u28 28) u40 40),Z2076,Z2076⟩,⟨(R Z2834 u127 127),(R Z7328 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z597,Z4769,Z597,Z597⟩,⟨(R u26 Z1324 26),(R Z5994 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2236 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3185 126),(R Z7414 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7554 u40 40),(R u65 Z32 65)⟩,⟨Z921,Z5047,Z921,Z921⟩,⟨(R Z1674 u94 94),(R Z6540 u28 28),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2519 113),Z7069,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3858,(R Z7666 u64 64),Z193⟩,⟨(R u87 Z1071 87),Z5382,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1885,(R Z6775 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z7232 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z405 u70 70),Z4496,(R (R Z7768 u28 28) u64 64),(R Z405 u70 70)⟩,⟨Z1213,Z5768,Z1213,Z1213⟩,⟨Z2092,Z6860,Z2092,Z2092⟩,⟨Z2873,(R Z7348 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z617,(R Z4810 u124 124),Z617,Z617⟩,⟨Z1393,(R (R Z6080 u40 40) u70 70),Z1393,Z1393⟩,⟨(R u43 Z2252 43),(R Z6964 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3319,(R Z7433 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R (R Z7588 u28 28) u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z969 87),Z5215,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1772,(R Z6630 u40 40),Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z7112 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4020,(R Z7689 u28 28),(R Z269 u14 14)⟩,⟨Z1107,Z5445,Z1107,Z1107⟩,⟨Z1950,Z6794,Z1950,Z1950⟩,⟨(R Z2755 u62 62),(R Z7260 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4588 u63 63) u127 127),(R Z7787 u94 94),(R u78 Z486 78)⟩,⟨(R u87 Z1231 87),(R (R Z5813 u63 63) u127 127),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2175,(R Z6888 u70 70),Z2175,Z2175⟩,⟨Z2891,(R (R Z7367 u16 16) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R Z4893 u63 63) u127 127),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6298,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z6981 u64 64) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3380,(R (R Z7455 u40 40) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7617 u64 64),Z139⟩,⟨Z1002,(R (R Z5276 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u107 Z1815 107),(R Z6723 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z7155,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4194,(R (R Z7722 u40 40) u64 64),(R u87 Z334 87)⟩,⟨(R Z1144 u70 70),Z5495,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6819 u28 28),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u126 Z2778 126),(R Z7303 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4692 u63 63) u127 127),Z7813,(R u107 Z548 107)⟩,⟨Z1247,(R (R Z5856 u63 63) u127 127),Z1247,Z1247⟩,⟨(R u43 Z2213 43),(R (R Z6918 u16 16) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z7389 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z775,Z4945,Z775,Z775⟩,⟨(R u29 Z1521 29),(R Z6364 u28 28),(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7004 u70 70) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3463,(R Z7477 u40 40),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7526 u28 28),(R u65 Z19 65)⟩,⟨Z828,Z5025,Z828,Z828⟩,⟨Z1656,(R Z6460 u94 94),Z1656,Z1656⟩,⟨(R u113 Z2507 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3816,(R (R Z7651 u28 28) u64 64),Z181⟩,⟨Z1032,(R Z5324 u124 124),Z1032,Z1032⟩,⟨Z1870,Z6756,Z1870,Z1870⟩,⟨Z2666,(R Z7193 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z386,(R (R Z4312 u63 63) u127 127),(R (R Z7748 u28 28) u40 40),Z386⟩,⟨(R u87 Z1191 87),(R (R Z5701 u63 63) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2080,(R Z6846 u28 28),Z2080,Z2080⟩,⟨Z2847,(R (R Z7334 u16 16) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z604,Z4779,Z604,Z604⟩,⟨(R (R u26 Z1330 26) u28 28),Z6010,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u107 Z2240 107),(R Z6941 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7419,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7567,(R u1 Z37 1)⟩,⟨(R Z931 u90 90),(R (R (R Z5055 u63 63) u124 124) u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6580 u40 40) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7076 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3862,(R Z7673 u40 40),(R u1 Z206 1)⟩,⟨Z1095,(R (R Z5389 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1889,Z6779,Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z7240,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4512 u63 63) u127 127),(R Z7772 u94 94),(R u65 Z437 65)⟩,⟨Z1217,Z5775,Z1217,Z1217⟩,⟨Z2096,(R Z6868 u64 64),Z2096,Z2096⟩,⟨Z2878,(R (R Z7354 u16 16) u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4863,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1407,Z6182,Z1407,Z1407⟩,⟨(R u107 Z2273 107),(R Z6968 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3327,(R Z7438 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R Z7597 u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z979 87),Z5248,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1776,(R (R Z6672 u40 40) u64 64),Z1776,Z1776⟩,⟨(R u113 Z2556 113),(R Z7127 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4046 u63 63) u127 127),(R (R Z7696 u28 28) u64 64),(R Z273 u14 14)⟩,⟨Z1111,(R (R Z5453 u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1965 u40 40),(R Z6800 u40 40),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2759 u62 62),(R Z7280 u40 40),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4620 u63 63) u127 127),(R Z7791 u94 94),(R u78 Z498 78)⟩,⟨(R u87 Z1235 87),(R (R Z5827 u63 63) u127 127),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2179,(R Z6893 u70 70),Z2179,Z2179⟩,⟨(R u113 Z2924 113),(R (R Z7371 u16 16) u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4900 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1468 29),(R Z6312 u28 28),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z6990 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,(R Z7459 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R Z7626 u64 64),Z158⟩,⟨(R Z1014 u28 28),Z5285,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1828 107),(R (R Z6730 u64 64) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7160 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z341,Z4224,(R Z7732 u64 64),Z341⟩,⟨(R u87 Z1175 87),(R Z5503 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2018 u40 40),Z6824,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2787,(R Z7308 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4706 u63 63) u127 127),(R (R Z7822 u40 40) u64 64),(R u107 Z557 107)⟩,⟨(R u29 (R u26 Z1261 26) 29),(R (R Z5865 u63 63) u127 127),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u43 Z2223 43),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),Z7398,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4951 u63 63) u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u29 Z1573 29),Z6402,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7008 u64 64) u70 70) u94 94),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3488,Z7481,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7535 u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5032,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1660,Z6478,Z1660,Z1660⟩,⟨(R u113 Z2511 113),(R Z7057 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3825,(R Z7655 u94 94),Z185⟩,⟨Z1036,Z5373,Z1036,Z1036⟩,⟨Z1876,(R Z6766 u16 16),Z1876,Z1876⟩,⟨(R Z2675 u124 124),Z7200,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z397,Z4352,(R (R Z7755 u28 28) u40 40),Z397⟩,⟨(R u87 Z1195 87),(R Z5758 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2084,(R (R Z6850 u40 40) u94 94),Z2084,Z2084⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7338 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z608,Z4790,Z608,Z608⟩,⟨(R Z1383 u28 28),(R Z6044 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z6950 u70 70) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7424 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7572 u40 40),(R u1 Z42 1)⟩,⟨Z936,Z5201,Z936,Z936⟩,⟨Z1731,(R (R Z6598 u64 64) u94 94),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z7088,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R (R Z7677 u40 40) u64 64),(R u65 Z237 65)⟩,⟨Z1099,(R (R Z5396 u63 63) u127 127),Z1099,Z1099⟩,⟨(R u45 Z1905 45),(R Z6784 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2719 113),(R (R Z7248 u28 28) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z4562,(R Z7777 u94 94),Z459⟩,⟨Z1221,(R Z5780 u124 124),Z1221,Z1221⟩,⟨Z2100,(R Z6872 u40 40),Z2100,Z2100⟩,⟨Z2882,(R (R Z7359 u16 16) u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4868,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1411,(R (R Z6260 u16 16) u94 94),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R Z6972 u28 28) u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R Z7445 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R Z7601 u94 94),(R u65 Z116 65)⟩,⟨Z989,Z5254,Z989,Z989⟩,⟨Z1780,Z6690,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z7133 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z4064,(R Z7703 u94 94),Z309⟩,⟨Z1115,Z5477,Z1115,Z1115⟩,⟨Z1970,(R Z6805 u64 64),Z1970,Z1970⟩,⟨(R u126 Z2769 126),(R Z7294 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z512,(R (R Z4646 u63 63) u127 127),(R (R Z7796 u64 64) u94 94),Z512⟩,⟨Z1239,(R (R Z5834 u63 63) u127 127),Z1239,Z1239⟩,⟨Z2201,(R (R Z6900 u64 64) u70 70),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z7379 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z752,Z4928,Z752,Z752⟩,⟨(R u29 Z1472 29),(R Z6328 u40 40),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z6995 u28 28) u40 40) u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3432,Z7464,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z162,Z3765,Z7635,Z162⟩,⟨Z1019,(R (R Z5291 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1840,Z6736,Z1840,Z1840⟩,⟨Z2639,(R Z7166 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u87 Z345 87),Z4240,(R (R Z7736 u28 28) u94 94),(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),Z5665,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2026,(R Z6829 u28 28),Z2026,Z2026⟩,⟨(R (R Z2812 u23 23) u63 63),(R (R Z7319 u16 16) u64 64),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4718 u63 63) u127 127),(R Z7835 u40 40),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1304 u90 90),Z5972,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2227 107),(R (R Z6928 u16 16) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7403,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z811,(R Z4963 u124 124),Z811,Z811⟩,⟨(R u87 Z1603 87),(R Z6414 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2478,(R (R Z7016 u40 40) u70 70),Z2478,Z2478⟩,⟨Z3496,(R Z7492 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7541,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1670,(R Z6492 u64 64),Z1670,Z1670⟩,⟨(R u113 Z2515 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3829,(R (R Z7659 u64 64) u94 94),Z189⟩,⟨Z1040,Z5377,Z1040,Z1040⟩,⟨Z1880,(R Z6771 u16 16),Z1880,Z1880⟩,⟨(R Z2679 u124 124),(R Z7218 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4368 u63 63) u127 127),(R Z7763 u28 28),(R Z401 u70 70)⟩,⟨(R u87 Z1199 87),Z5763,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2088,(R (R Z6855 u64 64) u94 94),Z2088,Z2088⟩,⟨Z2869,(R (R Z7342 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨Z613,(R (R Z4798 u63 63) u127 127),Z613,Z613⟩,⟨Z1389,(R Z6056 u70 70),Z1389,Z1389⟩,⟨(R u43 Z2248 43),(R Z6960 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3310,(R Z7428 u40 40),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7577 u64 64),(R u65 Z63 65)⟩,⟨Z960,(R Z5205 u124 124),Z960,Z960⟩,⟨Z1756,Z6610,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z7108 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3976,(R Z7684 u64 64),Z251⟩,⟨Z1103,(R Z5409 u124 124),Z1103,Z1103⟩,⟨(R u109 Z1930 109),Z6788,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7255 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u26 Z473 26),Z4570,(R (R Z7782 u40 40) u94 94),(R u26 Z473 26)⟩,⟨(R Z1226 u23 23),(R (R (R Z5787 u63 63) u124 124) u127 127),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6883 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2886,(R (R Z7363 u16 16) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4879,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1447,(R (R Z6272 u16 16) u40 40),Z1447,Z1447⟩,⟨(R u45 Z2306 45),(R (R Z6976 u40 40) u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,(R Z7451 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R Z7606 u40 40),(R u65 Z126 65)⟩,⟨Z995,Z5270,Z995,Z995⟩,⟨(R u43 Z1789 43),(R Z6718 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7141 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4117 u63 63) u127 127),Z7709,(R u87 Z329 87)⟩,⟨Z1128,Z5484,Z1128,Z1128⟩,⟨(R Z1990 u110 110),(R Z6812 u40 40),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2774 126),(R (R Z7298 u16 16) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4674,(R Z7805 u40 40),(R u43 Z531 43)⟩,⟨Z1243,(R (R Z5849 u63 63) u127 127),Z1243,Z1243⟩,⟨Z2205,(R (R Z6908 u70 70) u94 94),Z2205,Z2205⟩,⟨(R u26 Z2962 26),(R (R Z7385 u16 16) u40 40),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z764,(R (R Z4936 u63 63) u127 127),Z764,Z764⟩,⟨(R u29 Z1477 29),Z6344,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3437,Z7471,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z173,Z3793,(R (R Z7643 u28 28) u94 94),Z173⟩,⟨Z1024,Z5299,Z1024,Z1024⟩,⟨(R Z1858 u40 40),Z6740,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2647,(R (R Z7179 u16 16) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z354,Z4268,(R (R (R Z7740 u28 28) u64 64) u94 94),Z354⟩,⟨(R u87 Z1183 87),(R (R Z5679 u63 63) u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,(R Z6838 u64 64),Z2044,Z2044⟩,⟨(R u87 Z2820 87),(R (R Z7323 u16 16) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4728 u63 63) u124 124) u127 127),(R Z7845 u64 64),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1314 26),Z5984,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2232 107),(R Z6932 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7408,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z5001 u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z6426 u40 40),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R Z2483 u110 110),(R (R Z7022 u40 40) u70 70),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3505,(R Z7506 u40 40),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7523 u28 28),(R u1 Z4 1)⟩,⟨Z821,(R Z5018 u124 124),Z821,Z821⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6446 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R Z7027 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z3810,(R Z7648 u28 28),Z178⟩,⟨Z1029,(R Z5307 u124 124),Z1029,Z1029⟩,⟨Z1864,Z6752,Z1864,Z1864⟩,⟨Z2660,Z7190,Z2660,Z2660⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4300,(R Z7745 u28 28),(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1188 87),(R (R Z5697 u63 63) u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2077,(R Z6843 u28 28),Z2077,Z2077⟩,⟨Z2840,(R (R Z7331 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨Z599,Z4772,Z599,Z599⟩,⟨(R u26 Z1325 26),(R Z5996 u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2237 107),(R Z6938 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3186 126),Z7415,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R (R Z7556 u40 40) u64 64),(R u65 Z34 65)⟩,⟨Z922,(R Z5048 u124 124),Z922,Z922⟩,⟨(R Z1675 u94 94),(R (R Z6548 u28 28) u40 40),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2521 113),Z7070,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3859,(R Z7667 u40 40),Z194⟩,⟨(R u87 Z1072 87),Z5384,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1886,(R Z6776 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2699 49),Z7233,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z406,(R (R Z4509 u63 63) u127 127),(R Z7769 u94 94),Z406⟩,⟨Z1214,(R Z5771 u124 124),Z1214,Z1214⟩,⟨Z2093,(R Z6862 u64 64),Z2093,Z2093⟩,⟨Z2874,(R Z7351 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z618,(R (R Z4812 u63 63) u127 127),Z618,Z618⟩,⟨Z1394,(R (R Z6100 u64 64) u70 70),Z1394,Z1394⟩,⟨(R u107 Z2269 107),(R (R Z6965 u40 40) u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z7434 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R Z7593 u28 28),(R u65 Z71 65)⟩,⟨Z970,Z5218,Z970,Z970⟩,⟨Z1773,(R Z6654 u40 40),Z1773,Z1773⟩,⟨(R u113 Z2553 113),Z7113,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z4032,(R (R Z7691 u28 28) u40 40),Z270⟩,⟨Z1108,Z5446,Z1108,Z1108⟩,⟨Z1961,(R Z6796 u28 28),Z1961,Z1961⟩,⟨(R Z2756 u62 62),(R Z7261 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z489,Z4604,(R Z7788 u94 94),Z489⟩,⟨(R u87 Z1232 87),(R (R (R Z5815 u63 63) u124 124) u127 127),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2176,(R Z6889 u70 70),Z2176,Z2176⟩,⟨Z2892,(R (R Z7368 u16 16) u94 94),Z2892,Z2892⟩⟩,⟨⟨Z724,(R Z4895 u124 124),Z724,Z724⟩,⟨(R (R Z1463 u90 90) u124 124),Z6302,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6982 u28 28) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,(R Z7456 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7618 u40 40),Z141⟩,⟨Z1005,Z5281,Z1005,Z1005⟩,⟨(R u107 Z1818 107),(R Z6724 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R Z7157 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z4196,(R Z7726 u64 64),Z335⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z5498 u63 63) u127 127),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1996,(R Z6820 u94 94),Z1996,Z1996⟩,⟨Z2779,(R Z7304 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z4694,(R Z7816 u64 64),(R u107 Z551 107)⟩,⟨Z1253,(R (R Z5859 u63 63) u127 127),Z1253,Z1253⟩,⟨(R u43 Z2214 43),(R (R Z6919 u16 16) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3002 43),(R Z7390 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z776,Z4947,Z776,Z776⟩,⟨(R u29 (R u26 Z1524 26) 29),(R Z6378 u40 40),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7005 u70 70) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3464,(R (R Z7478 u40 40) u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7527 u28 28),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5026 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,(R Z6469 u40 40),Z1657,Z1657⟩,⟨(R u113 Z2508 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3817,(R Z7652 u94 94),Z182⟩,⟨Z1033,(R (R Z5326 u63 63) u127 127),Z1033,Z1033⟩,⟨Z1873,(R Z6758 u40 40),Z1873,Z1873⟩,⟨Z2667,Z7194,Z2667,Z2667⟩⟩,⟨⟨Z388,Z4324,(R Z7751 u28 28),Z388⟩,⟨(R u87 Z1192 87),(R (R Z5704 u63 63) u127 127),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2081,(R (R Z6847 u28 28) u64 64),Z2081,Z2081⟩,⟨Z2853,(R Z7335 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z605,(R Z4781 u124 124),Z605,Z605⟩,⟨(R (R u26 Z1331 26) u28 28),Z6012,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2241 107),(R Z6942 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7420,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7568 u28 28),(R u1 Z38 1)⟩,⟨Z932,Z5198,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6588 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z7078,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3863,(R Z7674 u40 40),(R u65 Z231 65)⟩,⟨Z1096,Z5392,Z1096,Z1096⟩,⟨Z1890,Z6780,Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z7242 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4554,(R Z7774 u94 94),(R u65 Z440 65)⟩,⟨Z1218,(R Z5776 u124 124),Z1218,Z1218⟩,⟨Z2097,(R Z6869 u40 40),Z2097,Z2097⟩,⟨Z2879,(R (R (R Z7356 u16 16) u28 28) u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4864,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1408,(R Z6242 u16 16),Z1408,Z1408⟩,⟨(R u107 Z2275 107),(R Z6969 u70 70),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,Z7442,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R Z7598 u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z980 87),Z5251,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1777,Z6674,Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R (R Z7128 u28 28) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,(R (R Z4047 u63 63) u127 127),(R Z7697 u94 94),Z300⟩,⟨Z1112,(R (R Z5472 u63 63) u127 127),Z1112,Z1112⟩,⟨(R Z1966 u40 40),Z6801,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2760 u62 62),(R (R Z7282 u40 40) u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z500,Z4628,(R Z7792 u94 94),Z500⟩,⟨(R u87 Z1236 87),Z5828,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2195,(R (R Z6895 u40 40) u70 70),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z7372 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4902 u63 63) u124 124) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1469 29),(R Z6314 u94 94),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z6991 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,(R (R Z7460 u64 64) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3762,(R Z7629 u64 64),Z159⟩,⟨Z1016,Z5287,Z1016,Z1016⟩,⟨(R u107 Z1830 107),(R Z6732 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7161 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z342 87),Z4232,(R (R Z7733 u28 28) u94 94),(R u87 Z342 87)⟩,⟨(R u87 Z1176 87),(R (R Z5505 u63 63) u127 127),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2020 u40 40),Z6825,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z7311 u16 16) u94 94),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4708 u63 63) u127 127),(R Z7826 u64 64),(R u107 Z558 107)⟩,⟨Z1296,(R (R (R Z5867 u63 63) u124 124) u127 127),Z1296,Z1296⟩,⟨(R u43 Z2224 43),(R (R Z6924 u16 16) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),Z7399,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z807 78),Z4954,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u29 Z1575 29),Z6404,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7010 u40 40) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3489,(R Z7482 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R Z7536 u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5035 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1661,Z6480,Z1661,Z1661⟩,⟨(R u113 Z2512 113),(R (R Z7058 u16 16) u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3826,(R Z7656 u94 94),Z186⟩,⟨Z1037,Z5374,Z1037,Z1037⟩,⟨Z1877,(R Z6767 u16 16),Z1877,Z1877⟩,⟨(R Z2676 u124 124),(R Z7201 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z398,Z4354,(R (R Z7757 u28 28) u40 40),Z398⟩,⟨(R u87 Z1196 87),(R (R Z5760 u63 63) u127 127),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2085,(R Z6851 u94 94),Z2085,Z2085⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7339 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z610,Z4791,Z610,Z610⟩,⟨(R Z1384 u28 28),(R Z6050 u70 70),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2245 43),(R (R Z6953 u40 40) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3304 126),(R Z7425 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7573,(R u1 Z43 1)⟩,⟨(R Z957 u23 23),Z5202,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1742,(R (R Z6599 u64 64) u94 94),Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R Z7089 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7678,(R u65 Z239 65)⟩,⟨Z1100,(R (R Z5402 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u109 Z1918 109),Z6785,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R (R Z7251 u28 28) u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u26 Z462 26),Z4564,(R Z7778 u94 94),(R u26 Z462 26)⟩,⟨(R Z1222 u23 23),(R (R Z5782 u63 63) u127 127),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2101,(R (R Z6873 u40 40) u64 64),Z2101,Z2101⟩,⟨Z2883,(R (R Z7360 u16 16) u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z657 109),(R Z4873 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1412,(R Z6262 u16 16),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z6973 u70 70) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,(R (R Z7447 u28 28) u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R Z7602 u94 94),(R u65 Z117 65)⟩,⟨Z990,(R Z5255 u124 124),Z990,Z990⟩,⟨Z1781,(R Z6713 u70 70),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z7138 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),Z4088,(R (R Z7704 u64 64) u94 94),(R Z321 u23 23)⟩,⟨Z1121,(R Z5478 u124 124),Z1121,Z1121⟩,⟨Z1972,Z6806,Z1972,Z1972⟩,⟨Z2770,(R Z7295 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4648 u63 63) u127 127),(R Z7797 u40 40),(R u43 Z519 43)⟩,⟨Z1240,(R (R (R Z5836 u63 63) u124 124) u127 127),Z1240,Z1240⟩,⟨(R Z2202 u110 110),(R Z6904 u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2942,(R (R Z7382 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z753,Z4930,Z753,Z753⟩,⟨(R u29 Z1473 29),Z6330,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R (R Z6997 u28 28) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,Z7466,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3767,(R Z7637 u40 40),Z164⟩,⟨Z1020,Z5293,Z1020,Z1020⟩,⟨Z1841,Z6737,Z1841,Z1841⟩,⟨Z2642,(R Z7173 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R u87 Z346 87),(R Z4244 u124 124),(R (R Z7737 u28 28) u94 94),(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),Z5667,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2032,(R Z6830 u94 94),Z2032,Z2032⟩,⟨(R (R Z2813 u23 23) u63 63),(R Z7320 u16 16),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4719 u63 63) u127 127),(R (R Z7836 u40 40) u64 64),(R Z587 u16 16)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5976,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2228 107),(R (R Z6929 u16 16) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7404,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z812,(R (R Z4965 u63 63) u127 127),Z812,Z812⟩,⟨Z1604,(R Z6416 u94 94),Z1604,Z1604⟩,⟨Z2480,(R Z7018 u70 70),Z2480,Z2480⟩,⟨Z3498,Z7496,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7545 u64 64),(R u65 Z28 65)⟩,⟨Z883,Z5043,Z883,Z883⟩,⟨Z1671,(R Z6500 u94 94),Z1671,Z1671⟩,⟨(R u113 Z2516 113),(R Z7063 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3830,(R Z7661 u40 40),Z190⟩,⟨Z1041,Z5378,Z1041,Z1041⟩,⟨Z1881,(R Z6772 u16 16),Z1881,Z1881⟩,⟨(R Z2680 u124 124),(R Z7228 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z402 u70 70),Z4474,(R Z7764 u28 28),(R Z402 u70 70)⟩,⟨(R u87 Z1200 87),Z5764,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2089,(R Z6857 u40 40),Z2089,Z2089⟩,⟨Z2870,(R (R Z7343 u16 16) u28 28),Z2870,Z2870⟩⟩,⟨⟨Z614,Z4801,Z614,Z614⟩,⟨Z1390,(R (R Z6066 u70 70) u94 94),Z1390,Z1390⟩,⟨(R u43 Z2249 43),(R (R Z6961 u28 28) u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7429,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R Z7578 u28 28),(R u65 Z64 65)⟩,⟨(R Z962 u23 23),(R (R Z5207 u63 63) u127 127),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1768,Z6614,Z1768,Z1768⟩,⟨(R u113 Z2549 113),(R Z7109 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z260,Z3984,(R Z7686 u64 64),Z260⟩,⟨Z1104,(R (R Z5411 u63 63) u127 127),Z1104,Z1104⟩,⟨(R u109 Z1931 109),Z6790,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2737,(R (R Z7256 u28 28) u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u26 Z475 26),Z4572,(R (R Z7783 u40 40) u94 94),(R u26 Z475 26)⟩,⟨(R u87 Z1228 87),(R (R Z5795 u63 63) u127 127),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6885 u16 16) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2888,Z2888⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4880 u124 124),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1456,(R (R Z6289 u16 16) u64 64),Z1456,Z1456⟩,⟨(R u45 Z2310 45),(R Z6977 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3373,(R (R Z7452 u28 28) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,Z7608,(R u65 Z127 65)⟩,⟨Z996,Z5271,Z996,Z996⟩,⟨(R u43 Z1792 43),(R Z6719 u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,(R (R Z4118 u63 63) u127 127),Z7710,Z331⟩,⟨Z1134,(R Z5485 u124 124),Z1134,Z1134⟩,⟨(R (R Z1991 u70 70) u110 110),Z6813,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u126 Z2775 126),(R Z7300 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4676,(R (R Z7807 u40 40) u64 64),(R u107 Z542 107)⟩,⟨Z1244,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1244,Z1244⟩,⟨(R Z2206 u110 110),(R Z6909 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2978 126),(R (R Z7386 u16 16) u40 40),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z772,Z4942,Z772,Z772⟩,⟨(R u29 Z1480 29),(R Z6348 u64 64),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7001 u70 70) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3439,(R Z7474 u40 40),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z174,Z3794,(R Z7644 u28 28),Z174⟩,⟨Z1025,(R (R Z5302 u63 63) u127 127),Z1025,Z1025⟩,⟨(R Z1859 u40 40),(R Z6742 u40 40),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2648,(R Z7180 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z356,Z4274,(R Z7741 u28 28),Z356⟩,⟨(R u87 Z1184 87),Z5682,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,(R (R Z6839 u28 28) u94 94),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R Z7324 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4748 u124 124),(R Z7847 u64 64),(R (R Z591 u16 16) u28 28)⟩,⟨(R u26 Z1315 26),(R Z5989 u28 28),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2233 107),(R Z6933 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R Z7410 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z817 78),Z5013,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1625,Z6430,Z1625,Z1625⟩,⟨(R Z2484 u110 110),(R (R Z7023 u40 40) u70 70),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3506,Z7507,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z7524 u28 28),(R u1 Z8 1)⟩,⟨Z822,(R (R Z5020 u63 63) u127 127),Z822,Z822⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6456 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3811,(R Z7649 u28 28),Z179⟩,⟨Z1030,(R (R Z5309 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1866,(R Z6754 u28 28),Z1866,Z1866⟩,⟨Z2661,Z7191,Z2661,Z2661⟩⟩,⟨⟨Z384,(R Z4304 u124 124),(R Z7746 u28 28),Z384⟩,⟨(R u87 Z1189 87),Z5698,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2078,(R Z6844 u28 28),Z2078,Z2078⟩,⟨Z2841,(R Z7332 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z602,Z4775,Z602,Z602⟩,⟨(R u26 Z1326 26),(R Z6006 u40 40),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2238 107),(R Z6939 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3189 126),(R Z7417 u40 40),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7558,Z35⟩,⟨Z928,(R (R Z5050 u63 63) u127 127),Z928,Z928⟩,⟨(R Z1677 u94 94),(R Z6552 u28 28),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2522,(R Z7073 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3860,Z7669,(R u1 Z195 1)⟩,⟨Z1078,Z5385,Z1078,Z1078⟩,⟨Z1887,(R Z6777 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2700 49),(R Z7238 u28 28),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4510 u63 63) u127 127),(R (R Z7770 u40 40) u94 94),(R u1 Z414 1)⟩,⟨Z1215,(R (R Z5773 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2094,(R Z6863 u40 40),Z2094,Z2094⟩,⟨Z2876,(R (R Z7352 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4848 u63 63) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1395,Z6118,Z1395,Z1395⟩,⟨(R u107 Z2270 107),(R Z6966 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z7435 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3680,(R Z7595 u28 28),(R Z87 u70 70)⟩,⟨Z971,(R Z5219 u124 124),Z971,Z971⟩,⟨Z1774,(R Z6658 u40 40),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R Z7117 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4036,(R Z7693 u28 28),(R Z271 u14 14)⟩,⟨Z1109,Z5449,Z1109,Z1109⟩,⟨Z1962,(R Z6797 u94 94),Z1962,Z1962⟩,⟨Z2757,(R Z7263 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z492 78),Z4608,(R Z7789 u94 94),(R u78 Z492 78)⟩,⟨(R u87 Z1233 87),(R (R Z5822 u63 63) u127 127),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2177,(R Z6890 u70 70),Z2177,Z2177⟩,⟨Z2893,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4897 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6304,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6984 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,(R Z7457 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z146,Z3759,(R Z7619 u40 40),Z146⟩,⟨Z1008,(R Z5282 u124 124),Z1008,Z1008⟩,⟨(R u107 Z1819 107),(R (R Z6725 u40 40) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7158 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4206,(R Z7729 u64 64),(R u87 Z336 87)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5500 u124 124),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2008,Z6821,Z2008,Z2008⟩,⟨(R u126 Z2780 126),(R Z7305 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4696,(R Z7819 u40 40),(R u107 Z554 107)⟩,⟨Z1254,(R (R (R Z5861 u63 63) u124 124) u127 127),Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R (R Z6920 u16 16) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3007 43),(R (R Z7391 u16 16) u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z804 78),Z4948,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u26 Z1530 26),Z6384,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2435,(R (R Z7006 u70 70) u94 94),Z2435,Z2435⟩,⟨Z3465,Z7479,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7532 u94 94),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5028 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,Z6474,Z1658,Z1658⟩,⟨(R u113 Z2509 113),(R Z7053 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3818,(R Z7653 u94 94),Z183⟩,⟨Z1034,Z5357,Z1034,Z1034⟩,⟨Z1874,(R Z6764 u16 16),Z1874,Z1874⟩,⟨Z2670,(R Z7196 u40 40),Z2670,Z2670⟩⟩,⟨⟨Z389,Z4338,(R (R Z7753 u28 28) u64 64),Z389⟩,⟨(R u87 Z1193 87),(R (R (R Z5706 u63 63) u124 124) u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2082,(R Z6848 u94 94),Z2082,Z2082⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7336 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z606,(R (R Z4783 u63 63) u127 127),Z606,Z606⟩,⟨Z1360,(R Z6028 u64 64),Z1360,Z1360⟩,⟨Z2242,(R Z6943 u70 70),Z2242,Z2242⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7422 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z7569 u94 94),(R u1 Z39 1)⟩,⟨(R Z933 u90 90),Z5199,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6596 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z7079,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7675 u40 40),(R u65 Z232 65)⟩,⟨Z1097,Z5393,Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z6781,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R (R Z7775 u64 64) u94 94),(R u65 Z446 65)⟩,⟨Z1219,(R (R Z5778 u63 63) u127 127),Z1219,Z1219⟩,⟨Z2098,(R Z6870 u40 40),Z2098,Z2098⟩,⟨Z2880,(R (R Z7357 u16 16) u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4865 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1409,(R Z6244 u16 16),Z1409,Z1409⟩,⟨(R u107 Z2277 107),(R (R Z6970 u64 64) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,(R Z7443 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R (R Z7599 u40 40) u94 94),(R u1 Z100 1)⟩,⟨(R u87 Z981 87),Z5252,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1778,Z6678,Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R Z7129 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z302,(R (R Z4048 u63 63) u127 127),(R (R Z7699 u40 40) u94 94),Z302⟩,⟨Z1113,Z5473,Z1113,Z1113⟩,⟨(R Z1967 u40 40),Z6802,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u126 Z2762 126),(R Z7292 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4632,(R (R Z7793 u64 64) u94 94),(R u78 Z503 78)⟩,⟨(R u87 Z1237 87),(R Z5829 u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2196,(R Z6897 u70 70),Z2196,Z2196⟩,⟨(R u113 Z2930 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z750,Z4921,Z750,Z750⟩,⟨(R u29 Z1470 29),(R Z6316 u94 94),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z6992 u28 28) u70 70) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,(R Z7462 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7633 u28 28),Z160⟩,⟨Z1017,Z5288,Z1017,Z1017⟩,⟨Z1833,Z6733,Z1833,Z1833⟩,⟨Z2633,(R (R Z7162 u40 40) u64 64),Z2633,Z2633⟩⟩,⟨⟨(R u87 Z343 87),Z4234,(R (R Z7734 u28 28) u94 94),(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),(R (R (R Z5507 u63 63) u124 124) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2021 u40 40),Z6827,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2810 u23 23),(R (R Z7314 u16 16) u40 40),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z559,(R Z4712 u124 124),(R Z7833 u40 40),Z559⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (R Z5870 u63 63) u124 124) u127 127),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2225 43),(R (R (R Z6926 u16 16) u40 40) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7401 u28 28),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z808,Z4958,Z808,Z808⟩,⟨Z1578,Z6406,Z1578,Z1578⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7014 u70 70),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3491,(R Z7485 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7538 u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5039 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1668,Z6482,Z1668,Z1668⟩,⟨(R u113 Z2513 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3827,(R Z7657 u94 94),Z187⟩,⟨Z1038,Z5375,Z1038,Z1038⟩,⟨Z1878,(R (R Z6769 u16 16) u28 28),Z1878,Z1878⟩,⟨Z2677,Z7215,Z2677,Z2677⟩⟩,⟨⟨Z399,Z4356,(R (R (R Z7758 u28 28) u40 40) u64 64),Z399⟩,⟨(R u87 Z1197 87),Z5761,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2086,(R Z6852 u94 94),Z2086,Z2086⟩,⟨Z2867,(R Z7340 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z611,Z4795,Z611,Z611⟩,⟨Z1387,(R Z6052 u70 70),Z1387,Z1387⟩,⟨(R u43 Z2246 43),(R (R Z6958 u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3305 126),Z7426,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7574,(R u1 Z44 1)⟩,⟨(R Z958 u23 23),Z5203,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1754,(R (R Z6600 u64 64) u94 94),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z7098 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3881,(R Z7681 u64 64),(R Z244 u70 70)⟩,⟨Z1101,(R (R Z5407 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u109 Z1924 109),Z6786,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z7252 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z463,Z4566,(R Z7779 u94 94),Z463⟩,⟨(R Z1223 u23 23),(R Z5783 u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6875,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2884,(R (R (R Z7361 u16 16) u28 28) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4875 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1444,(R Z6264 u16 16),Z1444,Z1444⟩,⟨(R u45 Z2300 45),(R Z6974 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,(R Z7448 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7603 u94 94),(R u65 Z118 65)⟩,⟨Z992,(R (R Z5257 u63 63) u127 127),Z992,Z992⟩,⟨Z1782,(R (R Z6715 u16 16) u70 70),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R (R Z7139 u40 40) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),Z4108,Z7707,(R Z323 u23 23)⟩,⟨Z1122,(R (R Z5480 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1975,(R Z6808 u28 28),Z1975,Z1975⟩,⟨(R u126 Z2771 126),(R Z7296 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4670 u63 63) u127 127),(R Z7803 u40 40),(R u43 Z522 43)⟩,⟨Z1241,(R (R Z5842 u63 63) u127 127),Z1241,Z1241⟩,⟨(R Z2203 u110 110),(R Z6905 u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2946,(R (R Z7383 u16 16) u40 40),Z2946,Z2946⟩⟩,⟨⟨Z755,Z4931,Z755,Z755⟩,⟨(R u29 Z1474 29),Z6332,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R (R Z6998 u28 28) u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R Z7467 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z165,Z3769,Z7638,Z165⟩,⟨Z1021,(R (R Z5297 u63 63) u127 127),Z1021,Z1021⟩,⟨Z1847,(R Z6738 u28 28),Z1847,Z1847⟩,⟨Z2645,(R Z7177 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z348,(R (R Z4250 u63 63) u127 127),(R (R Z7738 u28 28) u94 94),Z348⟩,⟨(R u87 Z1181 87),(R Z5669 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,Z6831,Z2038,Z2038⟩,⟨(R u87 Z2817 87),(R Z7321 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4720 u63 63) u127 127),(R Z7837 u40 40),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 Z1312 26),Z5978,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2229 107),(R (R Z6930 u16 16) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3076 u28 28),(R Z7405 u40 40),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u78 Z814 78),Z4997,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u87 Z1606 87),Z6418,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2481,(R Z7020 u70 70),Z2481,Z2481⟩,⟨Z3500,(R Z7502 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7552 u40 40),(R u65 Z29 65)⟩,⟨(R u26 Z894 26),(R Z5044 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1672 u94 94),Z6528,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2517 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3831,Z7663,Z191⟩,⟨Z1042,(R Z5379 u124 124),Z1042,Z1042⟩,⟨Z1882,(R (R Z6773 u16 16) u40 40),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z7229 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u70 70),Z4484,(R (R Z7765 u28 28) u64 64),(R Z403 u70 70)⟩,⟨Z1201,(R Z5765 u124 124),Z1201,Z1201⟩,⟨Z2090,Z6858,Z2090,Z2090⟩,⟨Z2871,(R (R Z7344 u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z615,Z4805,Z615,Z615⟩,⟨Z1391,(R (R Z6068 u70 70) u94 94),Z1391,Z1391⟩,⟨(R u43 Z2250 43),(R (R Z6962 u70 70) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,Z7584,(R u65 Z65 65)⟩,⟨(R u87 Z967 87),Z5210,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1770,Z6618,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z7110,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3988,(R Z7687 u64 64),Z263⟩,⟨Z1105,(R (R Z5414 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1939,(R Z6792 u64 64),Z1939,Z1939⟩,⟨Z2746,(R Z7257 u94 94),Z2746,Z2746⟩⟩,⟨⟨(R u26 Z479 26),Z4574,(R (R Z7784 u40 40) u94 94),(R u26 Z479 26)⟩,⟨(R u87 Z1229 87),(R (R Z5806 u63 63) u127 127),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6886 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R (R Z7365 u16 16) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R Z4882 u63 63) u127 127),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1460 u90 90),(R (R Z6291 u16 16) u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2312 45),(R Z6978 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R Z7453 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7611 u64 64),(R u65 Z128 65)⟩,⟨Z999,Z5272,Z999,Z999⟩,⟨(R u43 Z1801 43),(R (R Z6721 u28 28) u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),(R Z7146 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4119 u63 63) u127 127),(R Z7711 u64 64),(R u87 Z332 87)⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z5487 u63 63) u127 127),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6817 u64 64),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2776,(R (R Z7301 u16 16) u40 40),Z2776,Z2776⟩⟩,⟨⟨(R u107 Z545 107),(R Z4684 u124 124),Z7810,(R u107 Z545 107)⟩,⟨Z1245,Z5853,Z1245,Z1245⟩,⟨(R u43 Z2211 43),(R Z6915 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 Z2989 126),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z773,Z4943,Z773,Z773⟩,⟨(R u29 Z1489 29),Z6350,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7002 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3460,(R Z7475 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z175,Z3795,(R Z7645 u28 28),Z175⟩,⟨Z1026,Z5303,Z1026,Z1026⟩,⟨Z1861,Z6745,Z1861,Z1861⟩,⟨Z2650,(R (R Z7182 u16 16) u40 40),Z2650,Z2650⟩⟩,⟨⟨Z359,Z4276,(R (R Z7742 u28 28) u40 40),Z359⟩,⟨(R u87 Z1185 87),(R (R Z5686 u63 63) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,(R Z6840 u28 28),Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R (R Z7326 u16 16) u40 40),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z592,(R (R Z4750 u63 63) u127 127),(R Z7848 u64 64),Z592⟩,⟨(R u26 Z1316 26),(R Z5991 u28 28),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2234 107),(R Z6934 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7411,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u78 Z818 78),Z5014,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1627,Z6434,Z1627,Z1627⟩,⟨(R Z2485 u110 110),(R (R Z7024 u40 40) u70 70),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3512,(R Z7511 u64 64),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R (R Z7525 u28 28) u40 40),(R u1 Z18 1)⟩,⟨Z823,Z5024,Z823,Z823⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z6458 u94 94),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3813,(R Z7650 u28 28),Z180⟩,⟨Z1031,(R (R (R Z5311 u63 63) u124 124) u127 127),Z1031,Z1031⟩,⟨Z1867,(R Z6755 u94 94),Z1867,Z1867⟩,⟨Z2664,(R Z7192 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z385,(R (R Z4310 u63 63) u127 127),(R (R Z7747 u28 28) u64 64),Z385⟩,⟨(R u87 Z1190 87),(R Z5699 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2079,(R Z6845 u28 28),Z2079,Z2079⟩,⟨Z2844,(R (R Z7333 u16 16) u28 28),Z2844,Z2844⟩⟩,⟨⟨Z603,Z4776,Z603,Z603⟩,⟨(R u26 Z1327 26),(R Z6008 u40 40),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),(R (R Z6940 u40 40) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3195 126),Z7418,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7560 u64 64),(R u1 Z36 1)⟩,⟨(R Z930 u90 90),(R (R Z5053 u63 63) u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1678,(R (R Z6578 u40 40) u94 94),Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z7075,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R Z7672 u64 64),(R u1 Z200 1)⟩,⟨(R Z1093 u93 93),Z5386,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1888,(R (R Z6778 u16 16) u64 64),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R Z7239 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4511 u63 63) u127 127),(R Z7771 u94 94),(R u65 Z434 65)⟩,⟨Z1216,Z5774,Z1216,Z1216⟩,⟨Z2095,Z6864,Z2095,Z2095⟩,⟨Z2877,(R (R (R Z7353 u16 16) u28 28) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4859,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,(R Z6168 u64 64),Z1400,Z1400⟩,⟨(R u107 Z2272 107),(R Z6967 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,Z7436,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R (R Z7596 u28 28) u64 64),Z88⟩,⟨Z972,(R (R Z5221 u63 63) u127 127),Z972,Z972⟩,⟨Z1775,(R (R Z6669 u40 40) u64 64),Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R Z7122 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4040 u124 124),(R Z7695 u28 28),(R Z272 u14 14)⟩,⟨Z1110,(R Z5451 u124 124),Z1110,Z1110⟩,⟨(R Z1964 u40 40),Z6798,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2758 u62 62),(R (R Z7264 u64 64) u94 94),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4618 u63 63) u127 127),(R (R Z7790 u64 64) u94 94),(R u78 Z496 78)⟩,⟨(R u87 Z1234 87),Z5824,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2178,(R (R Z6892 u70 70) u94 94),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z7370 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4898 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1467 29),Z6308,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2323 109),(R (R Z6986 u40 40) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,(R Z7458 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z152,Z3760,(R (R Z7622 u40 40) u64 64),Z152⟩,⟨(R Z1010 u28 28),(R (R Z5284 u63 63) u127 127),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u107 Z1827 107),(R Z6727 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7159 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4208,(R Z7731 u64 64),(R u87 Z340 87)⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z5502 u63 63) u127 127),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2017 u40 40),(R Z6823 u40 40),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2783,(R (R Z7306 u16 16) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z556 107),(R Z4700 u124 124),(R Z7820 u40 40),(R u107 Z556 107)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5863 u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u43 Z2222 43),(R (R (R Z6922 u16 16) u28 28) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),(R Z7392 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4949 u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1572,(R Z6400 u64 64),Z1572,Z1572⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7007 u70 70) u94 94),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3467,Z7480,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7534 u94 94),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5031,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,Z6476,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R Z7056 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3820,(R (R Z7654 u40 40) u94 94),Z184⟩,⟨Z1035,(R (R Z5362 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1875,(R Z6765 u16 16),Z1875,Z1875⟩,⟨Z2673,Z7197,Z2673,Z2673⟩⟩,⟨⟨Z396,Z4350,(R (R Z7754 u28 28) u40 40),Z396⟩,⟨(R u87 Z1194 87),Z5757,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2083,(R Z6849 u94 94),Z2083,Z2083⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7337 u16 16) u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z607,Z4789,Z607,Z607⟩,⟨Z1371,(R Z6042 u70 70),Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R (R Z6945 u64 64) u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7423,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7571,(R u1 Z41 1)⟩,⟨(R Z934 u90 90),Z5200,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6597 u64 64) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7086 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7676 u40 40),(R u65 Z233 65)⟩,⟨Z1098,(R Z5394 u124 124),Z1098,Z1098⟩,⟨(R u45 Z1898 45),(R Z6783 u28 28),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z7247 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z4558,(R (R Z7776 u40 40) u94 94),Z455⟩,⟨Z1220,Z5779,Z1220,Z1220⟩,⟨Z2099,(R Z6871 u40 40),Z2099,Z2099⟩,⟨Z2881,(R (R Z7358 u16 16) u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4867 u63 63) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1410,(R Z6246 u16 16),Z1410,Z1410⟩,⟨(R Z2294 u124 124),(R Z6971 u70 70),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3351,(R (R Z7444 u28 28) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R Z7600 u94 94),(R u65 Z115 65)⟩,⟨Z986,Z5253,Z986,Z986⟩,⟨Z1779,(R Z6685 u64 64),Z1779,Z1779⟩,⟨Z2574,(R (R Z7131 u28 28) u40 40),Z2574,Z2574⟩⟩,⟨⟨Z305,Z4062,(R Z7701 u94 94),Z305⟩,⟨Z1114,Z5475,Z1114,Z1114⟩,⟨(R Z1969 u40 40),Z6803,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u126 Z2768 126),(R Z7293 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4640 u124 124),(R (R Z7795 u64 64) u94 94),(R Z509 u90 90)⟩,⟨Z1238,(R (R Z5831 u63 63) u127 127),Z1238,Z1238⟩,⟨Z2197,(R Z6898 u70 70),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7377 u16 16) u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z751,Z4927,Z751,Z751⟩,⟨(R u29 Z1471 29),(R Z6326 u40 40),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2327 109),(R (R Z6993 u28 28) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3412,Z7463,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R Z7634 u94 94),Z161⟩,⟨Z1018,(R Z5289 u124 124),Z1018,Z1018⟩,⟨Z1837,Z6734,Z1837,Z1837⟩,⟨Z2636,Z7164,Z2636,Z2636⟩⟩,⟨⟨Z344,Z4236,(R (R (R Z7735 u28 28) u40 40) u94 94),Z344⟩,⟨(R u87 Z1178 87),Z5664,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2025,(R Z6828 u64 64),Z2025,Z2025⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7315 u16 16),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨Z565,(R (R Z4717 u63 63) u127 127),(R Z7834 u40 40),Z565⟩,⟨(R (R Z1302 u90 90) u93 93),Z5970,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),(R (R Z6927 u16 16) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R Z7402 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z810,Z4962,Z810,Z810⟩,⟨(R u29 Z1584 29),(R Z6410 u28 28),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7015 u64 64) u70 70),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3495,(R Z7488 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7540 u40 40),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5041 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1669,(R Z6490 u64 64),Z1669,Z1669⟩,⟨(R u113 Z2514 113),(R Z7060 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,Z3828,(R Z7658 u94 94),Z188⟩,⟨Z1039,Z5376,Z1039,Z1039⟩,⟨Z1879,(R (R Z6770 u16 16) u94 94),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R Z7217 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z400 u70 70),(R (R Z4366 u63 63) u127 127),(R (R Z7762 u28 28) u64 64),(R Z400 u70 70)⟩,⟨(R u87 Z1198 87),Z5762,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2087,(R Z6853 u94 94),Z2087,Z2087⟩,⟨Z2868,(R Z7341 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z612,(R Z4796 u124 124),Z612,Z612⟩,⟨Z1388,(R Z6054 u70 70),Z1388,Z1388⟩,⟨(R u43 Z2247 43),(R Z6959 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3306 126),Z7427,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,Z7576,(R u1 Z45 1)⟩,⟨(R Z959 u23 23),Z5204,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1755,(R Z6605 u40 40),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z7101 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z250,(R (R Z3970 u63 63) u127 127),Z7683,Z250⟩,⟨Z1102,Z5408,Z1102,Z1102⟩,⟨(R u109 Z1925 109),(R Z6787 u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,(R Z7253 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u26 Z469 26),Z4568,(R (R Z7781 u64 64) u94 94),(R u26 Z469 26)⟩,⟨(R Z1224 u23 23),(R (R Z5785 u63 63) u127 127),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R (R Z7362 u16 16) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z698 78),Z4878,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1445,(R (R Z6270 u16 16) u40 40),Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R Z6975 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R (R Z7604 u64 64) u94 94),(R u65 Z125 65)⟩,⟨Z993,Z5269,Z993,Z993⟩,⟨Z1784,(R Z6716 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7140 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,(R Z4112 u124 124),Z7708,Z328⟩,⟨Z1125,Z5483,Z1125,Z1125⟩,⟨Z1981,(R Z6809 u94 94),Z1981,Z1981⟩,⟨Z2773,(R (R Z7297 u16 16) u28 28),Z2773,Z2773⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4672 u63 63) u127 127),(R Z7804 u40 40),(R u43 Z525 43)⟩,⟨Z1242,(R (R Z5846 u63 63) u127 127),Z1242,Z1242⟩,⟨(R Z2204 u110 110),(R (R Z6907 u28 28) u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u26 Z2956 26),(R (R Z7384 u16 16) u40 40),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z758,Z4932,Z758,Z758⟩,⟨(R u29 Z1475 29),Z6336,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),(R (R Z6999 u28 28) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R Z7468 u40 40),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z172,Z3773,(R Z7642 u64 64),Z172⟩,⟨Z1022,Z5298,Z1022,Z1022⟩,⟨Z1853,(R Z6739 u94 94),Z1853,Z1853⟩,⟨Z2646,(R (R Z7178 u16 16) u28 28),Z2646,Z2646⟩⟩,⟨⟨Z353,(R (R Z4252 u63 63) u127 127),(R (R Z7739 u28 28) u94 94),Z353⟩,⟨(R u87 Z1182 87),(R (R Z5671 u63 63) u127 127),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,(R Z6833 u40 40),Z2043,Z2043⟩,⟨Z2819,(R (R Z7322 u16 16) u28 28),Z2819,Z2819⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4726 u63 63) u124 124) u127 127),(R (R Z7841 u40 40) u64 64),(R Z589 u28 28)⟩,⟨(R u26 Z1313 26),Z5982,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2230 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7406,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z815 78),Z4998,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u87 Z1615 87),Z6422,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2482 u110 110),(R (R Z7021 u64 64) u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3501,(R Z7503 u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7553 u40 40),(R u65 Z30 65)⟩,⟨Z906,(R (R Z5046 u63 63) u127 127),Z906,Z906⟩,⟨(R Z1673 u94 94),(R Z6530 u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2518 113),Z7068,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3854,Z7665,Z192⟩,⟨(R Z1065 u23 23),(R (R Z5381 u63 63) u127 127),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1884,(R Z6774 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z7230,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z404,Z4492,(R (R Z7767 u28 28) u64 64),Z404⟩,⟨Z1212,(R (R Z5767 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2091,Z6859,Z2091,Z2091⟩,⟨Z2872,(R Z7345 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z616,Z4809,Z616,Z616⟩,⟨Z1392,(R (R Z6078 u40 40) u70 70),Z1392,Z1392⟩,⟨(R u43 Z2251 43),(R Z6963 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,Z7432,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R Z7587 u64 64),(R u65 Z69 65)⟩,⟨(R u87 Z968 87),Z5213,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1771,(R Z6626 u64 64),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z7111,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4004,(R (R Z7688 u28 28) u94 94),(R Z268 u14 14)⟩,⟨Z1106,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1106,Z1106⟩,⟨Z1943,Z6793,Z1943,Z1943⟩,⟨Z2750,(R (R Z7259 u40 40) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4586 u63 63) u127 127),(R (R (R Z7786 u40 40) u64 64) u94 94),(R Z481 u14 14)⟩,⟨(R u87 Z1230 87),(R (R Z5810 u63 63) u127 127),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2155,(R Z6887 u70 70),Z2155,Z2155⟩,⟨Z2890,(R (R Z7366 u16 16) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R Z4888 u63 63) u127 127),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6296,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6980 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3378,(R Z7454 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7612 u40 40),(R u65 Z130 65)⟩,⟨Z1001,(R Z5274 u124 124),Z1001,Z1001⟩,⟨(R u43 Z1802 43),(R (R Z6722 u70 70) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),(R Z7151 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z333,(R (R Z4120 u63 63) u127 127),(R Z7718 u40 40),Z333⟩,⟨(R Z1143 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z1994 u70 70) u110 110),Z6818,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u126 Z2777 126),(R Z7302 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4690 u63 63) u127 127),(R Z7811 u64 64),(R u107 Z547 107)⟩,⟨Z1246,(R Z5854 u124 124),Z1246,Z1246⟩,⟨(R u43 Z2212 43),(R (R Z6917 u16 16) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7388 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z774,Z4944,Z774,Z774⟩,⟨(R u29 (R u26 Z1520 26) 29),Z6356,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7003 u40 40) u70 70) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3462,(R Z7476 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z176,Z3799,(R (R Z7646 u28 28) u40 40),Z176⟩,⟨Z1027,(R Z5304 u124 124),Z1027,Z1027⟩,⟨(R Z1862 u40 40),Z6746,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2651,(R (R Z7187 u16 16) u64 64),Z2651,Z2651⟩⟩,⟨⟨Z365,Z4280,(R Z7743 u28 28),Z365⟩,⟨(R u87 Z1186 87),(R (R Z5692 u63 63) u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,(R Z6841 u28 28),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R Z7327 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z594,Z4768,(R Z7850 u64 64),Z594⟩,⟨(R u26 Z1317 26),(R Z5992 u28 28),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2235 107),(R (R Z6936 u28 28) u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7413 u28 28),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u78 Z819 78),Z5015,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1647 u28 28) u64 64),Z6438,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7025 u40 40) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3517,Z7514,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37437 ok37437)
