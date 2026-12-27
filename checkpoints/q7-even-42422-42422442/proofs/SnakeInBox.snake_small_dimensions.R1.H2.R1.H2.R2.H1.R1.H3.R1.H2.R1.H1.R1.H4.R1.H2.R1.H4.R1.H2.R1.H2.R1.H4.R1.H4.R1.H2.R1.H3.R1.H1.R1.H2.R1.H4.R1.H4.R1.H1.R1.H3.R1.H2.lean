import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s39951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 1062947380406353970) (lf 57349)) (node (lf 127005875314855) (lf 954873083104755784) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9150449851752004452406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 7231979435594699227144) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3440973) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351139264657915916) (lf 7527109335172172431384) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 100344827885064449117683724) (lf 8855392024062220468288) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 8707718963693170966540) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46730922074131) (lf 3473789) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 9150422816960100646942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353737) (lf 116009886548010) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194349) (lf 1071947981517602854) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080595979) (lf 116561319460910) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 8855364989270316662824) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272217) (lf 792710509358055432) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 882802294994272292) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1062963873080770640) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1080980469741125716) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 8855392018564662329398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 639588116927201292) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 16107700401) (lf 8265042148516679974936) (lf 16107700401) (lf 16107700401)) (node (lf 1062963875027697804) (lf 8855446071655795523656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023324234301610) (lf 1071944681774759950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295441557) (lf 878307490654584856) (lf 14295441557) (lf 14295441557)) (node (lf 11511308765289750265880) (lf 8855355976573503766558) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 102762089264516544363790356) (lf 116010289250342) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 107763951992900) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10738679956) (lf 918841538581725238) (lf 10738679956) (lf 10738679956)) (node (lf 12819325111) (lf 864793387331960878) (lf 12819325111) (lf 12819325111)) (node (lf 1728667) (lf 936836692550746120) (lf 1728667) (lf 1728667)) (node (lf 2056431) (lf 8707908128071660404772) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1062950674377441336) (lf 10000375941)) (node (lf 128105521160357) (lf 7822131139562495524888) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 6272631652368769122316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497671) (lf 3228009) (lf 2080497671) (lf 2080497671)) (node (lf 12416606357) (lf 9150593950447406153752) (lf 12416606357) (lf 12416606357)) (node (lf 1071971074416656526) (lf 9150666037728258162766) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 130307833233612) (lf 1044913185855340558) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159251) (lf 864780749256523806) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184537) (lf 1080956277062221864) (lf 136902151184537) (lf 136902151184537)) (node (lf 974919) (lf 14161412156) (lf 974919) (lf 974919)) (node (lf 16712114405) (lf 104464342564924) (lf 16712114405) (lf 16712114405))) (node (node (lf 720663361889681550) (lf 918836589504331834) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953575585) (lf 954873077803057198) (lf 12953575585) (lf 12953575585)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16175079617) (lf 828759099868381226) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1062977062656868412) (lf 13355786375)) (node (lf 102266058326154) (lf 927825091356901400) (lf 102266058326154) (lf 102266058326154)) (node (lf 99740291179273090748661770) (lf 7527172407557188288576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 96766418976780) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435940877) (lf 3178869) (lf 5435940877) (lf 5435940877)) (node (lf 34638441930803) (lf 954849988058660894) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192781) (lf 116010289037324) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 792727002838024212) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520954912905) (lf 900812295390167080) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 8855274917277769089064) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 129756532932668) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 1099008062188847212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 900825489529700416) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 1117015860944044078) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1044931879700856840) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 936842186350624810) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 104465416306748) (lf 1138821)) (node (lf 1035927981128999074) (lf 1008916274136809539) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302181895) (lf 8265042165009354391606) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 7674728314962298044424) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111941) (lf 3408207) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049810471) (lf 8855274908481676066840) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 9150666030031676768320) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742795) (lf 8707908114877520871436) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182981044251920580612) (lf 136352529055779) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 7822284265248361283614) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080987069898670280) (lf 116011228725310) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194321) (lf 93469226270762) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269899) (lf 131954482479150) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 8855446054063609479208) (lf 34638576148527) (lf 34638576148527)) (node (lf 9150593986187708924056) (lf 792711608869699592) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056435) (lf 1071953479344177188) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 1071986465498316908) (lf 2483101701)) (node (lf 101716168335525) (lf 1080987066810892384) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 9150666024534118629430) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 666609714691473420) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 7822338305145354944536) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 61028331806735) (lf 8265069198701746569292) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194661) (lf 8707601871202370748430) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295408773) (lf 954870333587488792) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 8855392005370522796062) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 950357389318963242) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 130853696176238) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 1008906383028650038) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 954865381221548078) (lf 1581121) (lf 1581121)) (node (lf 137453047988378) (lf 1098966279136378888) (lf 137453047988378) (lf 137453047988378)) (node (lf 1958079) (lf 8707628905994274553894) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8707800052675719594040) (lf 13221666949)) (node (lf 128104984289417) (lf 756688303369289752) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 8855355991966666555450) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 7674584201973245181964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789794827) (lf 3162479) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443138197) (lf 6862945487022662680606) (lf 16443138197) (lf 16443138197)) (node (lf 53331750412365) (lf 9150666047623862812768) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929839) (lf 9002866869972572291086) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253401) (lf 927848736225869854) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 7379517376979811090472) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 129754184122451) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 129753110380604) (lf 2023543) (lf 2023543))) (node (node (lf 10805829785) (lf 954865386523361338) (lf 10805829785) (lf 10805829785)) (node (lf 12953460897) (lf 927853678659469358) (lf 12953460897) (lf 12953460897)) (node (lf 15101272273) (lf 6789167505832317108232) (lf 15101272273) (lf 15101272273)) (node (lf 3195139) (lf 936845490925469738) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 7674728344649111994430) (lf 11208417415)) (node (lf 1053944578863022218) (lf 1116976278525034520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 8855337980866691924032) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 1044931879969292300) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1225023080049508360) (lf 3408249) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93694038668630720082395158) (lf 7084369466302363254814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223433) (lf 950367282910494732) (lf 6510223433) (lf 6510223433)) (node (lf 16040943823) (lf 1062930883168141332) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715631349897) (lf 1080971124227833896) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078634) (lf 7600923341861002149928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288969) (lf 1062957271447396420) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 8560036937906308562980) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348921001831055364) (lf 927848738507571264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747322053) (lf 7527109351664846848054) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 828737102253850632) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 1098971775351881770) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 129754184122428) (lf 1138823)) (node (lf 1384489) (lf 954875284275494988) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 8265060179407863906358) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 8707800026287440527368) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 3539279) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637770711055) (lf 7600923333064909127704) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 96767761825806) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 83567380381720) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 7527172388865490616350) (lf 66524279136297) (lf 66524279136297)) (node (lf 679955) (lf 127557510103144) (lf 679955) (lf 679955)) (node (lf 132507057856689) (lf 1044928582776586282) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550660251) (lf 837769590745808950) (lf 12550660251) (lf 12550660251)) (node (lf 11732417495893935570990) (lf 864791188308672558) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 680011) (lf 720657313366704136) (lf 680011) (lf 680011)) (node (lf 16846250171) (lf 8707691955289546227748) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 8707718984583891894322) (lf 4630618117)) (node (lf 97318121824393) (lf 1117024662070427760) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 7822284280641524072506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 96767761809420) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489035) (lf 3514795) (lf 5167489035) (lf 5167489035)) (node (lf 12550856883) (lf 7822347312344609701912) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929432590) (lf 9150539935839179931724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 893029) (lf 765690006005432334) (lf 893029) (lf 893029))) (node (node (lf 2080563219) (lf 1080971123154092056) (lf 2080563219) (lf 2080563219)) (node (lf 136901614297257) (lf 9150666011339979096094) (lf 136901614297257) (lf 136901614297257)) (node (lf 9002984002601856041108) (lf 950367284923760682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131123) (lf 855781796473192498) (lf 8121131123) (lf 8121131123))) (node (node (lf 10551960982613777399822) (lf 1116999922186387510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 900825483422728238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 6789140484234552836104) (lf 6241820749) (lf 6241820749)) (node (lf 2040033) (lf 1071953479478394918) (lf 2040033) (lf 2040033)))) (node (node (node (lf 1006706695) (lf 3277119) (lf 1062953972912341052) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 8264898033328603856920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 8855364999165921312826) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 747674507984289804) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 113810124955783) (lf 3342703) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443023509) (lf 7822176178857304195102) (lf 16443023509) (lf 16443023509)) (node (lf 62127843434569) (lf 950360685572194312) (lf 62127843434569) (lf 62127843434569)) (node (lf 61029808201775) (lf 9002947934765865107470) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10330573011789929414664) (lf 1080953531370700830) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487963) (lf 8264961092519480180776) (lf 33539064487963) (lf 33539064487963)) (node (lf 1728711) (lf 116010422599730) (lf 1728711) (lf 1728711)) (node (lf 16712130803) (lf 1044939577892864062) (lf 16712130803) (lf 16712130803))) (node (node (lf 15100813465) (lf 1080966172666970147) (lf 15100813465) (lf 15100813465)) (node (lf 581699) (lf 1117004865827602478) (lf 581699) (lf 581699)) (node (lf 843877) (lf 8560054936911655288840) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1098975077511102506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1677795335) (lf 3342663) (lf 8781587032269226901566) (lf 1677795335)) (node (lf 4093992973) (lf 7527091320773662916632) (lf 4093992973) (lf 4093992973)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 801717703512834060) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 149538950184968) (lf 3506553) (lf 149538950184968) (lf 149538950184968)) (node (lf 93696104730989123407757334) (lf 8855256897381701435422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573325) (lf 950352989393338382) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 855774099891798052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6789122479188201341064) (lf 105564055535662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227823600260169882) (lf 9150449844055423057960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 1062963868517261392) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543862660726840) (lf 7010528450110397169700) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 8855274924974350483510) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 8707691939896383438856) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 8560226092389193351210) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 936856486444400708) (lf 1204363)) (node (lf 31338833174537) (lf 954876383787122766) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 8265069186607118663734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3473749) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607913) (lf 9150449835259330035736) (lf 132504104607913) (lf 132504104607913)) (node (lf 130306155323533) (lf 8855365006862502707272) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 855771899660582926) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253525) (lf 837759151089598488) (lf 1253525) (lf 1253525)) (node (lf 66524816023577) (lf 8855337962174994251806) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728659) (lf 116010289233956) (lf 1728659) (lf 1728659)) (node (lf 16175145169) (lf 97868347342898) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805797005) (lf 864791188510081078) (lf 10805797005) (lf 10805797005)) (node (lf 106115691372703) (lf 954863182198259758) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 96767761776648) (lf 1007643) (lf 1007643)) (node (lf 1711434936395464764) (lf 1062939679261163556) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 855785088431390776) (lf 9463472261)) (node (lf 101716705222821) (lf 7084261376612771282968) (lf 101716705222821) (lf 101716705222821)) (node (lf 119311039013061) (lf 7600959380553625829434) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 936836692819181580) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 3309923) (lf 13758472325) (lf 13758472325)) (node (lf 16308986035) (lf 8265096191712208519192) (lf 16308986035) (lf 16308986035)) (node (lf 113813078204559) (lf 8265096221399022469198) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152652) (lf 1044931880103510030) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671562903) (lf 878301993499017246) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 900812289283047464) (lf 12416524441) (lf 12416524441)) (node (lf 729111) (lf 1071972721200316458) (lf 729111) (lf 729111)) (node (lf 7852564565) (lf 936849888300892216) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357582479) (lf 878307492936286266) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691389105) (lf 1008911876090232878) (lf 106115691389105) (lf 106115691389105)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (node (lf 1843393) (lf 936839987327369254) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 1071964470836232252) (lf 4765048839)) (node (lf 1400875) (lf 837753097467314200) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 9150539925943575281722) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 7674611223571009454092) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113260302033034) (lf 3457393) (lf 113260302033034) (lf 113260302033034)) (node (lf 1098979476094877844) (lf 819741997224280094) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7583965263) (lf 1098994316682887176) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666798638) (lf 96767761874964) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10330573028832560971784) (lf 107213658374184) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 7379535391378320605224) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 1062965522885083192) (lf 1630359) (lf 1630359)) (node (lf 2023667) (lf 1044949473497514064) (lf 2023667) (lf 2023667))) (node (node (lf 319523) (lf 1116994970222805027) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1117005965339246638) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 96766150541320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 828755793951522858) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899151881) (lf 3490121) (lf 8707908152260916215888) (lf 4899151881)) (node (lf 7315365925) (lf 8855256894083166552088) (lf 7315365925) (lf 7315365925)) (node (lf 59928820162573) (lf 8265069192104676802624) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 936825693676208140) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 7527109338470707314718) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353743) (lf 116010289102868) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662171728) (lf 96768164626470) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7969822190145161576584) (lf 112163272884270) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 532541) (lf 8265060171711282511912) (lf 532541) (lf 532541)) (node (lf 16711885013) (lf 1071986467847127148) (lf 16711885013) (lf 16711885013)) (node (lf 16712114393) (lf 8781415881189735350308) (lf 16712114393) (lf 16712114393))) (node (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 7600923349557583544374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1044909887320457224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 9003074050948594499626) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3424537) (lf 101166881407032) (lf 155655)) (node (lf 127004935774343) (lf 954873085252239432) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 7527172402059630149686) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 7674701293364533772296) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111943) (lf 3457357) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351139265865924620) (lf 7600896311467144855576) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 100344827939109294114947084) (lf 9150539929242110165056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 8707745985290935238668) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46730922074117) (lf 3506557) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229322191048) (lf 14161412256) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107217) (lf 96768433061930) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 123156241842222) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 8265096200508301541416) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885001) (lf 6789032397843495747592) (lf 16711885001) (lf 16711885001)) (node (lf 1007731) (lf 936845490522816548) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1071971072335528016) (lf 1089541)) (node (lf 57727112224777) (lf 1080980471888609364) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 9150539923744552026166) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 8707502790911056789516) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 131954281685160) (lf 8855337958876459368472) (lf 131954281685160) (lf 131954281685160)) (node (lf 1062962225558880396) (lf 9150593976835685220424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941613) (lf 6272631653468280750094) (lf 1941613) (lf 1941613))) (node (node (lf 1220741) (lf 900809545872900120) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 9150503881753393463326) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 116009617293350) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 114361021759568) (lf 7852679219) (lf 7852679219))) (node (node (lf 10738679948) (lf 927848737836482614) (lf 10738679948) (lf 10738679948)) (node (lf 12819325087) (lf 900822184887795758) (lf 12819325087) (lf 12819325087)) (node (lf 2056395) (lf 1044923083607834632) (lf 2056395) (lf 2056395)) (node (lf 2056383) (lf 8781713118765142343716) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 1071957873766400056) (lf 11074117765)) (node (lf 128104447385737) (lf 8264852997332330070040) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 7600977394952135344186) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 792723703766220812) (lf 1908841) (lf 1908841))) (node (node (lf 3154370575) (lf 3260777) (lf 3154370575) (lf 3154370575)) (node (lf 16443187379) (lf 9150666008041444212760) (lf 16443187379) (lf 16443187379)) (node (lf 1071971074416623758) (lf 8855446078252865290324) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 131957302001868) (lf 1062927584633257998) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 136901614182553) (lf 1116985074618056744) (lf 136901614182553) (lf 136901614182553)) (node (lf 581655) (lf 116011631509572) (lf 581655) (lf 581655)) (node (lf 16712114389) (lf 107762877497404) (lf 16712114389) (lf 16712114389))) (node (node (lf 855771900802187414) (lf 918841538850160698) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115288670369) (lf 1008916274136809518) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136355549806784) (lf 96768432242730) (lf 136355549806784) (lf 136355549806784)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 1071984262045827132) (lf 10134610055)) (node (lf 128655344099490) (lf 954846689523777560) (lf 128655344099490) (lf 128655344099490)) (node (lf 13893214411) (lf 7600959383852160712768) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915945) (lf 855780695619387404) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435940873) (lf 3277173) (lf 5435940873) (lf 5435940873)) (node (lf 31339772796967) (lf 1008893184392413214) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 950357387305697292) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 765693304540315668) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715631349909) (lf 927848736896958504) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 9150422822457658785832) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 130856044576828) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 792724804888477732) (lf 2039929) (lf 2039929))) (node (node (lf 1400995) (lf 900827140743299136) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1117024657037197358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1062946278210371592) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 1044928579018129450) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 107763951239228) (lf 1204357)) (node (lf 1035920284480454790) (lf 1008916280780783688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 8855337975369133785142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261243017) (lf 3440975) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770743823) (lf 9150422813661565763608) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323595) (lf 7600977402648716738632) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742763) (lf 8781713105571002810380) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243039678052057092) (lf 878288798956634136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1080987069898653896) (lf 107762877620292) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194289) (lf 855777398426681386) (lf 16175194289) (lf 16175194289))) (node (node (lf 1532059) (lf 136352529055790) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 9150593959243499175976) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 639585917903945736) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 1098975077108449316) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 1099008063262589036) (lf 4630585349)) (node (lf 92919941079177) (lf 1080987068958376032) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 7379562422871689527354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 738678309214519308) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 8265060162915189489688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929465414) (lf 8855365009061525962828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 792724803412082702) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 1008895936929988632) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 9150539910550412492830) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098997070630109380) (lf 950360687853895722) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315699) (lf 134152231059572) (lf 16846315699) (lf 16846315699))) (node (node (lf 34636696838159) (lf 1008913531129298998) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356260921) (lf 1008908577555300398) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (node (lf 16846348479) (lf 96768163807270) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 9002947957855609290808) (lf 13221798021)) (node (lf 128105521160329) (lf 6715371531134182948888) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 9150503897146556252218) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 8560027917512914272268) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789794823) (lf 3244399) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416491669) (lf 7084306415907579953182) (lf 12416491669) (lf 12416491669)) (node (lf 62127843434573) (lf 116009215262728) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856897103) (lf 7674728318260832927758) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 31337759301641) (lf 954870333990141982) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638710399019) (lf 7527091329569755938856) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 129756533489772) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 130852622024764) (lf 8121147507) (lf 8121147507))) (node (node (lf 12953329823) (lf 954870335869190202) (lf 12953329823) (lf 12953329823)) (node (lf 869299194036617376) (lf 954875276826345518) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101272225) (lf 765686707470549000) (lf 15101272225) (lf 15101272225)) (node (lf 3219847) (lf 1044931881982558250) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 8560172060188781084734) (lf 13356032135)) (node (lf 4093992997) (lf 6863008534118911098904) (lf 4093992997) (lf 4093992997)) (node (lf 13893197963) (lf 9150485886046581620800) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899593) (lf 1062946278478807052) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023080049508360) (lf 3424633) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407855654) (lf 7379517371482252951582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583965257) (lf 950373879980359692) (lf 7583965257) (lf 7583965257)) (node (lf 16040911055) (lf 765702107344224292) (lf 16040911055) (lf 16040911055))) (node (node (lf 119307817394313) (lf 107214597963822) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998078618) (lf 7822284270745919422504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120967257) (lf 1062965523690389572) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 792727003911766052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11342749829) (lf 954868685058244672) (lf 11342749829) (lf 11342749829)) (node (lf 125907840344261) (lf 7600896327959819272246) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 8707718980185845383210) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 130853695766588) (lf 1204359)) (node (lf 31338833174565) (lf 1008918479804039244) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 8855355989767643299894) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 8781587002582412951560) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294652502150) (lf 3375445) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61027123585063) (lf 7822284261949826400280) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871693) (lf 9150503904843137646664) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 801728704132038670) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220755) (lf 107212584632344) (lf 1220755) (lf 1220755)) (node (lf 66524279136281) (lf 7600959365160463040542) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745107) (lf 129756533358700) (lf 1745107) (lf 1745107)) (node (lf 16175177937) (lf 1062942981286101034) (lf 16175177937) (lf 16175177937))) (node (node (lf 12550627475) (lf 878304194132918326) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 900819985864507438) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 7674512142180183867400) (lf 679963) (lf 679963)) (node (lf 7852630077) (lf 855774093315112996) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 8560226096787239862322) (lf 2483200005)) (node (lf 128104984289447) (lf 711652307095502872) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 8265006138411358617658) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 828750301762093068) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489029) (lf 3539297) (lf 5167489029) (lf 5167489029)) (node (lf 12282388627) (lf 8265069170114444247064) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967755) (lf 8855446073854818779212) (lf 131405666967755) (lf 131405666967755)) (node (lf 893005) (lf 8707628892800135020558) (lf 893005) (lf 893005))) (node (node (lf 2080563207) (lf 1116999920173121560) (lf 2080563207) (lf 2080563207)) (node (lf 136901614297241) (lf 819747494782418984) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098995421161226388) (lf 950373881993625642) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679253) (lf 1062947379332612146) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960982613777367054) (lf 864793387331960867) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028284) (lf 918839882200645678) (lf 175926223028284) (lf 175926223028284)) (node (lf 761941) (lf 738665109706276872) (lf 761941) (lf 761941)) (node (lf 2040001) (lf 828753594928267302) (lf 2040001) (lf 2040001)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 936856480001851452) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 8855193843688383250456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 9150512904345811009594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 792727002301153292) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 86871016292486) (lf 3375473) (lf 86871016292486) (lf 86871016292486)) (node (lf 101167016476820) (lf 8264898036627138740254) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436465225) (lf 116007604027400) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666995278) (lf 8707908115977032499214) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573028832560988180) (lf 1080971123556745246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 8855256902879259574312) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 1062965522482430002) (lf 2023635) (lf 2023635)) (node (lf 2040055) (lf 1062953976402378814) (lf 2040055) (lf 2040055))) (node (node (lf 15101075617) (lf 1080966176089964602) (lf 15101075617) (lf 15101075617)) (node (lf 1614019) (lf 954876376337989678) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 8707628889501600137224) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 801734196187250730) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1677795333) (lf 3408201) (lf 8707800059272789360708) (lf 1677795333)) (node (lf 7315365931) (lf 7600878297068635340824) (lf 7315365931) (lf 7315365931)) (node (lf 42336231399437) (lf 8855355995265201438784) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 828739301277106188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 9150404802561591132190) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595533) (lf 116010289053710) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 936838893184614436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7969714099905612644488) (lf 107215269134382) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575931) (lf 7822320299542938452008) (lf 4362575931) (lf 4362575931)) (node (lf 8120901657) (lf 1098992666073096272) (lf 8120901657) (lf 8120901657)) (node (lf 13872496542763149099064) (lf 7674611236765148987428) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 30239724216359) (lf 1008911876090257472) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9150422830154240180278) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 855758700152324104) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 8707800044979138199594) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3260709) (lf 1044942877501489220) (lf 1335435)) (node (lf 57728185999399) (lf 1008919579315667022) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8855364996966898057270) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 6051171644292049518604) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3490133) (lf 9597722763) (lf 9597722763)) (node (lf 12886352040) (lf 7527172385566955733016) (lf 12886352040) (lf 12886352040)) (node (lf 130305886822541) (lf 9150512912042392404040) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 936836692953399310) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295441557) (lf 837753098071392280) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 9150485867354883948574) (lf 66524279021593) (lf 66524279021593)) (node (lf 1744981) (lf 116009483075620) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 101166882226232) (lf 16175145137) (lf 16175145137))) (node (node (lf 10403094669) (lf 878307492667850806) (lf 10403094669) (lf 10403094669)) (node (lf 12953575607) (lf 1008906378532012078) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 828750301493657608) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711434935858593852) (lf 1071946878650122276) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 882806686598266936) (lf 10000343173)) (node (lf 97318121808009) (lf 7379409281792660979736) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 7822320309438543102010) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1044923083876270092) (lf 16040911015) (lf 16040911015))) (node (node (lf 112159649513604) (lf 3342691) (lf 112159649513604) (lf 112159649513604)) (node (lf 16308920467) (lf 8855392002071987912728) (lf 16308920467) (lf 16308920467)) (node (lf 131405532717199) (lf 8855392031758801862734) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302051044) (lf 1062946278613024782) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268893319) (lf 837756396002107422) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 927833887449923624) (lf 16711622825) (lf 16711622825)) (node (lf 680007) (lf 1098994318964588586) (lf 680007) (lf 680007)) (node (lf 13724918087124272316500) (lf 1062950677867495480) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 105014166282383) (lf 900822184887795747) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575609) (lf 1080969471201902638) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 792724803009429512) (lf 778271) (lf 778271)) (node (lf 16712081633) (lf 1044926379994873894) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 1044949469739221052) (lf 9597689991)) (node (lf 3959808043) (lf 864774695634190360) (lf 3959808043) (lf 3959808043)) (node (lf 7181279307) (lf 8855446063959214129210) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205353373736) (lf 8707628891700623392780) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 113260302033030) (lf 3482023) (lf 113260302033030) (lf 113260302033030)) (node (lf 134152365310100) (lf 837756396002197534) (lf 134152365310100) (lf 134152365310100)) (node (lf 53331750395977) (lf 950349690724188172) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143398363182) (lf 87970862825492) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88520954929289) (lf 819747502097350696) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276699) (lf 7527109343968265453608) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023575) (lf 1071972722139840568) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 1062963872007028816) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 1116994973108994106) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1008922871206674478) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 855780695350951944) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 8707691958588081111082) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282953) (lf 3244363) (lf 9003074071839315427408) (lf 4899282953)) (node (lf 7315169293) (lf 9150404799263056248856) (lf 7315169293) (lf 7315169293)) (node (lf 59928551661581) (lf 8855365002464456196160) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 1044912086343712780) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7822257243650597011486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 116008409333780) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 828753601639153702) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7969822190145161560200) (lf 113260637044782) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 8855355982071061905448) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 1099008065611399276) (lf 14564368537) (lf 14564368537)) (node (lf 16712114361) (lf 828759099465728036) (lf 16712114361) (lf 16712114361))) (node (node (lf 88859811120682653817520134) (lf 1116998271643877440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 7822284278442500816950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1062924286098374664) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 97868346523698) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 936849889374634040) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 1008916274136809507) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302198343) (lf 7600959378354602573878) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 8560145008904202862600) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325701) (lf 3490125) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637770743847) (lf 7822257240352062128152) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939107644646129676) (lf 8855446067257749012544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 8707800028486463782924) (lf 1925227) (lf 1925227))) (node (node (lf 1243006692703223812) (lf 3539325) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080978823360118984) (lf 116010826072120) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107185) (lf 801734202898137130) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302683) (lf 123158389325870) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 8855392010868080934952) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 630578718649188360) (lf 14564270233) (lf 14564270233)) (node (lf 1007723) (lf 1044931881579905060) (lf 1007723) (lf 1007723)))) (node (node (node (lf 872488965) (lf 3260711) (lf 1062977067220303976) (lf 872488965)) (node (lf 57728185999369) (lf 1117009266760155220) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 8855446061760190873654) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 8781289767206029213708) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685160) (lf 9150485864056349065240) (lf 131954281685160) (lf 131954281685160)) (node (lf 1062963875027648652) (lf 9150666034429723279432) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194667) (lf 792723703900438542) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295408773) (lf 900827138058944536) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 8855364983772758523934) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771141) (lf 1062965521677123622) (lf 134704738771141) (lf 134704738771141)) (node (lf 111830139851395719213236274) (lf 127555161292904) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10335977612) (lf 954863187500105782) (lf 10335977612) (lf 10335977612)) (node (lf 12819292319) (lf 918836583665713198) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 1062937482117349384) (lf 1663131) (lf 1663131)) (node (lf 2023663) (lf 792727004045983782) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 1098979471933276216) (lf 13221601413)) (node (lf 101716705222793) (lf 8855148807692109463576) (lf 101716705222793) (lf 101716705222793)) (node (lf 119311039013001) (lf 7822338323837052616762) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 738667308729532428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301854223) (lf 3309929) (lf 5301854223) (lf 5301854223)) (node (lf 12013838485) (lf 756691601904173086) (lf 12013838485) (lf 12013838485)) (node (lf 1071970524325265550) (lf 9150593983432754987092) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 1071934784022216718) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 900827138461597726) (lf 12282224791) (lf 12282224791)) (node (lf 9150449853405433495704) (lf 6863008542915004121128) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 974871) (lf 116012436815952) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 114359947362364) (lf 16443547861) (lf 16443547861))) (node (node (lf 855771900802187406) (lf 927848738104918074) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953526449) (lf 1080973869248479278) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 9002758780282980319240) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 855780697632653354) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1071986461069115452) (lf 11208351879)) (node (lf 128654337392778) (lf 1008889885857529880) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772262603) (lf 7822320312737077985344) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 882802293383659532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435924489) (lf 3252619) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930791) (lf 1080950779504082974) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965261) (lf 950360685840629772) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 96766955847700) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307817394325) (lf 1008898686447255592) (lf 119307817394325) (lf 119307817394325)) (node (lf 138001260109995) (lf 7379562412976084877352) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 134154579509308) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 6789149506826970382372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1466531) (lf 918839888039215168) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7084387493895012302902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1071953477465128968) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1062942977796046890) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 114361021104188) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1117002671837872200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893181639) (lf 9150485880549023481910) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 8781532959386884407304) (lf 7852564517) (lf 7852564517))) (node (node (lf 756688309476966532) (lf 3457359) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61027123585067) (lf 7379562404179991855128) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082829) (lf 7822338331533634011208) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 9003074034455920082956) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039678253408260) (lf 83565971005464) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 8855301933377975222302) (lf 66524816023607) (lf 66524816023607)) (node (lf 696403) (lf 116011631378500) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 882798996190953514) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671579283) (lf 837769590141796387) (lf 10671579283) (lf 10671579283)) (node (lf 34638576082975) (lf 9150666016837537234984) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007709) (lf 7674485120582419595272) (lf 1007709) (lf 1007709)) (node (lf 2056379) (lf 828752495416639524) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 8707691962986127622194) (lf 1409392645)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 7527136375461634375738) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 747685508469276684) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 8855355973274968883224) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100948774286038799349235726) (lf 8265096220299510841420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 925805) (lf 747675607495917582) (lf 925805) (lf 925805))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719513) (lf 8855446048566051340318) (lf 106115288719513) (lf 106115288719513)) (node (lf 972894631594852500) (lf 116009885728810) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9224480056519836713138) (lf 828760198708920370) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 1080963977066709046) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 1080966172666970158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 6272631650169745866760) (lf 6510321741) (lf 6510321741)) (node (lf 137455464202430) (lf 1044931881714122790) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 8707908139066776682552) (lf 7231862348606289805445)) (node (lf 6789194545579406164104) (lf 7084306412609045069848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 7822347331036307374138) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 8707601870102859120652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443187365) (lf 7379454321087469649950) (lf 16443187365) (lf 16443187365)) (node (lf 5436465229) (lf 950352988990685192) (lf 5436465229) (lf 5436465229)) (node (lf 62129856897071) (lf 8707800029585975410702) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399003) (lf 7600878305864728363048) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 130856045117550) (lf 2023641) (lf 2023641)) (node (lf 8121147495) (lf 134151156957244) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813471) (lf 1008908582051905594) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1008918473160097838) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 7231889363602151653384) (lf 15101206689) (lf 15101206689)) (node (lf 3252619) (lf 1062946280492073002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 8560226103384309628990) (lf 7305658333200028598407)) (node (lf 2885984269) (lf 7084369463003828371480) (lf 2885984269) (lf 2885984269)) (node (lf 8634004080183119200394) (lf 7600977398250670227520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899561) (lf 1071953477733564428) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 149538950201356) (lf 3449251) (lf 149538950201356) (lf 149538950201356)) (node (lf 93696104730989123407855638) (lf 7527091324072197799966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7584096337) (lf 1062965519932293132) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796814) (lf 96768030408740) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119309428072601) (lf 102265520603182) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372998013082) (lf 8265006128515753967656) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 1098994320709419076) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466164280) (lf 6789167521225479897124) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15369314469) (lf 954870336271843392) (lf 15369314469) (lf 15369314469)) (node (lf 112713432342661) (lf 7822257256844736544822) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 7674674271766769500168) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 7674728333653995716650) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 134152230699068) (lf 1335431)) (node (lf 22542605918217) (lf 1080976073842098252) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 9150503894947532996662) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 9002947931467330224136) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812294652502148) (lf 3391829) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 7822347338732888768584) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 828750301896310798) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 878301993096364056) (lf 14295408787) (lf 14295408787)) (node (lf 35737953443865) (lf 7822320294045380313118) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728707) (lf 130856044986478) (lf 1728707) (lf 1728707)) (node (lf 16175177905) (lf 1071950180540858410) (lf 16175177905) (lf 16175177905))) (node (node (lf 12550627467) (lf 864791188308672547) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 918834384642424878) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 738678308946083848) (lf 1007691) (lf 1007691)) (node (lf 1711434936395595868) (lf 936838887815741476) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 8707800049377184710706) (lf 4630683653)) (node (lf 101716168335497) (lf 6715326495137909162008) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 8855301948771138011194) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 87970325954572) (lf 16577798375) (lf 16577798375))) (node (node (lf 630797) (lf 3162467) (lf 630797) (lf 630797)) (node (lf 16308953267) (lf 8855364980474223640600) (lf 16308953267) (lf 16308953267)) (node (lf 114912858267791) (lf 9150593979034708475980) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 96766553194510) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 107212987285534) (lf 3691241495) (lf 3691241495)) (node (lf 12953526441) (lf 837761893560336424) (lf 12953526441) (lf 12953526441)) (node (lf 729159) (lf 1044951123436044330) (lf 729159) (lf 729159)) (node (lf 8121131109) (lf 101165807665208) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572064459407374) (lf 864793393975787578) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028280) (lf 927847081589604398) (lf 175926223028280) (lf 175926223028280)) (node (lf 761933) (lf 7674584199774221926408) (lf 761933) (lf 761933)) (node (lf 1974497) (lf 8560118003799113007142) (lf 1974497) (lf 1974497)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 1044942872669356092) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 9150341748868272947224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 8265096210403906191418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 6789167508031340363788) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394254614662) (lf 3408241) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152768077988) (lf 8855193846986918133790) (lf 134152768077988) (lf 134152768077988)) (node (lf 62128917192783) (lf 950373879711924232) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995246) (lf 9003056021156922195982) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84628054252196339615170568) (lf 1116999920575774750) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 9150404808059149271080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 116010825252920) (lf 1728663) (lf 1728663)) (node (lf 16712130791) (lf 1071961175657136190) (lf 16712130791) (lf 16712130791))) (node (node (lf 1008911880453079192) (lf 1080966172667043898) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 1008919572671741998) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 9002776794681489833992) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 8560090984400371990570) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899020805) (lf 3424585) (lf 8707908145663846449220) (lf 4899020805)) (node (lf 7315218445) (lf 7822239225953552613400) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162629) (lf 9150503900445091135552) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 8707691942095406694412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 7084387480700872769566) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 1062965520066510862) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 1062939682751217700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7969822190145161576596) (lf 109962102112302) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362575931) (lf 8265042157312772997160) (lf 4362575931) (lf 4362575931)) (node (lf 15101272277) (lf 1062977069569114216) (lf 15101272277) (lf 15101272277)) (node (lf 16712130805) (lf 8560054952304818077732) (lf 16712130805) (lf 16712130805))) (node (node (lf 56628540203047) (lf 1008913531800387648) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 7379562420672666271798) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 882780298319200264) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 8707908131370195288106) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3309861) (lf 1062957276011003972) (lf 1597579)) (node (lf 57727112241161) (lf 1117005970372755534) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 9150512902146787754038) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 6272532573176966791180) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3359063) (lf 10403029131) (lf 10403029131)) (node (lf 131954281685160) (lf 7600959361861928157208) (lf 131954281685160) (lf 131954281685160)) (node (lf 1062963875027697860) (lf 8265096218100487585864) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 1044923084010487822) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876933) (lf 878304192119652376) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 7822338308443889827870) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 64327135043605) (lf 1062965521542905892) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 11812470844) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805747853) (lf 900819991971561526) (lf 10805747853) (lf 10805747853)) (node (lf 12953575583) (lf 1080963973643681838) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 87970057519112) (lf 1728715) (lf 1728715)) (node (lf 1711431637323710524) (lf 8707718976887310499876) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 936849882932019256) (lf 11074084997)) (node (lf 128104984289445) (lf 7526983234382605828120) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 8265042167208377647162) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1062937482385784844) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 9150539907251877609496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416656582) (lf 9150539936938691559502) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1080994218402152652) (lf 1071953477867782158) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282175639) (lf 837759151492251678) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 954855485616799784) (lf 16711622809) (lf 16711622809)) (node (lf 974931) (lf 116010423550002) (lf 974931) (lf 974931)) (node (lf 16712114419) (lf 1071957877122252856) (lf 16712114419) (lf 16712114419))) (node (node (lf 105014032031887) (lf 900822190994817082) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691323553) (lf 1116998268757737518) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 6789149491433807593480) (lf 1843297) (lf 1843297)) (node (lf 16712081601) (lf 1062940778772791334) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 1062963868517138492) (lf 10134560903)) (node (lf 7181131819) (lf 900803493190025240) (lf 7181131819) (lf 7181131819)) (node (lf 7181295691) (lf 9150593969139103825978) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404873) (lf 801737500090843148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394254614662) (lf 3506545) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152767963284) (lf 864777994169073694) (lf 134152767963284) (lf 134152767963284)) (node (lf 62127843418185) (lf 950350790235832332) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503516619794991923246) (lf 936836693356052500) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715631349911) (lf 878304193193394216) (lf 101715631349911) (lf 101715631349911)) (node (lf 138001528610995) (lf 7822257249148155150376) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108004269683425430) (lf 116011630624828) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023655) (lf 1098992669026058320) (lf 2023655) (lf 2023655))) (node (node (lf 417827) (lf 1116994970222878778) (lf 417827) (lf 417827)) (node (lf 55531042054213) (lf 1080980466318344238) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 882802293115224072) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 855777391849996330) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 9003074085033454960744) (lf 79791760605869319544422404)) (node (lf 7315365901) (lf 7084387477402337886232) (lf 7315365901) (lf 7315365901)) (node (lf 100344827939109294114947140) (lf 9150512907644345892928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 1062926485121630220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8264979101420431556638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579145) (lf 1062965520469164052) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921232) (lf 91270203015206) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1269787) (lf 113262784528430) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 9150503887250951602216) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272265) (lf 1099009165123027054) (lf 15101272265) (lf 15101272265)) (node (lf 16712016089) (lf 96768029589540) (lf 16712016089) (lf 16712016089))) (node (node (lf 88859811120685952352403462) (lf 1116999922857476160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 8265006136212335362102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1071931485487333384) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 855781797546934322) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 1062950678941237304) (lf 1106053)) (node (lf 819747502366670982) (lf 1008916278633300040) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6912860231) (lf 7822320307239519846454) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 9002866866674037407752) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3359055) (lf 110511187370117) (lf 110511187370117)) (node (lf 25841409253391) (lf 8264979098121896673304) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9150593972437638709312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 8781587004781436207116) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678253408274) (lf 3383707) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1515577) (lf 7600923336363444011038) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670284) (lf 14161281084) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194345) (lf 828755800662409258) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 131952334995502) (lf 1269907) (lf 1269907)) (node (lf 35738356146207) (lf 9150539916047970631720) (lf 35738356146207) (lf 35738356146207)) (node (lf 16711884953) (lf 7674476113383164837896) (lf 16711884953) (lf 16711884953)) (node (lf 1007675) (lf 1062946280089419812) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1071984266475061352) (lf 1409359877)) (node (lf 97318121824421) (lf 1117009268907638868) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 792714907673067532) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7600977376260437671960) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 7822347340931912024140) (lf 1695823) (lf 1695823)) (node (lf 893035) (lf 738668408241160206) (lf 893035) (lf 893035))) (node (node (lf 1745045) (lf 927848735823216664) (lf 1745045) (lf 1745045)) (node (lf 12416639129) (lf 8265096195010743402526) (lf 12416639129) (lf 12416639129)) (node (lf 119311307415701) (lf 116010289283114) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846332147) (lf 129754184548460) (lf 16846332147) (lf 16846332147))) (node (node (lf 10738630796) (lf 954870335600754742) (lf 10738630796) (lf 10738630796)) (node (lf 864796144299327646) (lf 927843783054671918) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056347) (lf 1071944681372106760) (lf 2056347) (lf 2056347)) (node (lf 2023615) (lf 765703200144965670) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 8707746009480191049784) (lf 11074183301)) (node (lf 128105521225897) (lf 9150296712871999160344) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 8265060181606887161914) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 7010501415318493364236) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3342697) (lf 5301985295) (lf 5301985295)) (node (lf 16443138213) (lf 6715371534432717832222) (lf 16443138213) (lf 16443138213)) (node (lf 1712209) (lf 9150666041026793046100) (lf 1712209) (lf 1712209)) (node (lf 62129856929871) (lf 1098956382189092878) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12282159239) (lf 918841536971112478) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 7084369471799921393704) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 127557510234216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 127554087092284) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 855771350710796430) (lf 954865381221548067) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526433) (lf 1117002666804314158) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401457315920) (lf 792727002032717832) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 882802295396925482) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 1099008059235991612) (lf 13355835527)) (node (lf 1053944578863022218) (lf 1080947480969199640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 936845488912203788) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 149534520999944) (lf 3375481) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192777) (lf 116007872462860) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 1062946279015677972) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094446217) (lf 1080956280485314600) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 7527136365566029725736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 950373883738456132) (lf 5973385241) (lf 5973385241)) (node (lf 66528440295481) (lf 747687702123823140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7379535399074901999670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 7674647250169005228040) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1071950177185005610) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 127555160834108) (lf 1597573)) (node (lf 1035927981061849222) (lf 954875282128011340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 7822338321638029361206) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 3490127) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810447) (lf 7527136356769936703512) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 8265060189303468556360) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 747685508603494414) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876947) (lf 89620398587928) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 9150449838557864919070) (lf 31339772715033) (lf 31339772715033)) (node (lf 942163) (lf 116012436684880) (lf 942163) (lf 942163)) (node (lf 132507057856721) (lf 936842191719497770) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579275) (lf 837769597188259894) (lf 10671579275) (lf 10671579275)) (node (lf 34638307647519) (lf 837769590141796398) (lf 34638307647519) (lf 34638307647519)) (node (lf 761883) (lf 9002650693891923230728) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 8560118002699601379364) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 1062947375842558002) (lf 2483134469)) (node (lf 101716705222823) (lf 1117024659922944112) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485877768) (lf 7600923351756606799930) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 765699906978791436) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 9150503878454858579992) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100949364644900102929465358) (lf 8855392030659290234956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 792727002435371022) (lf 7584194637) (lf 7584194637))) (node (node (lf 3691192343) (lf 1080953530968047640) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 9150593953745941037086) (lf 101717107875993) (lf 101717107875993)) (node (lf 1098997070630109332) (lf 950363986388828202) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007157) (lf 97867272781874) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 1080971125167358006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 1116994970222805038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 794717) (lf 792723703497785352) (lf 794717) (lf 794717)) (node (lf 2040049) (lf 1062946280223637542) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1105927) (lf 3244351) (lf 1044939574134423612) (lf 1105927)) (node (lf 8560118009301034123428) (lf 7822176175558769311768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 8265069188806141919290) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 792724803277864972) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955787) (lf 3309935) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443187349) (lf 7600815249972386922526) (lf 16443187349) (lf 16443187349)) (node (lf 53331750412361) (lf 116010289004552) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 8781587005880947834894) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330428896601853558792) (lf 1080950779503992862) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 7822239234749645635624) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 134154580000884) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 882809991307231294) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953329817) (lf 1008913531397734458) (lf 12953329817) (lf 12953329817)) (node (lf 565315) (lf 1080976068271767598) (lf 565315) (lf 565315)) (node (lf 123709555343520) (lf 7674611221371986198536) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260675) (lf 1071953479746830378) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3293511) (lf 8707800055974254477374) (lf 1122313)) (node (lf 7315218469) (lf 7379517368183718068248) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 7822338327135587500096) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1098975075497836556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 149538950201352) (lf 3473785) (lf 149538950201352) (lf 149538950201352)) (node (lf 93696104703966975552176150) (lf 8264961087021922041886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 114912858317001) (lf 1098994316951322636) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 90170691387428) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007049) (lf 107214866432046) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126002723126591642) (lf 8855301938875533361192) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901705) (lf 1062965524495695952) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 765702100633337892) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1026913085091496068) (lf 1008911876090232867) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377215173) (lf 8264979114614571089974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 8560172049193664806954) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1062953977476120638) (lf 1597575)) (node (lf 57727112241189) (lf 1117004870861127756) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 7822347328837284118582) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 8855301930079440338968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 8265069196502723313736) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 87970460172302) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 837753097467224088) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023593) (lf 8265042151815214858270) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990867) (lf 950352990869733412) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 1098971778305130538) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805797013) (lf 864791194952532022) (lf 10805797013) (lf 10805797013)) (node (lf 12953575611) (lf 927841584031383598) (lf 12953575611) (lf 12953575611)) (node (lf 614427) (lf 765699906710355976) (lf 614427) (lf 614427)) (node (lf 1711434936395595836) (lf 1044925280483246116) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 8781587025672157134898) (lf 4630814725)) (node (lf 128104447402121) (lf 6862900447727854010392) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 9150449853951027707962) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 855771899526365196) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472331) (lf 3228003) (lf 13758472331) (lf 13758472331)) (node (lf 12550824083) (lf 9150512885654113337368) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 9150666036628746534988) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 936845489046421518) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893331) (lf 819744752982736926) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 864783491727212584) (lf 12953526425) (lf 12953526425)) (node (lf 974937) (lf 1062965521945559082) (lf 974937) (lf 974937)) (node (lf 8121131093) (lf 855785095008075832) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615247) (lf 864793387533336634) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223011896) (lf 954868679756480558) (lf 175926223011896) (lf 175926223011896)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719)) (node (lf 1974465) (lf 882796790993616934) (lf 1974465) (lf 1974465)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 1062957271447273532) (lf 4764852231)) (node (lf 8560118009301034107016) (lf 819738698689396760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 8855392020763685584954) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 765688906493804556) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113259295359110) (lf 3441009) (lf 113259295359110) (lf 113259295359110)) (node (lf 134152768077972) (lf 9150341752166807830558) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510223439) (lf 1062965519663857672) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 765699907515662356) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560988168) (lf 92369915854888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 7084387486198430908456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 1062950674377629752) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 936856485370658884) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 1080971125435793466) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1080977167783411758) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 828759097586679816) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 8707664936990316838954) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751668233) (lf 3457353) (lf 9003074065242245660740) (lf 2751668233)) (node (lf 4093943821) (lf 8264961083723387158552) (lf 4093943821) (lf 4093943821)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 855760899175579660) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 7379535385880762466334) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 950352989795991572) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 765703206855852070) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822186296669536392) (lf 109964249595950) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499771) (lf 9150485872852442087464) (lf 499771) (lf 499771)) (node (lf 14564368585) (lf 1099005866588143720) (lf 14564368585) (lf 14564368585)) (node (lf 16712114409) (lf 8707628904894762926116) (lf 16712114409) (lf 16712114409))) (node (node (lf 88859811120685952419553314) (lf 1080969474624847936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125907840311429) (lf 7527136373262611120182) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 936823494652952584) (lf 1597603) (lf 1597603)) (node (lf 3195157) (lf 8781713122063677227050) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597587) (lf 3326245) (lf 1044949474571255888) (lf 1597587)) (node (lf 31338833158153) (lf 1008922877850550356) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 8265096208204882935862) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 792711609138135052) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 16107577512) (lf 7822320290746845429784) (lf 16107577512) (lf 16107577512)) (node (lf 936861435992506508) (lf 9150539933640156676168) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772246187) (lf 1062937482520002574) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 864780748853870616) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511308769138242404392) (lf 8265060166213724373022) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762974726248130400632900) (lf 950352991003951142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16174948529) (lf 104465417109566) (lf 16174948529) (lf 16174948529))) (node (node (lf 87971266199692) (lf 900827140072210486) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911309471) (lf 1116992771199516718) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 882793497022201864) (lf 2056403) (lf 2056403)) (node (lf 2056439) (lf 8707800041680603316260) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 1044936275599523896) (lf 13221568645)) (node (lf 101716168319113) (lf 7600770210677578252312) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 8855337977568157040698) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 1071944681640542220) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 3211625) (lf 2080497675) (lf 2080497675)) (node (lf 12416606373) (lf 8855446045267516456984) (lf 12416606373) (lf 12416606373)) (node (lf 936862535504150670) (lf 8855446074954330406990) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 131957302051020) (lf 936826793187835918) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10671546515) (lf 878304192522305566) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 1008898681950552104) (lf 106115288604825) (lf 106115288604825)) (node (lf 679959) (lf 116010826203192) (lf 679959) (lf 679959)) (node (lf 16443662549) (lf 1098979474886524984) (lf 16443662549) (lf 16443662549))) (node (node (lf 105014031999119) (lf 900827140340645946) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575601) (lf 927851479636181038) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 747672308961034248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16711950529) (lf 801737502104109098) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 1071971067906097212) (lf 11208302727)) (node (lf 129205167022219) (lf 918817891967942680) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302214667) (lf 9150666026733141884986) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404841) (lf 828759097855115276) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739465) (lf 3391859) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 900806791724908574) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 950352989259120652) (lf 5436448841) (lf 5436448841)) (node (lf 16175194347) (lf 1062937482922655764) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094462601) (lf 878307491728326696) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911211163) (lf 8264979106917989695528) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 127557509644348) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 1062977066146562152) (lf 2023607) (lf 2023607))) (node (node (lf 1351843) (lf 1116999922454822970) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 1080987063388209198) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 936845488643768328) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 882798990016872490) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351112876378849292) (lf 7379535382582227583000) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 1071933684510588940) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8855274911780210950174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353741) (lf 116009483894820) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1062940782262845478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595987) (lf 116559171977262) (lf 2080595987) (lf 2080595987)) (node (lf 35738356244527) (lf 8265069178910537269288) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711950553) (lf 720652915320127496) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 855780697230000164) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 100616656707719) (lf 927851479636181027) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 8855301946572114755638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1098953083654209544) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 936846590839750706) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p39951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c0ef81db03ba373c6f387d103de176c2ee82090562098a3e8c0070012082c2f282648f8f0d2c6fb4455805a089c0ef8455001200440f785db04151156016822708aa38540ef87c7008607bc30e90ec8f9323d447047c7805a089c0ef87c705be37dc87f861d03de001c10347c7a1f200b411390e91c1211543e38df7220243fa3e3cd931c2a147401a8de701ea025c41a87c70fea042a22ac02d044e077c31081ef0012010c6c38df704fa09c47088dcf01bb1a54132402d805a37da04bc0f5055100b60168e030ff6385404b83492209025e01680dd1b9e1fec70a87c91b82008c6f6802d1c060b943fd8e150c42076487c8d9303be002405281ef1b1a084411e82c700aa383c6f3845501ea025a3e5c7d110711f260ef8261219a0b1c2ebc18b06d503760118ded005a380c6e082e50ff6385431081d921f2364c0ef8285069609c46c3804303de084411e82c71c1e379c31680f503ee025e87d82a8805b440c7088df7005a09cc6e7402d8ff638548818df70c4237040ec90f91b26008c6f681df220e07bc108823d058e383c6f380f505c6037404b80a5013e36346c38055005a115441187cb0f9220dc00285d7055903766c98de701ea18b40ec8cd504ca09842f7869f0d360d1c1af8e13055220dc3e5882303ee115414a804f1b1a008407e8559037e12f406e51079c22010c13e8d86908720d447a8842a20b0b1c6f347fb9b8244143fd429d877e0a72882c0231bda0b947018df70f263844881c3bf118543f61e9804b0c460ff2875c51b0a3a382456bc3d30096188c1ff48c38e2a0a823fdcdc121f2364c0118ded0ff6084411e8e0f0bfe1da43168ad70a36147470483d30096188c1ff841b0cae37dc46187d1108e440c38a90ea95af37043fd823d1c1e18b40118ded0ed217fc108872f21f2364c66a8ad71c120f4c025862321fa194c32b86ef08360ffc29785790aea36841e487c2a1fb076445e88bf0f8e1f2c41087f708aa000487e4ad78ff608f4707862d004637b43b485ff0422076487c8d93006a2b5c3778653117a22fc3e387cb10421fdc22a90fd8006042a56bd0f91b2600d41ec83cf0ff608f4707862d004637b43b485ff0422076487e87c7104207dc88188450f96219456b83e4a20737b418f83a905412b5e876861d0d761a3c34a8ad6a1fb0f3c2ff8863117a0f9c329846f0d56440a3fdc0231bda43a4704860b21fa383c3b487faa2071afc70847fb9bda086c316829f0dde194c46187d1108e0c7c1d4829a8fab1f543fd5101a1f2361c0ef9100a1fb077c30b81ef008637dc87e90ffa1fe361a87ed0f90c2e43f46f381df03de010c6c38df70012440688082711b9d440634a826706c6069287fc27d1c2143f60ec90f91b26008c6f680f50e460b8c15688350f8e218c47090fd21d238241e7860b006a147439d83e50ec61da420d8e0f0e361a0287ec0231bda0b8c0ec872321f2364c07a82ad106a1f1c45e8843042208f470785ff0ed218b418f865307521bbc15050f9804637b40ef804721f2384430e81ef0422089c11e82c505a237047078df71bce38540ec862d05c61c8c38a86bb0d1e1a547098dcf05120d3c0fb82ab21f7208c47b8836a1f343e46c3819d1b4143e613e8df6a1ef153c3bf50f5841643ce0088264a1e342fc0d250ef8aee14ba011c23903be43a470490ef0012008c0238d93057e0b346f38e151bee077407a87230a3a042c3fa87c7106a0abc1a3834f04c2373a877c23903be07bc166861d1c2a43b66fb90eb8f263842874c1df0096188c0f748b78d3e02ac13347cd8f9a22dc2ec50e78d360992361c5750b9d1afe35f85dd0d8543960ed8055050e07e286fc7e901b7241c40540d981b2004406d4c8ba1be322c64884cd1931322e27284d91915438e18b830d0632292a870c311063629b286fc4eb09be134c65550dd80a618b40fc4ddb9b8e376c1468de4a1b7062486cc0ab0b51435e39486130e8d435605385a884d31a5413447dd876a1f6e47588ed10b11a0e3418acd1636192c58c415591de23c43ed87dd10ee201c217854302a9383646d887695af2b5c1448e130846383256bcdcf08463732341c68315ae192456a46838c9a193c59846818d06176c34050d38e3e0a8a868c5130aea1572867c4f108c612fa21fc185038110ce21f84330ab9433634e8264a1970dbc864c7910f1e17e2863d09d038e063c01044558c5a07ea227c4550a96113a862c3d30a52187c20050c387a6125c3118127080128fe0618a3e8d331a6434b85a8a18316140bb4a3f9466031c51f50bf830e062401050bd9152196e47e88948cb3196c2e88658a177063c05650b991fa22a285bc45908fd42d623584c4a167077c0f08252a16315743cf85a88f5715743d585a8911f1f7444750af867204840bb50ad881a118c27784bea15713d4854c40d0985429e20684f5097d4296231849ca1471a6c13450a182ae427e40589070ffd0da62c3817882f70984132818b0d3a1a7c2d4417182f6153c0b8436786d2169c1b3509d827e06340e3509b8c2619e284cc1910385425e0458450a12b15cc189876ea1130e1484450938dea1bcc8305091867205da847c5b70ac216ac2e1508d830a070a845c5ad09c61712844c135035d421e2d684e308fd42162db84ed0ada171a841c5ad0b6e138c840c56d0b7d41fe04e80a10b51) (ReplayFast.packedGroup 6 0x48ee18892398e9e1dc2290c50d0a4148de22c8482a46b01ec07851e98b7647a2405c5bb076a215442c890711da202c47581af0a8a1dc23f6d21901de21d447687eca4671014217523182b21fa2917c6fd11d623b446b522d86120ed2915c1df05a946f616a91bd05ad1f4e00288a50fa5484e1d09212a2b316ec8ac50e783c6439a914c12d02a5489e03b8156a44b10348d152238ab205ca910ce0d1009226e458889a910f03c43f9c8610fe50566483888681bb078c06e414f82b214e40a7521f907e215290ed1ad10b1486e29c853705e114ae289852aa257144c89552198c9e15bc03d840509a610ba90bc8b3242b217c1db48d991b62362755cfa51d560a3c7d85213856244ba908d13702ed462e289918aa41f07cc178520d89ee42a2899c5bb226544be193912e91f71dbc17ec2fd11f5482e1c0812d076244c48a751398b76030c89c83b2a413454442b51f98ae647e2903d1df0edd481607f8150a35704a48d55203828a48060c881c6a3ff118c2d451fd8f1a062c8bb51fb817206928fcc153224a1dba8fbd07f220a02ea17ec8fd11d10bee17d855b05f946fe8df876aa3eb046c09e91f38af605d28f8c50d0e6e148a8f7c375076147b60a283a5211947ae2c091bb827a0c9c8dd51e9835e479e89883b4a3cb0ac419382d6a3c71bc43ca51e1a17e067a8efc65b11d1450e2db856b0b5e450a877c51321dd212e47e884aa3bb14341ed851ea3b700e405d483f920e20fa8ecc8e90edd45c60c281390b02423421f83bb034645c40d051d7823247560c581a0913b241c44e8546a32b1d643ae85f8a2af0e148ab9194a3a7144c08d857b0a5d4586397876ea2af202c1ba915690bf218442f48af915e0dd48b0488d91b622328e8c07902ad473e19b8170a39b118c25e5099874642628e5c56f239319243b851c7815e03b28e2c39307950e660c283988b7f15a427385bea387145c2d451c1a0fe00828dfc541085d46f609181eea37704640ba51b98a8605428dbc07902a146d62b484e90b8145fe42a885d120e22c440588af22fe06ba8acd159025a22cc0d7881590c220528d9c80f05da21064768840a363054c8d7c8ab235b23b440147518eaa1d442fc51ab822a0082899d133035d45868b083b0a35323f447d879aa34f215442e89071162202c45781af0b1e170a8d2c46323471b9c25e51a1839646828b6c5b7030617044538907025a0e348b651a1873a42328b7d16f1015467e3c587890bf120de28b88369027204c8b083b2a33b0a3c809519b8f1a0e8c3d651998a2614ba295c3e90a55465e7948f0305123be28cac135229d44e642e91390361464e30886baa323115c251518f8a2614aa8c6c8b1115d462e08d852ea313427c0a95187825a453a8c2c0bd230706140e3409588221572049c093000e02528c0c6c50df545fe29c85c2a2fb1cf43a085f8a2f70ac41b351798f0e0dd43cc517785620daa8bac6df0dc617e28b9c58702e945c60bc809b00b6043a8b7c907114d45b640581ae87330e640a281c2a2d7161c8a0516983a206828a4c5670a1a45228b3d08f22cb0ec48b1c8af22c322c442e515f8eae0514158832905fd457608c81a0a2b7046c0d051598ada170a8abc90710aa0ec2087c117021e00828aac40d08a5454e85c8798a2a323f447d514f8b760e040c181ae912b10c4439c89511fa21ca44bc8ed112d453628685610a46452e85e908ea293148c0a99147912a23f44005145827205d28a1c7990b8642e685c88faa28304f40ba513f874244f615882fea277031407751399162204a89bc06f01dd44d645788b111e144ce1d891319016241c42a512f827a1d7c17f512d8aee14b2895c3e90a5944a618c857302ad449e04f90e68c7b18fc31e855ca24b23c4403c8b1100d448e24984bc83ef0b9431781f6a21302a42d44e0f800e02ea6dac0231b6a37dc1358dcf2212361c0f280231b6a027c6fb82791c1d44862c1855ca1e718ec34d90f3041d447e3489104a23b1a54131511b8b0e44663a9877ea22f18e411987faa22b029c25c80d32227018c2ae511186b606f41d3429d8e160a72887c757221b160c33b877e83ef075c109829303ed442e052826490d322944345109804636d413b8df6a20f1f6440b5105892616a2881c40f08a5440624885a8a1ff18b432b4269813e09a287cc411004143d61e7851d07c943b60f285e50bda083c00982bca1d707940088019041e179c15e50c58aee1572472c0492189230647288c09c2b1a3c35d4e13832a064c01047c58f8a0012707c0dd1c21382603282650bca083a6f3c1d905c60aaa6e0c61d0d7506fe0df80d28047008c6ef4d938d3a16a2200c3d3093610026c6c3cf0c1614741f34cd5891e16a241ac8f5106920260ab87df8fbe2022471c5a309412386033855c91770f4c200483980d6157241bc7890e59208643388cd11c51fee032820a8fb323d441047c98bb21f6445d47c78d72115634886930b5108162fc8021040a17e40108761005b051c1814023805a1f446e7822703be008c0f780431b0e09c46fb4023a1f2364c3108e15005a089c8748617089e43ac0118ded1c1e1da42fd85db0fa2373c3fd8e09006a0f3c0ef82090416013c0328d8d013211543e38e0305f2379c07a8723000a1cec3e487c488ab00b43fd84548fa3089c0ef87d103de176c2ee90f48ff7)) (q (ReplayFast.packedGroup 6 0x4cae9038522a6531f4c3228870a64f01141fe53258a3e4c8e92b8794a64346b4445531f813602ea98ec5010afa173a946c14525194c6e20280c52632222a8a3d1470a454c6643a842ea37310c4217851d23714c5e24193158b2a1e52989c2cf03414c460a68522a58f160c2ac855b08a24b1c3bf530f824e0692986c1450ebe0e9417f52d58ae21cbc29983d908624b54216530b8a86055a984c2010ec21902983c03f011d4c163af83a50f594c0e0378450a2c345848cc530180b6023a97fc12d25fb031447d52fb911a204204ac06301294be62bb812722554bde2a2876ea5eb190c22852f3807e00e425252f18eb60ad439652efa0fe02ea976c5f925d711a437084bca5d30d942d452e7a586449491c52e58076023a971c78d0b514b860d685990f294b7e01c849ea137184c84d92dd8bce1d1a96dc431252321cc28f414182824a42962c0b725894b6605290e69117203c44588faa5af4b0c8929094a5ab150c3b48156a5a71a8c37c52458e5e491225dc699097611b291cc31324714b460a283a5259f1d7c18152cd881a12fa965c6cf018e3b3a964c3db255d4b1e39792b6a58b119c24f52c3825e0c4c0ab52c1880a12b295fc737257b19248df52bb8c321dfa95cc6190d754ade1ec851ea56b11942d448fd828e23f2959d2ad11254ac606d88a70b854abe2d58737211e42f685e851ea55b036c0d652ab8a424aa632d88a90b854a9e4418898a54b148432d88a90b814a8e44788dca543049c3a35299a5321eb294fc13f00414a763af802ca5371aac37c52998d8a12c294bc56d0b8d4a56037842ca527190c3bf5291856603f2947c61f07f94a361d281c2a3bf477c28f528b8ace1cdc2d985232292196c2a291d8883f1d3c2b3850d0e6e16cc84a88e711d2227432d841f0a3d4a262cb84aca50f16ac39b85c1217a148a942c13f01f94a0e29990fd05b94a063e988709b6b36d401182d48843108444e526b8c2a0ff28a3d14702a100b60ff802ca44b49ac3b5517190fe45c491283d90e5e14ca93fc737212946d60ab91ad236949b689a85c6a4d7150421552258c921dca8dac8ab0b8d469e0d6917f81b6229c2e3517190ea21fc324842b0a821dc28b6c4590955453615882faa23b155c3bf50f38d461282870c48b0b514376206844aa1870c3c93550af807600fc296508b828e3826030855c920f1cbc07f853091fb050401048fb8b7249b22dbc5b7211523de2d788fa8fdb134c3f648f58b6e469a476c5b722fd05562b8815482f7078c0bd48eb8ada45b246fc5ab2299236e0e7917091a3010c86148cd89ee4892464c5b72369231e0f0911c9173078c70448b583c64472458c1e321e5229618b90e0812f077404b48a3843a4372430c57b215d06c62dd81b08b8f16dc2e342ad83ba0ab2155c1dd05550abe0ee82ae8553077415441f983b207e20fec1d903f90f8e1e783e287cb0f3c1f243e7879e0f9a256c5b90959148e28685228a3f143428f45c58b6e17120dac5bb036906b62dd81ac836716ec0d944b18b7212c2255c5b9095512be2dc84ae83d3075c0f4484d90c221323f8c8b10fe121e6458887890cb23dc43247f791ee1fda40cc8f71031220e46d8882905f236c41747ef91b61fba2a3c8ed0a8d21fe47688ea8e4b23f4392486f91fa21ba429c8fd10fd20b647e882c8b37241c2cd4849920e2122419c90710651f5e42987d69143214c468489f90a6231a435c85310d5102e452840a8fcb22943f24851919a2142423c8cd108d1fe646687f88bb323d42ec47c591ea1f1243dc8f511911c9646f87248bb322d42ec4871917217622cdc8a10b3521be451859a8a8f227c2a3446190f61182205c86f081521b6436840a8faf21c420540058fae00123e7c7cf000949f631681fb83b207ea2dfc5b70b7d49ee09a81af8b7606ba93cc56d0b8316dc2e0452b8aee14aa92dc185039204e40e150958e9e4252844c5bb211147ae0e891eaa2d70ccc8b5512d8a2644b26c6c0351b19442e0f1910aa21f0cc488747fb83c21fea893c1e3224d43360f190cca147078c85143f987a60fe21ffc3d307fd1cb628b872c81fb146407e41ef83be07ba106c1e10419083e0f0820e84c3078c130420b83c2082a104c1e10411081e0f082068a67144c299452d8a2614b2298c5130a6111b61eb846c87f70f4c1fd43fd87a60ff220cc3d50831098e0f1826284cf078c133426583c6099215ec1e50579480e2be925a906f0e7c901439983960e623acc759106d09a60f18268a22f078488b48b783c622da93bc021021e04dc0b95275807e127a939c0af01e149c60c283a5028a071a297c5790a26049c297526f881e1572936c1ad0b2e12b2297c7430a5d49ae09790818ada16dc0ab91af210120262b6908f101222ca934c0390119499e30987470bce19ea932c12f05e1498e206855c9097212c406526187b2113292fc457015e128292ec51d1a9d496e27d85cea4b3240c442c8b11109495e44d8902a4ab04f40bb487791b6150443b842ea4a704e484c45c38b6e170a47dc56b11f54946188874f0edd493e0ab91250ee14936278849c91f723ec3cc524b91d21daa924c32723e9491e2dd812d035d491607f9198a48703fc0ba480b8a72202a43ac8ed10e949068d7814e9007200c4768859076148fe28c855ca3231a8c8c847ed80f61fb291ec75f074d) (q (ReplayFast.packedGroup 6 0x1b9420984bca95b118c27986b707e61272a55c0cf217552a62218615007e0ffaa53c587231552960e8931ca71b158c9c654a38ad2133c2e054a18ad2171aa4fc06524d952762b7864926d93ed67308f7d04f640426f3c7231bcd1af634a861d0d793da6325864916e9370e08d852c9b6f370c7c78f69043236da6e1cfb50426087c6e14fb59bde08547da547d91b222b26ddc41b0cf136be6d78223042e36ea6d7d47d1b5d526e8078f8504d63f2a7bbcf771f2a09b473c4f7784e209ac7244f6f9fc2396413b8f729cb70b7407c82bc9caf396c7b78e5704de39127b7c2751edd396e73e8f9904da3f92726ce4d04e209dc7bb4e4d9cb609ac726549984ea4172a4bc2171ef952560db80a301a5524e5168649141552460b0808ca91f005400b91949eff3dfc80b82792011523601e948b8c3a07baa44ca2b1416134450d548781e252163f988b2a90738bc1358e2a9edf09ec7b754818d36098aa3fc07f004151f610e8f62a8f7138c2768aaca8f3112c125844ca897072ca2554778ad6170aa3ac4af28e7162c2e054718cea4ff2a37c5ad0b8151b62d684e10b81034606880cf004151ae2b684e900f2171c8d792c2a8d307840ef8250a8cf011c025852ca8cb17a42f786eca4db083c3ae863b0f5947e643f91ad23f147262b584e724da4722895c5770a5644ac39780ff2311518e0ec81dd05dd5186a0788a8a8bf15dc9fe545d8ff2042a2c8c811111a203c2dd8590a44315cc324807902ae48842184591818a10142a385910959516e2b98152a8b315cc9e154578316068a8fcc57323f24252922c3d9086147e69228152a3131d3c8fc51618e9e15cc99d8183101e462443f80ff22c1515633a8452a8a711ac01054518aee44aaa27c57708a5513602080450a59512e0c281a2a8674234a1981850a9e050c0e2819f0a5a026c0228020a8931e1c3cc54478136035aa22c4e527d14f9e3ca80b526dd116e241848708b64f9c1f254438ada170aa20c1e90caa227c40f4005800a1952a1fcf191e3a0d3c781543d901a4ceaa1dc5a3093950e60c881c4a797153c2ac8450a4f74f2c93d52a98b564aa2a1bc1cb28614a160c69284a86b1dbc17e879ca86704fc8465431830a0682a17c7e5118950b622c84aea53f050c94f542b8aca15bc54f52078e6e481aa14c6ab0f0e1e6aa13c3db240f481c28f538d8b620f6c9c654258b6645228c4c135231249eaa11c74f280550863c587aca83f0984a0d541d8d661e6aa0dd41b283a3f0c13b8e52a83b09ac1368e60a8373df472182711ed55066135826f2021505e80a8e6f04e23f42a0ac56b0aca15cc55c46378b62148a31ac6370c6a1572a09c5610ace158c5505411957a15b4662540f90a6120a8d8d1b1210550360978152a8170f6c290532b8e6e4caaa04c0b51cf9501e2b9887f235a1dc42a28152a80b0dac8668366a8071594a00c7370b664caa8fcc12f23f14ffe3e4881ea7fb103427b8452a7f713b42e253f9870a04d447a83b0a7ef062c9d653f587e2049489653f38e6e1dba9f8c5830ce2112a9f7d15110192116432884488e711cc2cd53ed814a0082230c7cd08c122e605288b8a7d7182c94053e98d56120a9f3c5d910c54f9634a8dc0a7c70c4c94552278636489a9f0c09f04c94f7e27984c0a7bb017c93453db807e22ea9ecc3d70b514f5e3108746800b227c00253d5a4fe44d484753d380f603ba9e8c3d9093d4f3e45987f301dd4f362d585c0a79745bc84753c98e6e4b5a9e3c0c301dd4f162ad81c6a78701e432492e685670b5c16e82b303d64e9e9d38020a7830e3c9dfc0c303654ef634f80ab04c944f62a7854d072644f29ddc38d03614ee6332866f0bf14ede3eb8004a76b0bec16a87d106cd4ece438886907c54ec600493a6a75f0ac49d6c78d06d54eae03b93a5063623c49d4c80702ad4e9e05b90f0a74b0c6c3258772a74702bc0d25335818a4cd425753a181d206b4057817d03494e7e2cb8482a73b03140d6539b915646b4453883f025e054c0ab80ff00de0b5c12a82a703e20bba88fc465093e12740cc911ea73307bc003820aa18701dc86153978dd61ba42fc53958c360ff29c9c08b07f94e4620c855ca71f23e43ca52c1818a4b029c6c51f254e121a9c5c5b1216e4a9c28f53898f0e166a99ed33d03594e1e06d81b0a70b187c1fc484d909a24129c1c81511e54e0685f8021016e067a9bfd18d0b854df619c8170a6f704ec048537990fe1dba9bbc78d0f59469627991a4a6eb155c2295373881a12f29b8c07f027605ca9b7c59509054db643f887524494dae4299151262b1aac98a847ca6d301fc09d9342a6cf11642cd53658a9a156c0b95363808a0fea9b0c55b02e94d7e05c8020a6bb1694250535b808a4d6630f83fea6af16ac2b084db07b64a92954d2a90a454d563b48f3aa477193c91d5353a17e068297ec40525f9429627990a4a6a301ec32791bea69f45bc2e0534d88ce4d2e35184a2a693152c2ac81768cdb19b42fc5347835a460605e918109894afe43a887f257d4d1623184c4a687161c1a18176a683188c45d533f85a6435c16e533d8a8612b2997c119265d4cee1c5818324f549de09d9276a67311ec37e5337896212bc2a193358b2e06b2999c40d0a0d4b1e96390c0a6631a3c35e532f867a05c2996c05f049d4c0e2019302912b0f6c2d888950a41) (ReplayFast.packedGroup 6 0x4d8c81783faac03060c1ba9138abff030c2728387076a216c3f795fd816a03b21d7c3af2bf748243cb55f98d9e57cc95186f8abef13d42be90ab26e61674235809501a557d627286cf2be64a8c3ce55f38d9e50b2af8c5b506ea5584af7d209076557b6003800901a557ae39787372b162ea2af4c57d09ea4552af3c0c3070e57968f381b29017060c1c0880b2ba5578e22c80c5035a4bec256522fa45e1dc2ae6d5cd1e3557861da95dfa43e0bb2ae4d5c91e6957761ba94292bb748241db55d9870a0c643ee9094abaf0dcc90555d58b6a04b447388e911e2036c4299151100e1e5489485990b1a037c0d655d383060e048f455cf9e4e1734810536fab9e3d222c6c58d26dd503e22c80c5035a03b42c7940f0fd5574678e85cd2019573e2e6905cab9b173480255cb8aea5592ae1c57306321dc294dc6af214e42ac22b86c50906570c94d524f8ae6493aae4c5cd2079571e0c1838106e655eaae2c4e5016a1abc24386fd2b87221446e55c185fa1e52334c65f0cd2467aadfcf8728323f32816d0411fb60d3c816559b8232566aadec59b11a540be09181a69d673b0c754826b1d653f5e7eb8feb20620d3c8284fd7a05e3f941a48fd6a05f0d4c1a5902eab77031458455b987aa14542ae51df8aca477a93bcdc30af64a3c8c54e6f8a9e49da15bc2b72b69389e737851d1c4d56de2ee85e50cfd56d609b80fcab6715242aa8174a6c315349b055b183ca078418055afa016405428e8ee4a447152c91155ad8c2a22eaad5c05b00720242ad4c1191b8615ec8c5861f07fa51340d355a78312046419c91dba3b605c2ad2c18703ca0af42f990beab4714342d8886ea52315bc2da83db0e6e4a44215476d8eda14dc3b9489589ba192444a55a18b62159432483db23bf477c3b9538983064e22aa5c5652a95567e16e82d30e520af249cc0bb033d24de49b89390041567609d808102e5566e045937cab33046419c8174ab2f062cacac1270341564e26584590d5619249b655918afa13d42e7558f8b6a0f6c903558d8e5e562a9b6c56f0b6a1cdc1ed936d110211f292bc5b50e6e0f6c8bc92570a3d562e2ba9589824e4662a05c5b12815561e0a180f7004156161ec9550a85316d4a1452278ae6489a96bc57325ad4b262b492c8a74b15cc9d252e78ae64b9a44ac563112944e61c39138a92300eca485411a82a50429e0c13527814abe2b092aea75f0e849d752398ae648e2961c57325851c9628787248faf0f443eb486d87a221b2205c3d1081514a630f8528ab0708c49ee54ab88d652aaa15c573285556060528260a27b0c8c89e557f874247f2952c5610b564a92abec5750a5955ee40981b0aaf3130c260841528a555de0c281c9034116fe2df84e7115a55d646c86fca6470ac40f681eb2645431628990c4aae7133c20284aaaae3036c2dd8787229e060c29f859aaadf144cab6c5a90977029c25d513f8ebe44fa8a2c1c9228955ae16e82d30e521d1a7d6c4e3090e3eb49e6556980f203baab3c3d32acb049c29655638a2a0f542c387530ab955861ba9428aabf55744b98389133555761bf837d12d53b7676e814d1e71556e2b68567143d556605781a6aaaf1acc3568a14aaab062c1cb93aca0fb19e4a49907ca2d704648b55553a2a21e52926c3d307ae4932aa8c575231d3a0e1ed86b31d05553e7268e56aa9b0f4c6e1554b8e6e4372aa4c119034d551e00785e12a8b08ec0f75543926619244925493a92628aa7bbc3d307aa16142284f6f9eee3dbaaa0c077210154fe0f38e5704f239321afc35f0b5154f626f938caa7716141e983d50cea425aa9cc51507aa54ae3af952a9b8715ec6e1553787ae1454a9ac1850b513eb644188ac9f0b0f5c1ea91a29b5f36bc6f08f85042a3eb29f8c3d307aa4fc2a99c23d237954c611e9506aa5f15e4296552d8b0e14541ea87572a5704f42ae4e93818a3a4aa94c09f04cd549e18c945aa6470bec0ff82011c2643241b550dd8b664c8c291479d89ca4a6a336c4f721b914a629483fe8cc7198c33646978c661a5c2fc47978f2e16343ce55258d5a1be2943c56b250d45861c5831322c1548e2c6859922b15486003951f802202ea200c0450c361002a8ec5ef04c94e6631c82270c2e4e62a8dc2c506d55466130826300125432a8bc1e503c60dbaa8ac09f01b9228e0ec88a2aa2723d41da551183c6099c2f78020aa1f010ca45550d8bba07baa85c09f04c154268be877eaa0f185ca82c04303dd540e90b908eaa0318e410454ff8e460abaa7ec183248d53ee30b824329f300f40f754f78fee1f8a38ec2490e3a0a92a7ac05f041953ce02f808ca49f04b492754f18c760822a77c0c517ad53b60628bb4a9d7017c10554e980be081aa73c05f29cb18e410554e38eee1d1a883d10729a153862b48c64a9bf04640ea54dd80a6533aa6dc23100be18ec10554d986a60b8415554d780a607eaa6ac16903a9534e3148654a9a3015414a94cf8c5e07e2a66c0a52145532e26b84ed1701532616581a4a98f04640bb54c585a20692a60c5c50b8e162ca6054c386f60db2a60c5350959529e3a194a6a79b15849e654bfa2de06caa5ec6552977227c414517f8c761fea175c38d030645fa174c2eb0a8a0ba2a5cc2d50a520b4aa5bc695221552d60e781a6a2ff031426b917f036152ce20284cf095952c628584bca95f)))) (q (q (ReplayFast.packedGroup 6 0xc4c18d814d17de2d7c6f195bf045658fab3ec8b7013e59ee2d496798f16099ab3bc6ab200d588623691952c4159d6b368a7706222942b39c6190c3614cab38c5df0bda1ae2b15c18b0f1a58a4b15836cacdf0ddc8084c8b87525904355966708de322ab36c31306362d42645d2830e7e1d140d08189030e169c0d391d50d7e02ec006800f008651349fa82d30a9a142c15e839b0f5a4e5c6458f5aacd70ddc543566986263ceab33c3a90dde1f04b2053898b764e22b32c5650ade3272b31c41108a559862bb9470acbf1324a3755c1ab821dbab2ec09f0175596e3c381830b762e6c60f838d08e22034a7e565987122b8ab09d0ef2c25595e9138b82acab239cb29c0db2781594630c8746ac9f0c4c3a7887f10824254176872f054e0b5ab26c1830f0e16d41bb963d11f221241ab825b14c9592e61e864f16bd477e20690c490db193c2d883db23bd18de22b8459119a3062318c5df05790f86454859510a611fa02cc50d0c6e147c44e80f507c2016431881050fee21b2996d32d04ad59261c694fcac8f1e1cb22c3772285590eb1e8377109b096c42656418f6e136a996d32d011d58f63c3963cac7f0b1c17d4141830e0502426c84d06ad58f61bb941cac770c8c1c9963aa73f030c0765247a73e491ab1dc18b05620d9c16981a52c73027cb1c53bf8d6602d42414967825a4efa26dc96709b658b60e49623830a45728c4c1392341136e4b39189190a2a5cb118c6900f258b464081270b5a31a42b584db0b8222ac8d68875115201e4b168c8125aa4f9ab16c56b0b5a136c2e088ab235a21d485e83db237210b43b485432101588e4b39189190a16b42b585c31152196cb1180ff024e47c4640562392ce4624642856b2c5a3204877872f2c4558e602180baac5b259c8c487372c4a3212b11c5ad2c4546268c48abf073230943a783132c5a50da8c4d189286e58e407f856b024e2aec189812f236158e61cc81271841462639b9188ab0f0614ac3908ca31358e48c45587838a026cac351898732072c0c281a101fe049c55d8c2106264622b1cc56b0b5a50dc07f85230cb622a4b08533388a24ccc227563781b64f045dd51f5817a13124b3c96714531d8c3e149678b6a259c0e78a29165a15acb1c963715e20cb48fa8b290e6e42f458c8585237558e62b588f1231a58428e7c1cf0232473ab1bc56b12a625440e785b508de046419b94b502e200e48d98b290e6e42f49288b192b362b529b0c75f073604f419681cf296a05c40ba90878b0a421a514c1cf02320cdca5a817126c228a409e91bb0b0a0e6c843c03907960c0c118805f0121221e45984e3110d28a608c94b5039e0cdc0b880390b7611bcb0a9087145628a46128c5b03061e1c8d98cc30aca1cdc23888e924a22e24ad381a0a36704648d94471a2a2196c2da85650e6e147c23895a2a17b136c1ed90bd0b81421e2b59615023252d40e7833702e200e42da85c3114e036c843933b2c6b4f045d65087823211bc4d689af17e2421c61091b38af656a48ad959d217d259e4b38a4523662bc459685730b6a170c45491512afe2bfc3c383230b6a11bcb1b8b29024e4a0c3979634ac6f45442da87372c6b1acc3ca51b3965a29142da846f025e0c4c2b987630b864f544558b2910fe049c84a923923f21cbc2bb9283066a1a0a4b3c967236558be195802ca36758bc8d956338f5a168cb18c4c1098a1034285562faafe316c1cd846f0d7e1acc1bb9051071a2f7a8d9d1b3157d58b607f81272806330a8d9cc2506261d3c09685732c5a46cc62d933b0716203c43f91ad10821dbc91c92c305da0bc439782a7043a0b5c19a8b88ac5b03fc093928b198546ce612818b072e1e341b582a706261d3c0968bdf27820e3c8d9562b8a2605eab14c78d21b20db2b13c07925a95876359879692cf259c2b585b50b86229c45480db0cb6587407f812723e22aec093957f18ae53f41c68bdcac3b5874237947b0b6a15ac2e188a9064655fc544908715764a0c39793e6a10f16d42b585c30a1a4abc39b9086ac3b5874237832325061cbcb125283a5064662b0ec5b52c3a138cabf8c5711d62f72b12c5b50ad6588e2e1961f9152138c9f350879152454445385bb0b6a060c3c3859b08e311c43ca496988ae421a4b3c5b50ad6170c45591ad09c6259c07f8127250e2aec61083132451259e27185b50ad6170c45591ad10fe22a442988a701b6587c18383352c4a1d3c99d876f0e6e259c861892f12622aecb118a8892cf2e145b0896712d2588ab12ca7916a604b4913561f8b6a15ac2e188a910a6229c06d961f2c4a24bc4988a792c464cec54456258ad6170c455887f08de04b4b128313212a47e439792838aee4a0ab12c56b0b8622a442989af135a138cb118bf111d62e72b11c51308de062c3c6839727ee06941b685a9057202bc04f84570d3e11b484383d90a6614b43a2854d2c434e5c9bb561f8b6a15ac2e188a701b6587461093c117b9587627185b50ad6170c454961b8e6e4f9ab0cca792782299ab0bc05f041d4f9e8a888530b6a1acc9f35615872e062c3c6836d039e046419b94b526c2027c8739376ac2743f4299561189c651bab07c1df05a55836594872f23a5476e23781cf0232457419b94b50312476ab05c12d01fe05349d0560984b60d5ab03d229235e510ab02c2fd0ed9580e39b95a0a05f) (q (ReplayFast.packedGroup 6 0x2222892c57300f219240ab91250ed95af633a8720ac0730c461a9603185558f61c68bb6a1b31b3c5d0425dac7a09741c98a952afe29dc18681352bce29923e7d0d902f5015e02b817f03021f3c3fc8104ad731d3c186876eac9b29dc1869157150d58f612e8393150e5ae4b2653298c8e4ca2a93c5b52c790abe18c887f235a210491c90952a4e44a417682f10e4603d415750fb87025af2157c2af21f6228ab60c12706ad097612e839303525b24b6081d52dab565cb688b9b17b65b4e39b95d8ada30c64b67c12d2bcd5b3616e86192ad55b2e39b879893e716d41bc89f2ad9355fcb60c25d063204b4aeb9655abce2eaa8d4c8570b3246a24f9c3b12d8244ca12ec39304ba0c4cb218bfc93df16940d2425d8726590c5fe825d186606a45dc89ef18fe1cdcb2a909493df0754acb43578e8a466212ec74f0b6a0e4c4f989ef025a15cc0c1878707160ddc359963d286a23e447f872f0e6e1cd439880db107e212443f8c7f036a0bc41ab9239024e18b412e90ef0f92319c414864f21c9590eabf83931866060cb598bb90f0e16d4b2156c7870a5b168d696c390b20ed2b60c8570b321acc8d456bf870e0e145cd55f3882e1902265c4cb019a57ca243d0a3090e45b60c485a88b3711640ac859b0a7645b2b5ec38517dd5aee63f838118a95ae654a8381150d5ade2d381a4ad675accb5ac38707022eaab59cc33071a2ee2b58c8fd09015abe18c95d6ad5b083c209863b09895aae31e820cad5317842f4867aad4f16842ae56a58bc217a433c51db87ae11ac0874393a3b60e4ab51c5e30bd619eab50c5e30bd607840ef8679049d5a7e2628709097d5a7604d9694ad3708ec76f5699827a0c0ab4bc137004111c62dd81830f0e11c2b4ac05b01a50cfe08d8dc3039e0cfc0b8808b007e49daae2c07b149d4d0632483db2b894cc602593408e071c0c99856938d5e1bf2b48c4470d015a3e0c382bc9b5305346d44e5b9cb60b52b46c09b01a559d60bd836cacdb049c877566b8e5e59a60939282840f081c10480690c79595e2ba9199251e55f2b15c127034d502621e90af07f94e0e0cd85a8a5cf1abc05a8e6a890f02ac133448188224312239c4810b16121a1ddd09527064cea1c9c7b92d1a11cc39b966d0d562ae4a0492e708e65a3439b8ab90e5e0eecb3686ab0dde11bc35f8393033a02d41e48e6a87270cd41c99669183d553e1cb83caa8132e0c325812d2cae20142729574a5cf5a34239873718aa0eecb3686ab08de4134973819d06ee5022973c46f2cda11cc39b968d209a3154355966aa4d70e6c1e550d7887649aa239c7b908e5413637786be9faf15948f84473877611ccb46966d0d563f5c86b502d81f20bfa7ebc19d0dde11bc3b196711e660b24168954f07824fdc1314473acda1aac2398f612cda1bbc23786be91cb062c3c6836c88e74b9cb4683bb2cda1aac377846f0ec659c49338f3305920b3c239839b072e59d48268263205911ce2da83bb2cda1aac973876308de5a34377967124ce0b3c1648f3311ca03fc2dd93f7209a060c3c38fd72a961e54a948ab9170623e418d8472a09b2a1c5af864b06364132973d66d0d561bbc23792e72d1a0cd41dd966d0d561bbc23787632ce23ccc16482d12d1e0e5c1df962aad1f4fdc1318f492d123bd2b46c127077546fe2b7864909ba46fab45c0370c1e0f94434881d03d14ed634a86b8a38b1a541334b7380f201dc5b943938726471415893b4acdb0ea43dc9640accf15342a782feaa9f1accaa750478822020c2284d57818a12b2239d0471aae11cc73a563f80b60232b1dc84906a9585e3558f609917322c79d4f338bba17b43a343bb8f720eea76fc6212a09322e76f814d1b490eee1dd83c71e660eec1d496410d56322cb33846f07921afcb0b963b200e40ac39b8ab90626307ab0bc3bb2cce322c1d49641079211bc35f86ab2c2e1cdcb378c54ac2f0ea4b2086ab07763ccc86bc3c908de599c35f902a9e670eec1e38c8b2cce0eec1d4964107820f243b1846f2ce21aac799957f27ee0b1c86b956b0bb64e3cb458a512cda401a9c7c24f2c2e095a799c76308de59c435590072c7e3ccc3b186210e8e17b41314f33aad6177413143bb875259043558c8b2cce11bc9c78f3307764b9e35f8f609e670cd439b8ab917060c8c325807725ce307a1ddc3350ec659c4161832307764fdc799568b8c9640929c7d1d508de599c64583a92c821aac9c786bf1ec21cdc62a966b86ee3d229c7d6670752590464581a723aa1d8c2379671015e1cbc35585b52c560efc9c78a870f0e1e54480882f2cd62994b2dc25b05054e3e23787632ce21aac79d83131dbe05346d295832d16596c9c7568b9e920bec163956b1dea1774131968984d63c4ab43c0392cb958ae35585b5079658ac79d56858c3e011445d5671ace25942645c7b919155a0e096939cacff16d424392590f2959de1669612ac570dec1cd938f0f0e1e5447c80db29fa4cec53b538f950e0c4c5f74f698f0e4e249c74c8b87525904355966708de1d8c64583c70776475419183350d7e3ccc877850b0d023da427290789e671cbc1618f491ea63ccc1a48a8717de2d7c03b92d69917599c1d4964108de322c1e083c90d7e59dc289962b08de4a0c355963f2cfe0694b40c18904c159fe289967d833259f2b1fcee7202e40447e6966b0696) (ReplayFast.packedGroup 6 0x298c53a9257861a04d4af3491f8b6a4c0c8bc48d789be50ac92b87b5262e1cdc5428abb0d56192437e88d72afe21fc48f8a74a62f235455d8a892afe29e43a7830d2b1d495eb00925714c521be06284590b6a16ec0c183810f0e06c429d880d0a7e21ba981c375070257ba444c0eb090a222498187b515454c0e23791bf2b0a29fa8dfc3812be1222607588892b1a235626f86ab0c921bf446b887f11ba21e446a915110a6234c06d856f0b6a1e5c3ca91bf0ee616642c680df075606c2444c48508de4c0c3da8888a6071acc3c38375070216d4af7879aa523217c1d94d8791fe21fc47c80db0ed615148a7491f8e9e0c348e54889ab0a2a22400c6c526ed03ae24287b5152e4a444008a930e6e15942be84e5016a361cb0e88890fd6235432195250d8a4d1c9b68a91018a4e2c25680eb07b24c0a400c4850f6a2a5c355880115220314afc8a5a900312143da8a9725224fd4289857d0d5613942da891f12425b6c536880114fa062c3c685a914b6115c06193c1101a204442987ef08fa03bc1ec806f262d200640093ef267555d606280eca6db42acaf480bd226d4d1e22b8459152213d49b95291890a1ed454b86ab09ca2a3432495751526564c1ed873725224db4548949d0806150c2cb8457101e235c9a35575890a11bcaba958514f955d624287b5152e2a3432486ab09ca16d440095751201587635584e51b0e235437e55d5899a12b2960c4df08b24b02ac2c18b2ba9361e42980b50d664f9cb0d84730e5e561454948018f0e56343ca4485890a13943da846f0d7e0a8435795ce890b361c18c812d2bce1ed424283472afe20045ce55fb8c8648e2a3cc57523314c5e2be840d09ea1132400c319025a579c40052b386f21accafd83b6a1f30f5487c52ad816a03c279cc3792c39361eb1e84851e721ed40c5957f2c6e361c1898bfb17221cdc35585b509ca04b406192b301fe05340d280ef015e1fac83dc85322a24c5a6c3c7b52afe58dc0c584e50ae6361c3a7907b025a4f04061880f102246b43f7815301da452607f93a2a0f74cac5db4d87825a15f4272857308de1d8c5fd85b50d561cdc8a492ad275603fc5fc8b47034a103427a8d8728f25a14200907aac6f32045ff8737212a58dc473563d890a3ce49fa846f03161e34289812725de0692afcc4e52bf157ae022844c9e7312140c5846f2baa55fcaf58f3906262fec9a08bf49e7357ac24284e52afe11bc0c595d50ae63ce46328bf50e9e4cae2d886ab0e6e4cac3b795c101fe23a40d28853015e163279cc12d1e7215cc9e18bfaabd71214abf95eb062658f2af5c46f090a062caea957f2bd659c4b6b56c3a7822ec2b38c5732c7a1d3cac7563d8f6a2ffaaf5c7b51901575609395d4abc70c9401655d5834a4dae2ba944d2cad4d062d89340a443186c308844a9e7313941ed922090030c640969670890b121418c812d2bae4dac3da88011e72579caf54f398632575c2da812d25361aacaf195d48d033d6479c83250d0120063da83192bae04b440095e72bd658f2b38c74f070a0abcb61563d863204b4af384f52bae57642b9846f0ec62eb45c786ab09ca4eac6c383251669578e1c383b523d2215c2cc955290031ed418c95d7025a579caf18ba30b6a0c6403c91291002201432d88d92c7a1cdc62b86ab0c921bf2b1ec573224a477462b55e389ca137c61f540f80f20314202932122514dae18c95d7025a144cac595cb0aea1cbc1e983d92bce578c9fa936b281e1aacaeac4e5255a2e9aa07c7b525354daeaec83192bae16d4096940f0d561394aea876d0c8657a4037912926d62002af1c72f0f6a0c6409695e72bae2eb48928ba2a81f1ed44e996db17e14fa62cc81aca5370c64aeb812d2bce2eb2853c3871759412e27280b527d1361e82596712091121609684851b0e1ed48538c31186a4a6ca078c2ea567552c7eb85992565503e27286ab016a586c406940ea53712146c390a718621ed461a924f89ca16d405a961b25361fac05e80eca14f1ed42da812d03061e1c29d924f0a1a1cdc238880d29fa06b41c680bd176a16d485384571ed21aac5dd524fa49e203496dd1512a4d361e2da85731b0e30c4615873700f2137c1ed92db0c921ed461a524fac7a53f243bc157249e21dc4024d87aa4e23e406d94fd071a361c39b8bb69b0f549c47c80db29fa0e34481889b0b6a15cc5db851f07b62ec2242d58b2b961d14af18313090914ee2dd853a890b0f4c39785750a2612144da8be5016a361c9fa87b52db630d461784e5018a4f9cb6fc7eb01d9121635983d90e5e16d409681830f0e549c47c890301b622140d680bd2dbe1ed405a80c52cfe12142728457214e31eab6fc6b307b21cbc05a967f09ca137cb6bc7b518d1578eae5958b0e8a5b5a29dc459018a1334af181ad0a7621bc40656d787b20f4c39785730d665b7c05a8d870f6a30d427293e7255a23a461796d70edd361e2ba846f251e4c9c61590af00f2137c6c385cd1afd5b7e359812d0ae6060ca9388f91206036c4038885035a055c05a80e308e55b7622c8f68adb71d7c931840d09ea051c47e90bf08d616a43d084bcadb302f485356d789ea10349fa89b50a261d243a790d117ca051c47e90bf08d64dccb64c7a10b514ab62da812d0ae60314b6485412b821dbc2cc92ad11cd5b2606284590b6a578c25685992aa6))) (q (ReplayFast.packedGroup 6 0x22643f7880b018657f2405c91f17551dce5e19601187918deb6c80eb090227c423787732dbe18da3b9c48113e203ac108943d187a592c26f856f10da01ec3b9924518a918de31b95f12cca5b6c5ed463796ea2cfc2b796da890327c4075880b09020c3431b8481060e03ac4f8831710160c345a8808b02324304095888317de453c4069151268d220e0758481060e27c418b880b061a2d440458119218204dc09d855502564d244d489ab0b0a1e34b5f8b9b018606cc40688110cb61fbc46c88831112307c9fa802120fe43c2444c5650b62147a441c3d908a211343218675098e309499c80ec80b304d43a785bb0aca16c43b788e711d2036c41f865b00b206ca31bc72f23a61cdc60f4481901627c424090fb076a215406d863701864f044448bee8c6f2e6c99d8baa890327c440580eb0b0a06a424080c3070e579caff83b50a72150c2a28135184a215442c863702b221fcaea87711832190c37388cd08d613dc9fe96952151120607584810e5e474c5ed873709031e340c5880b01d616144f88b830a7214d42b296bf130626145ed88830a264fd408d8357056e2f542d4846b08d200848ca813b09012e0e4f8880b2d7e2e6c3a787dc901703ac2c289f1027a54e43af96d910160c1c18b95b12dc2030c1c38b83030606c440887ef023204f4860806f010e020407380af21e1202eb6c89f101d6202cb7080c311122e0eaf28b5e901703ac5c1872f23a65b644f893ef18aa222440580bd018603143258cb92c86483466153ef8e6e2e0e07596df2ba60464ac993ef1705574e4f89697287b50f429c95d2ad2f27c4b6f96d90ebe03ac2c29539027a0e4c4e68c550a26370c862926307de100c2078c4f233e03142668459095a224442f83b506f65a5c3d656e182324fbc59f56df93e25b642b2943d17565b6e1c39379a6f2579aa1ec38128795a5eb599696adb3484c0755697876a5b6442c85390a6a5a5ab6cc3b50fba21642a285412d2f21fcaf388830eda192cb21cbdf0dce2f52b1bc11b2ce151c68558c9ca8a7022ca38543daba64de62a287dca4df1cbc8f2c11923c949863b0926e9107031422c8882a45f0c5c1868b50a3171d3c3258311245d016617882ed018a0162855c57b023649dca26930293e303ac1c9918b186604640c582b726f2590c5fe90ab18fe1cdc2b2850d026a1d3c2c285b513ea27c42dd86b324c22db41889251240e570447388e907b2165444e885327ce412c20184c7099a32142268c79119a021c0409452a4c342ac63f81190b0a16d4045833926922ee49e0880d0cb64f9c28f84c724c1462e1c980eb26f2590c5fe90ab18fe11c4a1e50ab823216144fa89f10a26462c9fa8357215630cc0c5878d26060adc2d4907f004204ec040848121824654161869f06dd42ae2c2918b0e7e1cbc08c835727ea144c09a85b513ea27c40c18787267614ec406881118f24544446840d272e1e543558c85119a13dc234846b0986465404a96972155564e08c95931b8542ae28990c524c6100c8558c78a6f30e4c2da80eb08de319c2b7963717fa4de463f83db0e6e147c44980db27822ee2b6bc0db026a060c1c59389036a115c8fa537997fa1d3c08c8c670ade370c2bd918b24ee43f4397873f001651349818c3326765b5c407830726f15b5e1a382bd297158de07583930232319c26f85b508de04f4193963716da193cb388c7f07b61cdc23f56718af649dcb1ed0af02ed58de1c980eb18ce15bc2da846f2be231fc1ed87370a3e225c47f95272afe30ca922c8ef1b863834922561d8e1257de3af83a126ed57c62bd811b24ee42bcac655e582324fbaac9c13d0ebe0c9c862843521810fe630d83f888ff15bc23f558d827a0cbc0bb5585a6ee55c6893836ca86b1d3ca1a5347a68e2fbaa0ec06f02e14fbe09e808b065e43029c5c5b506f250729a3c5b522f14c0e0c581a4a49f046c12ec13d064e05da075c39301d609728f3c0c323cd4896324880aa3cf031453050ab88b20314aea488983060e048f381b0910706cc97d95d488ff147c44c865b1c1a23a491240eb81d6121423f88830e6e1ed455d91bf150a55fc981488388fe03ac24287b5111242ac1869347110542ae9c5888391062a0c54480c52bea296246bc64b0ed922263da847f01d622242da848511ae42ac18693ef2afe29e49278a74a7df2a149278a88a1571ed444480eb0b6a235c23f848521564e2eabf93030aca4e2c9f4c74f070a1f763ee876ea71729e4aff8a56a1572a24aff8a5890fb02d4b0d96de88ff5634855851301d612143da95cb024e0f6423f830d110621f49a3d57f14e629e406295f514ad220e1c0886f2be22ad223fc5b508de4db443e818b0f1a06942d480af08ae4d1c1bd83b510ae214c85b847f09ca2ad243ec5b515062a2422c80c5099a1aac23e887d1106036c0ac89012baa1e542a193e8a6db0dd41c0917924120ec29a3c78d2c520db4995c69f08d942de26690b6a1575634444857d2ace4fd428980eb0b6a12140d488d72b16049c1ab873f2156062c3c685a92a2e11a49cb91952bed42ae2be89192db64e5c53590ab061a0e1409a80bd2bc9235e0c1838122f223e406d88d72ae14c5e86485a891af115cb6c81b0911303ac24288892856235c54f931714fe062c3da8aa309ca55fc537874f061a4caa98bc38106ea11c442b83b2a607) (q (ReplayFast.packedGroup 6 0x3d7434081212a9a55f4ad483f100b227048d9524390162fa290ac80b188945066228c4d258230ea892cbed270e305a84dc63d04153d768eb868080af1cdc2d985650a1a16ec3a7830d070a04d4b5c92072806239c1e7803501b620fc44e90890366518c02b4b69864e45024c1c37907651a063da868091ab0de490a468191aa480c9fe942b13062da418c95d725361a0418c87372bae04b4892812d0632480caf38ba28d030c649018763187619249e184eb0d022fb25b4c98327fa50f42d9873728e2480c5b485cf0a963d740c1838106ea45e484d88f908c612fc06d80bd03613d763b18f5d14fd2da62d9873728e2480c26384f116d2060c1ba924296d329fc5418649018a10145b486cf14b151c6544960114cd50f6542960114c5509e53a926f1509260e9fe8983025a0c640c581a101fe516c8d68859237f0de41db49f181fe47524c1c78d13e2509c2e785491306118c8df4983a406260c1bc8f44a84f062c0d1848d0b52503e1bc8d0693e32aecabf818b14f206843a7830d24491a064f8868109e2313284dd09b0e6e490a84dca85270e2ac27aec4eb0c923d7484d8f58a7fb1b0cae5812727df125c0d3538d8d8a57da9c3c0c5070255ea921d13914b20e0492148d58f6a23526c3d07f08d9235646a8d87270e0c3418c8a70a70f4e1caeb938d27de2fa4b698c44a7df04b40c581a101fe4a2ca2d96c7181d4e36aeb958b2b2e1cbcaec8be8a70f29c49c3874f2b2e062c55481a1244b03fca014d8791aa55fc9c68319155a2a040c1838106ea1e1c9128a9b0ade19249f78aa90b661cdc6c353efab96562c36184c727dd4896ac89225154d4fbe39783d9155a2a6ca4e885907654e36abf88d5270e04b42b995d718924fbc622873727194fbe62485732b161cbc9c6d3ab0d7e2d6c35683251e754e1e540818307020dd41c9913310b221fc48f872f0e6e562c554481380ca034a0d7c813035d4d1e2b58cc2a67303fc97bc5b31fad48ce1f48dc290e71cdc2d984050ade48cc3b6830702ea05e407f806f1fae21cc21752338b6615bc47488ef0cb638347eb923301fe01bc0b952b38aa216a21d7c6ad075d3da61f49451258a3da2951c5b322f1482e18c920aa4df0c348ab524586ea490e3c395ef0f31361e6c38798a44b0314abd520d8256490a8ecd163198546fe0c585a8a3170fccaa850ab89d252827b4d3f52d6246aa6a4c6c50dce55cc5d34cc38b5e170a65cd61d0f8530669c388549707216443f876c96d31bec95184b093e703142b7874f070a04d42c881b293e304b4a0749eba42a23ca4c1c4d909d62a7248fc53925ed163635980b50b1a4e2a46ac5bd101522661c383b4911f223c42e4883870e29621c9c38123dd0c462b5830d27f103ae37395f680b303ac02c831103a211bc40583932b52160408d81d108de370c2e791990c3e50240b9813b02e21cbc1ec83d3098e4c749fa91d7262642fc0d389b513ee02bc3c386ab2cfd0c461c98311101603ac02c81d123ae30c40c191eb17f60e2c09a874f0b02173c23785bb110631942b7889919021aac6408c650ade47ac5fd811913d627b42c081d10b9e131c282918b16d60ce4acc93712b6605c42ac8137010a00848f0846b25de026c3d084c49133131c0d484f918ee56ec2c881b4910707448eb8c310f0e16d42c085cf098e11bc98e959b2b2232045b58c770d56192c22c86bf054a3524ade86fc901703ac02c858103a2173c23781191016370c8cc95a927ea10f40b89313031202ec0d3487d862e0c345a7480b81d601640e891d723d60c442c085cf101621f418691bf17d921f6075805903a216042e7831123d6475c441880b10fa301c9128bec901722641868c2109f2202a44cc7b51842455c62b488381d601640e891d723d60c44ac8880b061a0c4402c80eb23d607448eb9591101621f609a838513e5202e60b886f17d91206183913288ff0f6c44443118e6e1204405805901d61ed42d8850d0b0207442e784c7072611bc43e83070232475c0ba81712b66156409d88990d5611fc441831111aa14146158b6513c2278c3c38f69010a1e5422b90bf11f216a43d096d691ab07448eb85b10a1a566cac88b572dba2da244ccbff06222dbcacd80b50d664e3463448838b6214345f28bf51ed2564422c8bf888ff16c41ed864908fd21f6240880b00b203ac3da85b10aca14342c081d10b9e131c1c991d711065684355887d0d56159428d8be52c06462cacd8b56910715945ff8c350e9e11c48ec487d8f0e3da4ae084590e9e2fe427a8bf490db1164aea480b8e6e03ac02c880b062e47ac18683070f6a16040e8811902ea04ac436914f08e22032436c0eb00b207448eb8b4517e2566c46a8be690171cdc959463783a2475a240c05923d603aa02cc0eb13e2016439791d3090218dc1868c1f24de1dce3b98c548c6f120407580590e5e474c31b8c5513e21dceb008bda8c6f03ac02c872f23a612044f896d9183e04d4af38bda89031cdc02cc48113e203ac0a486370e9e0c341c280590ee6202c186915718791dce3b9880b8ade1f723b9c46f28e101661c2830d0e9e15942d8942700b118de24089f101d611bc31b8773183e42ac48f8bee8ee718dc2408c0909be2e6c061887c8c6f12044f880eb08de04f4b6c8637060e58dc3b9891f18a91dce4f884812db21dcc26f83db1112) (ReplayFast.packedGroup 6 0x2d84b0e8bad0ebe0e6c19580c3005a274c61f807921022756b05815093a7118c27790ad2ba6034c62b92c50e6e4ada4c3c0050ad6171c45591ad114e036c0e781832bfe1d7c1cd89d114ce261c4c48787025a489c0d68b41064602f401690ad178a01e40a880ff05661cbcb2249d183064eea175c46309de4dca002c56b0b8e22cc3f988ab235a229c0ac80db039e06a4895875f07360bac4eb89d513a2274c5448c51025a489c06292ff25fa4cd45b081ad080610242038c3f0d8a06040bf87ad07921e2c3c493b92612467c2fd80d901da03bc75c802500090bae2b585c7114e036ca778a6705d62ad2a77c183025a53f40d6838d29dd44ae455887f114e036cb1a8a8917e249fca35831318ae44ac61f563583064cec53c968318355876aff963517e157feaff933b071a2e72b03d0ad178951ce40880db111a229ca3984aca987062c06187cf298606cab01d653114d57fe0c1933b29fa06c40618a56abe3077ca0d55d9a7822e82a56c4d70b5a170445380db02b2576298bd4ad262d57be2798463295e103497591c30d6e0fac85251c38bf243248e155e58b1e1702aecc4592bab031499e55d387d251440ce849eab8306b499a858f02b2229c93c54759022036c44688a728e94eee06193baab7b049c98145238a3e148c1ec80ff2b7727bc24f55a18c9216fa41dc3391075563e2d2819ea383155409d91c0aaf7104c2ae5573864e04640b85551826e04440b9550d98620e2c5fd54b58c3622eaa38c18b2a2d50f61378f08a84f0c3418c8a76a83b0e1c5ce4529809214a2a04c1ff00d9501e47683b289cf139c2e348a1914220a29f9c52d251e46625bcc05916f14dfe9bf885c832704440c953ef826a0e140d953c3870a4f0a54dc059153534260c58d092ce94fa6abf8c0ea7030e1c5d153798b7a0162907c135071e483a448c61b0c32463a40ac891102a06b29b6c61b0d752cde5ab838d166d4c562f286baa5e34bc427384cf18a14bc661c84d5187d4b0608c94b4a4d749ac47852758b5e15acb2086ab09c2170483d88a8a4df240c935d18d268d49262d29275217d48ee2f886baa14304b485081aca4530ddc3cd511380ce444a8f4c73f25e145662d79158a2670c8c9355125899230ba87dcbe927aa31127a8c5af2c0d35265fa933b1855307e02d802096d315949f949f18b6a4c524d4c56f2b1d21362b285b30e6e5ae417e9178856f15bc91d419383260ada41dc085023a05c2405c385026a47a23f6c2471ea11dce021809f2a1a0992240d0df01dd0e4e2d981078e6e45e202bc7ed02321dcc08387ed0902475c87d8057060e0c5c1868171135226ac5f78b51010a01fc02c818306ea1e1c85f8c11033e02dc01083b32b6a2154153963a80af05241c9880b0b661cdc02b936d17dd202e60f926f18a90e4e87d880b03060dd41c9913310b2474c43f872f123d202e5f7880b1b86474c62383e90e5e30f42b793e88ee71fb408c87ed064e04f43af95b12426041c240817110760c5c4f88773010a01fc02c81412c02273c9c08c468ee70c9c09e875f2b6227c41d492132d661dcc39b85b316be060c1ba8787109a45e24f8c32702e2261459f80590282021403f938117991dce90992490ee520ee3f68b690abe484c924810709020ea441d85b30e6e4db45d596b326f120ee1d48c552d76060c1ba878707262154424960917b5041e3f6810710751a062b58cc31166217c340483ba3ae483408c856b198622cc3f9883b060e0c5c1868171168a264c4c7806f0116021403f8be7217e13a4939819e90770de42b58cc31166217c9f741078fda484c4f84097812e03d441d87d5020e041401a92ae93e327c43f64a2989d203c24f8c3792376161408c875f241a15ac66188b310be22a48a888a702b216bc24083a913e21cdc90a87990b2a0ecc514837b070e1eb46a48ba293e349245d4838707651fb6892848125821fb4b6a8a7700ae565c55c47eda45215ac66188a90cb616bc96091252b2e1fb453a89f11fad4ff6271858c8fdb15ac66188b310be015c3f65229a5820c642b58cc3115646b44f89228a583449424093fd2c9a120487d8319025a575c5f7837907622164af392c0a7fb4ff4a03920d14d5501e2b58cc3114e036c02b9089284e05f4aca53fd8ad604b466188ab0632575caf392c1171d4fbe18883b127870e1c5c752c1825a1d3c1c282aea24b449496093878ae60c6466188d591aa22ca960d57f0632575c09684812ca90fce3a283f30a654a6e39f872ca24b55fc24091250ad6330c459885f241a2964921c387130548562d381a0a41b15ac66191b39166217c1c0917186ea0eca892ca871ebb580453249f389ce45c24e0c0ff280d21ce09695e717391fb653a8681861a0e141da44818f6a3d743408581029216f4240856500ae47ac4e0924317e2480c08c8be70b9e192427584f117d6101406288730fda04ac5a2888b0672507495f49c18e6e16cc8bc936d11f2240c18380db1136453c9068fd689033d74340858123d612042e784f113e6060c1ba926f138244924f9c4810d0216042e784f1098e480c7ae91eb236630ec62689f317d946ce24089c18d0216042e7812127de55f2240c6810b02173c34091eb0b7a27040c1838106ea49bc2408059181d12062c081212afa466430f940902e605c4095848093833d742de92150b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e34203933f04ae093c041926c880f1af40f5965d25cd0f461cb876d0ede055c321874900de0954458937681673ccc13240b18316144cade8127220214ca03ad57f000b073c00280b100ea16f42b5947b0b8e22a445380db13a216bc195933b01650cae1d49641155902ce52b91510f0e297c23886ab14c61e54397845c80eb02c40c18005075216f48ac838d00ea59045e740758162060c096856b1986229c06d81ad115646b42d788a922a222b446c885322b20e2c1c6837b0f0e01d400285bd09da492405e92270e5e1cdc05986ab0f3a1b14b198557098a115c2d28483015e037c90281a48283044c0a040b381662d2c2158c0e816711745e540b180ea129c00281cf0b7a0f44195856b09da171c45688d9115621fc4549151114e036c54085ad1236245c1d485bd0d56101c93a8795016202cc2cc87850f06116c0d680c30dfa1e7432286470f9a232c36e445b8a8a04cc09893290ed5101e2b5872f0e6e2a14093966921de0c1c4f98a7e865716f400283d1065601d21e8c3a9080d0cae2b58cc31152129c276832b01860f449f38ba487a313b4096856b198622ac8d6922710fe22a442988a7107e16bc39787370e621cd41e882df28d61d3c91c831325861914a31807301be132c3558473079e116a265cb5b085643ea1e8c7370e5e030c1e88b4508562fb21e8c3232cd22ea2195c12d0ad6330c45591ad244e22a48a88853114e036c2d785bb035a164c2cc818102fe0f44924872f0e6e0caa1e8c8ab235a21fc453883f0ad651ac3a7923906264b0c44e864528c601c403983d1276d0cae2658b5b188a59a41958be88997165c8254075800a073c1d4856b0b7a01d40c184cb2c8232ac55684d7018a04b48d344cb8ad613b42e388a701b64cec45591ad10fe22a48a881590306073c2d7878709961a943ca86ab154e03140d685430a8a274c25846a58ad61cbc39b86a5295a2aa422e8a708d4b29cc22e8ab0899745443c389d1030604b491381ad018a2f2459d84710d560cd45e9966b0f291176191966880eb0ea42de8075080f590462440758ad613b42e388a702b201d452c8a8109962a0a03ac5af0ad613b42e388ab235a21d443f88a922a2229c0ac80db075204b403a897f08ba03148798407174511766218ba70d56030c97040758b5e15ac27685c7115646b443a887f11524544453815901b60ea4397873708ba01d406290f3080d117609692270e5e1cdc8a08b5d08570cd4b344407825a06b42cc84070f2a1aac62192ff266a15044e94407825a06b40bf818103661cbc39b87310e6a01d497f933507a2102420386c7108a59b44e34075acda3132002c1cf075215ac237800509da171c45388a9115622cc45680db22a221fc43a87f311b2213c0c1933b13a225d452b890d12221d7c1cd85af0f0e0c8c22e8a61121e29743248075035a02fc4bd87950ed61a94354842a92f71924231872f0e6e298c09391990a964602487c2eb0a7f1b14a92445d81b627443c38911121a243c489933b14ae060c0ac80c5035a14fc2a18545026604c49c484b108ba117c36589d3130e1cbc39b8a4914c600b49cd49758ad613b42e388a701b6274499d8183115646b4096922729fa06b41bd80bd018a25ec856856b09da171c45591ad10ea1e1c4ba964492ff01e495e4975a44e1cdc4bf8975167214f459e497f973214f45c94975866a1cbc3af802d12ea01e40a880ff25aa25fc4c082b292eb0cd44ba8bc112ee4e6a4bdcb9712fa25ec59d875f065600b4b23872f0e6e0acc0938bd2909f15ac27685c7115a236445987f3114e056406d81cf109e29642d780c301da02bc8798a83225629fc95fc6ad2b4144ae23184ef05d6128436292d2a1e7030c3679336937b150c258484f8752213c879812d0ad613b42e388ab235a21d443f89bd01862e8c03c864902a210bc95f80ff0a8244ac5d449bd8b5e15ac27685c7115646b409688b30fe621d44549151114e036c0d681b30b320deca77875f2492489c397873716ba0cd40169569066a26f49dd54ef8ad613b42e388b30fe6229c06d956917464f045f353bb987626fc9cdc127056543ce231856b09da171c45688d911661fcc27790ad05d602f436280ed0df202bc87952b78ad613b42e389bb915a2364a92484f8ad613b42e388b30fe622ac8d6887f11524544453815901b616bc4dd884f18722e9c0619568937704b42b584ed0b8e22ac8d6887f11524544453815901b616bc4278ba71376030c0d6859924931ab43ca484f825a4cd4367884ea3c7190c9cd4b5d96b214f45ae512ba5aa1daa4ddc72f0e6e14ac626484f825a031497f92fd266a06b40d983d10a82102420386c70b3206040bf89d30e6e1cc439a8845138e4be44dd48458f9a4a04427807325860e4229ec1272c4d118692481a4885714f43a6874b08c24e2203ac5430a8a10bc215876b0ee201ec03a860b0e6e0c7442283e69683049c29949d3a3c61daa4c3c64b01da03bc37e876b004a1aa43989280800b073c2b581a9000a135c27489871512314461f812d0b5e330c45388a91156036c32d91ad2c3a274c913875f073658bc5b049878ad6261c5a0812d156a060c0d689d1017a581a5a0ca6713a22ad68b78cc2930f060c55a8bd7071a4562002c1cf0ad606a42e388a7115222ac45980db0cb646b43f98005130e2a2409692270b5e) (q (ReplayFast.packedGroup 6 0x229c06d874f0a8a1e0c45987f3114e036c981878d015e2e4406194c301da154426b91a517f102fe0d485bd000a075435e86ef08de15ac2dd85af198622a445588b30cb621fc3f981ab0a4248343408991131a0d5c5f691f1255e1cdc01a876f0ed60c5c30084cb026604c408287f50ffa1f1443580bf07c6108c21380ee86af1a049068993131e04642bd91d306ae1cbc39f91750ad6330c45388b310be0de48a183b30f0218ac1bd8beb0f5a155c8d245218ad6330c455887510fe229c0ac80db02321bbc23785bb0f9a04d4290933b1862370c8e9945107b21cbc6a4876f09d20c1c97e8c2f234a100c94a93488f9b15ac66188a701b61e0e5f2840793a22e420d5c56b198622cc42f81a90b7a00140ea81190d7a064c98180b70172101c21591bf0d0202bc237878302621f3409583070ad6330c45987f310be21f40d587d5811643023e6c56b198622cc3f988ab10fe22a432d85af23e24abc39b80350ed6041430087fd10d60f8c211842701e106ae603837909d20ecc0d580ec8f070c5c183856b1986229c377846f0b76132c4d289a710fa1e0c010808b02764302265c56b198622ac43f88a90cb6229c39b84ca8f070c1c0ac80db134a269c43e8c07004201fc274934925fa469460b442b831610aa203c005035216f40ea856b1986229c06d86bd0dde11bc2dd8407026a148432786dda7822eda327c18b02324c0c215c5131b861244971440782324c0c05c80b7015e064c2b58cc311661fcc455887f1152196c45385af08de266c4cc8995132e0084027813b0dba2fec8f892af0e6e00d43b7876b0c02101c09881050fea1ff43e2886b017e0f8c27480ec880f265c4cd818b01b61bbc23785bb080e0894327842b17ea57bc5fc46dd932e266c0c5887510fe15ac2bd8dc323a6514432283d90e5e2fd45fc876f09d21014183842d00de05da35ec0050b7a06a40a481d48d5313a42e346a58cea112a323c46327bd1916289846309e652bc98b45218ad6330c455887f1152196c45387370a4118ae26b80c502b2036c2cc85952679148692884cb880e1daa22dc46309e652bc85286b70d6a470a215c4d7018a4e82002c7b70009107623184ef2ba5102e274807923690cae24c912281830f644f840b18b4a0664251407581fe06749e8852080e326f42654005800a1e341cb85bd039e01c403a832b07920ea4b20856b198622ac43f88a90cb6229c9fb85bb2afe29e409a874f01820f1c928876b14a6190c2038abb016256f409382c70172514499644078b5e15ac28691f1255e227401a86010c5610741e8c65507c60a0643288be81831cbc39b80b1157501d60388005018201d20ebc7d510e101d61cb957f03161e341b680750a261f3a03ac56b1986229c06d818b0f1a0e5c1b68259039e01d4276856b198622b446c88a922a2196c41685af23e24abc07f83cf006a069405786ad0f2a1bf414087850f06192c322864703ae4ffc0f440c1800a55fc038856b1986229c06d872f0e6e03041e883c72cd10f460e7807481831cdc397957f0f1a073c058807594ea4f0453140718ad6330c455887f000a0ea42de807500e2425406096412afe304a060c0050f1a0e5c1e3807503160db49fb95170572030428996690b5258a43a283d70d3e5882060c005072e4fdcabf856b00e2330c455887f10ea13b44bf878d078e425403a91ad025a489c454915110a6062c1b68763079203046038c0f169e27c4203845b05925a2c7c540c18b5e15ac66188a90cb647c42868071115621fc43a84ed12fe04b445987f322a2229c00283970b760f449bb87490ede1dac44e814d0c8a4adc4e980ef0f0a030c06280c10dba102c46743d189da15ac6618101915a236429f407180ea15ac66188ab235a04b491383a90b7a1cbc39b80712c822dec2158cae80e300141cb93f7054e01c439780750ad6330c45591ad025a489c0c5878d06da55fc0809669024e0c1c19a90ef13e62d22080c3c9020101c639b812d0ad6330c45591ad10fe229c41f80db0b7651ac3a78313278248e496182ef1ea2228c322807100e6208c41487f7021614440bf889d035a03143eb410189da1cdc397856b198622ac8d6812d244e22b446c8c0f169e1aac203833505ba03fc8d887690df901d6096856b198622ac43f88a702b2036c002818b0f1a0e5c9fb807502020f4484a86a51842144c2d484631836135c97e8c0b0a560b24a2846a583161e341cb836d0d4a144cb1485a908ca0992352c56b198622ac43f887509da25fc84a812d115a23644549151114e056406d85af072e301c352937705d61d2460b80c5266a06b42cc89d28d4b13b429f43d1800a1e341e4810100ea15ac66188ab235a04b4913872f07a222ac43f80b118422e143a7831324720cd48f143d1872e13b42b58cc3115a23640c592b70d8a4ddc2a6855b0aa6155c1e390b10d5a1bf43b4900709164012080c0750ad6330c45591ad025a489c45987f310fe22a432d85af000a062c3c6839706da09641a383a90e6e47c493f92af01fe04041e781a5015e1a945a9833507920e5c0c580ff034a04b49138b53015e1e341b6856b07a2053407380c317391a962b58cc3115a236445987f3115646b44549151105a16bc27686ad0dfa0a043ca80ed0c8a191c0eb87852a461e0c06180c1017e2112265c4d726691176062933688b7) (ReplayFast.packedGroup 6 0x2e6611982a294e71014a394a25a11e330c5138a25197a15a45394b9789ae171452988a6972b1c6438684a4971b135c5294b7b8ad2158464a4b5d834a125c29648fb89ae03142b488c9080a1936453947302b223ea2dfc64d0b7d2cf69e0916f0b8927ee1eb83d3094519164fd8c830c8a31f259cc78d0166128424f861b238525a606689689563463466148b18ada0c2c9fc424d835216f40ea87b3012e55fc1268a7b0f6e29a4b018ab0849b06a42de81d5072e4fdcabf818b0f66025c09687b707922d240d295bd058a0b042b680ff198622ac8d6815100de22b446c88a90cb616bc0c5878d06da1f3c2a9859d26ee1b14458824d167a2ce403a84c72a492d261cb8406967b30a45c6887180ee21c259ccc23198e2e1c27690c28e6715e48cc46cda4e60692364c6ad2a4a1e5436686c90e652ac64f884ed15852a9e6a185a890e30c3c0ab4739915a236445491512a4a1ab437e87950c521ce432b47338e661ce443849d5825a22cc3f988ab235a229c06d89d502ad29d606284d7114e036c0968a750b1e06b253ac56d025a22cc3f988ab235a229c06d807713aa5502539d5ef0c8a327a52bc017003a0f5406984be94a7056406d80c5036606c42a19288949304b40d949f38ada330a4f8c5af0b89271e23184f3256647323eac3390fa926f64769170936f1614a9c49a58cce26924d9d39f1721263606d8853248d025e00280970b7a06a4a6f4969870e06ca36ec38d17c9101e3c6818b06da1f3c893855326ed025e04b80050b7a06a420381d48d0316b495889d088e316b427185c311661fccafe4407880e11c42b58cc31166217c921856b198622a48a88853241a4ff45d24471aafe15ac66188b310be101c921856b198622a48a888530d024ff45ca44078ad6330c45987f3114e036c45486dd1366101c09e8327131a0f7c23892c9174230ac27180c3226e4302203c9692676101a4b4d5d917c91b76abf878d0ad6330c4548853114e036c4db84e312d2586c36e8bfa92d3062c2898dc32b7a16a41ec80af12d126de5d993c117ed26ce5d989d11859269632e85f881831cbc060498d864e04f4ac99670930f02f4a59497588ce02b2467c78d07ba4dda323c8b310be45c2059c51527b1025e3b1800504fe025c90680b2840b1b9c32340b3800a02cc04b81a90b7a0754467908f1166217c102898291af24348474205800a02cc04b81a90b7a07544678737000a02cc04b81a90b7a0754467856b211e22a432d87d707b20e1c1bd88b30fe616ac3af8205214a235c25184a50b461c243d648d7870e02bc05f957f174d081635b86b5225e0ad409e875f064e56c4abf814111ae02dc05c896f0409235e3898522919f233cabf856b11ae330c486c8b310be260a46bc38707022ea2467c13d0ebe0c9cad881190282144c2bd8dc32a9a05dc1fa908b274d1c9618b88d68da34f5c16946a989ae318a344c4ed1901117e27484ed18d10f7e4f88c3087bb062cab841318dce1f0a04bc56b130e1aa44c388cf0166001404b88b30fe604c44e388ab10ea229c06d856b09d227445db875f08360c9c09e81190a2615ec6e189bd02ee0fd4845809082631e1c057837722861cbc39b91d309d24e7c5db4097930e24342d788ab10ea21fc45491510cb6229c0ac80db130e02cc467813d0232052416f80050ad626349818c35136e26cc27489a526a22d5c3af8ba1018626f461889751fae4abc279809707ba0f7c617862b25fa1014a5984b10f2a151409981310d12117c3688725250126f6289857b1b8621842ae83d900de100c21649a58e5e1cdc8e98c30931b261c05988cf000a26324c8c1e52c1d263605788b30fe60c9c09e913f09d24e7c5d049878ad6330c05988cf064e04f408c8005114e036c4c3898d034a06244d289bd000a229c06d8991130d2696193813d0ebe56c408c81411322161487c96a703492636193813d0232050405b80b90ebe56c44c88585218254e44c6499193a22ec24c3c987115a236445987f3119e02cc00289a5064e04f408c9303185613b4860806f01de44ac0628c2e930f02cc4678327023205040028991130d26f604390c09323229c06d8991137a271c4f8c9d1176d271e3c385af11524544453850d0e6e4abc9c4879507b246424dec13d0a2615ec6e194512a9a05dc1fa89e10ebe422c87849918f0e04f405b80b906ee1d7c8a195b10e5e1cdc8e989ed132231924c3c0b3119e00144548119130e26949818c31186a30ac27e8974934b0c9c09e8119028202dc05c913f137226d44c88c2a932f02048604991a18226360408020930f0464a28957f185525ee23184c092eb16ac32d856b12371cdc291491789da171a488c585212d24362d792be919f00142de81a903a921f618c8a6a909f1e1c422c5af198620b685c879a8ffb1fe443347d78b56147a3e6c38127851e0e28c851705790d5e23192b3098902ce00280b306ad1d965ff8be50d7b16bc661852191524544265c7870d5a48a2215d00d204209cc7e443578ec609fe2de87c2835713b426b8c1a817f135caba40b3835216f400281d5017e04642b58cc303564834059856b198622cc42f837927860eca059c119260602dc215856b198622cc42f91bf02324c0c057818b060e1d942b58cc31166217c454882d0ec60de48a183b30f020dec1b6825904fe079c05982dc8357))) (q (ReplayFast.packedGroup 6 0x35262749568997b0e0c1da4c7b89c64d3c9e04c4d8ebe1eb2126c1cd263904ce26b845d114e09340994ba7839a423255bc42707c5294e22f8c6709d63212512c37d23dd26f690b93fa8da31b4416b466b82324d8220cc14705fd0f7e0c580b7280902fe09e875707bd01d60128a53156e01d426b84ed017e106433589b387021d960c185af137919ae26b89b32466423c626441980ea294c55b84d709da02fc8d9802500ea28943d78a52817f073c3d78c7a80eb02fc03a84190702171c29c8661a29e036c42a9170883302fc8d9807487bf0cccad84075817e01d455b81cf07be229c9e68cbc87bf036c4e88bb4817f27c405f802500ea2adc0e7890d185d02fe0128075156e073c6178387174d01d61ef807507020d5a03ac35713e200945298ab707be1d4c45388b30fe60dec22e86c50f5a22a429780bf0ac2169c2d1859f0cb6056406d80c50b0e16f42d78075083204f419995b12a724984330919f0e821dfa20cc3851326263c08c833d0cc203bc03792c680eb1ebc1bd85870a1201d420c813d1ea242c220cc385018a161c5f38815067a04ac90840bf8b4e168c2cf838506f61d4c2c389cb13922fb409e8333060642c431e806b017e467c20c80af0cd60fac95d84a287bf0d5c4f88a5306f635241c58183018a1d4c55b8587039e009445388a901b6056422e865b035a1b143d7812b0a72150c3d69563095a167c2d185a70b1642c429783df1f16103c3b283332b620bfc330919f0efe0fac164861902ee10dc24e4f8b86f60e2c0e780250b7a142403a87651ea31d4c2c38333060605dc02f863d0831352655b81cf004a35249e68c31246642ac6154d49804a2adc0e78a53114e11743d790d9186919863358661233d32f663b92332156318a65dc1b3036214e4af2445d82b2036c22e4ab794a616f40d487b303a929ce4089475111a14d425841338b8a171c2c5813294a7294c0c18ab7039e025c53984d718fa0e042d788ed130529ce5298ab7039e025c5398c7d2c022f62539c35714a62adc0e7809707020e345de4a53956e073c0128097186e314c26b80c51976294c45393cd18b248cc62088c914e6163c0d84cbb870e2eba5cbc4d706af294c4538356956f05fc04b8ab702fe025c2d7802515162e5c1c68a6882ff16f40d4814903aa1ecc0a4817e993f062cad244bb8b4a12ea3ebc5610fad310e2b596649847158ca054c1d8b0a567255ac2f906b243ac8768266856726441594a75862647e24eec5712371276626c86fa93ab077c99149998ae64eaa4cac56f26a1107e097841e8b23134c2c8490f8aca4f2240ac4d325f91ce62b391468d9316d4ab04181a6da127a0bfc56d025a05fc0c181810d9242b405e8ab503591b260bf8183025a06a42de81d5012e1edc4cc88a701b61b240d6418182fe06a42de81d5012e1edc39c89f1114e036c4e881808e7313b42748ca4830327c44549151030210262d784ca83031edc5f1417f804a025c2d78815035216f40ea87b7132a317c45684ed11b205fc4878c5282ff229c0ac80db09da106c2d789dd13b215b409680c525fe29d431581ad13aa10240c0817f00e61f1445e92f90e72316240ac025012e310440a84e9119222cc3f980ef01862eba539c56909d203145394c1788ca1a825f4c06f17bb19dc2284a2589da135c62849b389ae13a461c49998ada42142e384d719812656545908518bd2056620807915151b2606280c317b11916838906f0de241b21abc0c509ae2e5c2e3858f0b1614d40d892fb1aad04ce29c8132849b163c2e24133818a205425741018f520f72012d57f004a16bc12681cf0c8a09fc3a9858703161e340598133020204d41c283570d8a1ba437586c909da4fec45988ad10be23641da86fb060e190ca8b95088d93009408083850d92235e9e087d381b621544c146c98266062c3c68025020204d41c291ff0a2619145128bdc86af47fc2a88357239a02f426387d28203062c3c6813323fe144c01285af049a073c322827f0ea6040436286c909da26ec9fd46c9973a30841c388d68203062c3c691ff0aa216bc9bb91cd06f6131c08041338f1a09340e7864504fe1d4c01281330f5a0f740d5c119260504ce3c687530b5e01c41bd813303561a2648693fa83572f5c9e080db114e423c2978cba826716bc0d58101921a1712012d57f0b5e09340e7864504fe1d4c3c6818b004a1b248ff85130202036c45385c5211e1a22080c24d039e191413f8753004a1b240c5878d0b5e04d40998995278204024cac2eb06ae117c05e87d3a97e1712364c78d0b5e01c463d84ed0b8a229c06d93c1176904ce012878d049a073c322827f0ea60dec1c787ad020304045dd40258f1a09340e7864504fe1d4c2d7807103162fe45ff8999132a47fc27685130b8a2fec45388a9116622b406d91510fe62364080937706ae0dec05e81b113662e440d98599030205fc09980ef004a1f4c36441018b5e13b408085c480e3031426b8b970b8a0dec45387ad01b605643628070944b1584327c8f5130519163d785af0c8a093404b957f0b5e062c3c68beb17d2193c60e8a25114e036c9e08bd897d71b9c4e34be9972e0e141c38b9e8c8b1ebc12681cf012e1914abf8c008c8b025c12681cf03161e3405981350c8a320c84788a701b64f045de46458316146c919864511f631aa5e9d2911165) (q (ReplayFast.packedGroup 6 0x142c27181cf1eae4d8c05a8e38868316f44ca8c130752161486c8af1023245141a093c4a1b3046419f8c21132a304c27193cd11661fcc0e781a7015e4e7c5ce433f932a304c0e789ad135e046c19f857b16a655dc57887bf0b7a138c86c8c1d267d4366605850b252a01ec6d04995935a26bc4ca923321b126564ca81051849265661093d11852159439b81cf135a26bc9608cc3255202e445580ff10fe21d48e7833726a64d3c03f8c0b16a613a44ca53d1839e26b44d792c122e6046405c813b26a54f261df8fc2a78b136c61447bf984a1efc02c8c28a787474c61053bb83ca078417d4ab78c022ada9dbc1910f1a0e8c1b653b38baa07ea7f6c1c9087d373e7f684271b9d4e867818f1d04d63bb29bdc09700b14dc61bf9170a48349042e152bf8a0e14ac2845087839e421a933c38507022fca906c7a30b5141c67a986f120e1478600a90018036035a7bfc6cf15bd04160828b378f7211b63da82a0855b31cc5868059191104163da858103a21ec495f8105055a475c8f581190672566cacc883b15b64e6c9b895b30ab204dc59b84f12b4e11b449c809b21692cde6e183392d42046428280b7004217cc16cc2bd0da10ab608287b50f622cdc7bf808b010a01fc10881d1029247ac08c8339033e5a842d28c9f23c217842f985ef07a65a943a386bb05b2128c11595571f5e40ac77390252002401c07a876905c60ab27bfc08b010a01fc0e885812ace046c8f083392d412cde08281d115b704649be4105820a0744aa44ad99c62037c6cc410583a2483408c810523d61ee48eb858126f605ca565c5ed05791f362da93be8c631f342598ae706fe2b62259c37d07062b6a236c7a120fe11b42d4410583a248342c0811902e604e491193652aa247ac8eb87b90f6a1ec495f81a10b4e06243d68105289a011402180b90d7e18c48518f7f26a20de42594631a4ce18cc16d86310cf512ce22885050dd608246d78b37159504160e8920d023206842d381890b0205cc09d91eb0f6a1ec464f84b3020a1cbc16d81df1cde17840f74105a3d607442c0811902e604ec0d08c9f02e2052478c8ed91e4a3cac6cc80f5059a009c0828eed0ff2088c40d9246a41b4e8407f81d1034206249d080ff03a2069c9068087240602ea9d5c1851286250485f520da74203fc0e881a7274203fc0e892bf0f621ed4b488581007256ac048920d002a005c09d8061087e475c8f5939b1b864eac7958f3326260b342d0855d232a18641318f0328323bb29d5c7b90f6a340c7928f210aba1a0c28e87a71e3e1f34a8653a79b0e16a29d0c1d102323b629cdc497087a56a41fd539184ea3daa98ac5db26294e2679992b889675aa4b5181d1027612cc8f04b9197422b741c58b90a6ff04f49bdc139074d470624c86be896704dc8e0446d8d3212cc23653678e3e0a828afc18b06c21f3a890c39f22bd19f633e867b0eae4482849d3672126416c378905ca6cf417c83186f720c94d467be94191f85421e09e83372376473c960854d210d4d3e2c2817102ea069c0d0808721854cfe9fa90bf22b54cf60c781c0a66f087c10c8f668dc31b849b9445d89b21172421c1bb01b10ab61908843055905b601385ff084e14741f282810cad05760b6815d0ab94cd60b3803b048a58fa996c4e10b892ac65588902a6530e740e581850342512c89fc123227d4c8e3c383772c114c769bf83b2a62f072492952fd86ea0dfc1d852fb8cc6093a95ad2b50bf14be6035820aa5670e9495952e18b5e15b49bf9228a5a70dfc1d952c98a2e1572963c02523ad4afe2c085cea57b04e48b9c119067a45ca95dc09700ad4ade1cf925aa56705145d34153825e0c4c0a952b1a78a1eb2848c5550a924242957c6b70bf14a5685793f289931324a378f8b114d4a461e793b2a51359cc2999199093615dc99347fb8c721fea5b9cb732b8a2a7a410c61507fd1cee28e90f510421cea1a9d2751e820d241a98f08a5035a247a4527586920d3c7855107a20e07a2936cc6709a631e2930c0110012024272bc0e11c61393600880090119390672b8e4d04fa09cc720524981ea0422156c72305591836306803303d1491e30181e8a28f0b8c8a35243842607a2838d0710b9a3d52914c30b14494846185940ca3a315c48e8502f80b6511a0c6c18d0381367e237851b07b640bc6cf520d82ea4dec0b843e782121ff41f351f981ea04128f8d1b52666142a8f1c01d001e02ea8e1c01b001a02ea8dcc61f264d46d62c1857f0a1546ce23484c4a363004c00c80d6a34f116426486ab28c217128c8c4e3016a46062db9175a90a03b28a7c78d23fe118c2a984a1096e4dda8a3c7d9106a535c2ea82aca283060c09a838b036944fe0ce9586a26f17f431684290dee1952897c60111460f8c4328822a2570294133506f89ae27c27dac00901ad150e7da906e885f14e42a1842ea24706443c6919b25b20db287dd26d293e050c0e350ef839643b20a5c5710a86052c21750ed830a5652875c56b0b8d1dbe2b983190edd43666e1857b0236073cad48337258206841fa81752187169c0c391c0a12f12f4260841501a5422e0c281c49f6b422c73582771f69422e13c827b1cc141be7c38e4304fa3ed2825c63d27213f5e34e82628a6b056406d95d48957234c46e8159231a17142e3858b0a6a12aa7c5c5b90b5a4d9a7a8c4eb2ad1) (ReplayFast.packedGroup 6 0x227c32a45d58d464ff49ff93bf008618141398f1d2a0e3b7c7a38f4d0bb23b6c2ea8f35057e3cbc07a8f35006a147430383c50cb23b5ca2e88668cb3108c8698f448bab3d3428e87690baa106c21386591b39175601a86071dae1cec43486ad0baa194646286508cb33d343b480910126017402f917323a63bf410d8b868bb309cc76f8f4d008607bc2ed95071e8e0b2c1628f351e5e176420d84271b3a046404945d98ed209cc78e8eeb1b3a17643568659043653ac77e45d98e46181c1e7868b03b622f441a85d929b218a47a0829d1e953bae3b486070056089477586b307c53bae43488c50d5a1962302d3fd0d463bac3028f07277e3c0c11c942e8c0b1a8c9fe8eeb28661814786924908364ff477582111e0608ec1138d971dee00ac02994629daf00d487a4605a7fa3bac31186051b2e4f7c78146059e223c1c9fe8eeb21d20844924841b0c0a3c5c16882c71dae3c14013814d01ea3c0c1138ef700a65182788d3fd1dd643a411c8f028c0b4ff477590e90c0a3bdc1138f028c0b18149fe8eeb21d20844924841b00a64f1476b8027029a01f43f3889f1e0608f4788876921fd451e07a9146a78b18149fe8eeb21d20844924841b058a3c141718f03047a3c443b4862d278a49f2924d3fd1dd650646cb8f03287a084411382391dee3c1ca378f0d283a012c31183ff0a3614a41638ed71e0a009c0a680f52492451c3fa546f9e064ff4775943d047a3c441138ef72832365c02982391e0e0844015842728c73c243c98f1705a20b1c76b8f05029a03d4a30c07d228e1f82a1ed3fd1dd61a8ca19d3bf285f3b7ca0ecf170f263c22a0ccf0327fa3bac01e86a327be08ec31086231e2e3c349df9261012602ec0a4811908de3b5c3fecd8d006a14743fe540d848a0a6aa05c05d02be0232954c43d2552023aa03c0f529fd4efe9df8e351c5e09cc71e53ff9dd63bd41398eeea5034a049fec27928794fce6cb82711b394f7e01e9544a7b34f6477582771e114f66138826d1ddd4f4632b942f00f94f16a5d8656a7871c5435f53559e2209c47a34f619ec24d547af53bfa77e3c4c1388f48a77f09f413a8f08a5ab4b549d0cf031c6209c478e534f8502196297dc5ed0d814b5696a93a08ffb1ff408652e98836023a96ac04301764b3c30e8d0320fe1a4436052cf9e063c9c1398f1c90ef04b42b983190c9213ac03c8876855f1d3c157442f885e4742935c74f061a49ac5b44a75825e29d295ec3732c114aa693b83faa52b019406b4c29a53e1572196c32d259d309608d857b02ed308605a86b308e5302e22c93be97ff52149e94bf186ea47641d94b9d861a28925a9c43f002e007406b4af19a7e34f41718d2094f30e141c58c3494531cdc954474386c64ba2399c7430e65052e96a80ff029e05443b4814a93bb161c19e8176935b02140bb488fa2ea1712439c079145118de0e492bc867f0cfc5ff888f135a0c1c439833f0c6e1f0a439c1cd03a22bc44398a788c6f26b431b833b16a526b66108a79067e2ffc94a8c25181622cc42f89ad185226be18c91be935b1d4c4479295184a302c45987f310be22ac8d68875067e30840ea8b9d17e229e431b8b5303162ffc4d689af06f246fc4c1837b05421e348cd93b713ba4fdc87d869b202a0ae416392faa52b308453c888f067e2ffc0e68af110e60c643d88c289843223c0e88c2503923084578488fa52a2e745f8888f0ab60e8c99fd1232115223e19f8bff111e309460588b310be4a545ce8bf10316070c60dc37b1305223e94a8b9d17e2062c19f8bff06f204143c6909907461ec453c854f0aaa156c84593771852173c2d480bd0d8a12dc18c84c708ae306c1db888f095d4a5619f8bff15e2015c614934f18430cfc5ff8c0b1166217ca0e8982982722a442984e322a2163231bc33f17fe0de419f8bff173a2fc46098c250c6e29e418a8077076e21648d6814f01fe4a54610856702ae475409681cd15e14a56108833f17fe29e418a82a30a5e0d148014637973a18dc5f84c13867e2ffc60588b310be0ecc1db837b062a29e492d941d15e1302e2d78cc3211e16dc464856d1842304c605923314f12e7619f8bff173a4a5287bc315076d2776397818506f60cfc5ff8319185214bc3a98c21221a302c03c84e91a92277405e864321ee071a94ad295067e2ffc1ba933f039a07246128a7926c716bc2b6931ca67f2bc40c19295067e2ffc1ba933f14f2074461285af280d4cfe0c1833f17fe0dd409681aea52b4a54614933f269f1ec4612533fa52a30a42978c210b660cfc5ff83750ac2170c459885f267e2e761bf8b9ca67f0cfc1d98bfea52b0cfc5ff83750f0e4a5453c8105184a450c397873727854a5619f8bff06324cfc61087372546241442f833f252a2ffa99fc33f17fe0c6402b8af106ea26b44d7812728660dec99f8c2522ca4d1a99fc185024e067ca1985130aea572c361944d092e1e8c9775295a5fa2e7286cc7f110b9265629c8cc291b7212c99147bf8306456219fc7bf06f60d04578833f14f20e5c5f881830f72456461247bf8f7e1ee461247bf8f7e304c1a08af1067e29e42b6817f1986229c06d8b9d2c922fc40c5840703451efe1a08af10f7e0ea42de84db0f6630a21a0c9af135a4ca219fc9ad135e2654609833f184a1efc46d8af0867f0cfc610899518260d0460583db0b7a)))) (q (q (ReplayFast.packedGroup 6 0x135c2d7859b2a76278c4fe83d30f0e528445491511b8627b439b83770f31166e2d788f709ae0d544fe83d307aa248493c8927115601bc03c887f13c619d4228857713da49fc2cd4927924223dc26b835513fa49e445591ad2586166e4cd892112e623ac4b1894286ab23dc1aa89270b36135c3d989210b5e49e445987f31ad225cc06380ef00f22f742c189e297bb0f4c1ea806f00f22f744f14d69924223dc26b927911661fcc4af86cb80ee25cc363c0c701dd03261ce8017003a03222cdc7b106aa1ecc4fa434187320d02288c5612179143e7a092751e61032e0c196828193072c06b908a80631aac06d85af0f0e13542dc8183035a03240658f8b0b36469c28785111ad21b1c365803127d53906a9f8e40930f04e44c349278f66249a4c3c01d002e4ffa493c9270f620d5447b898716a6250a4c3c9f509ae0e2c1ab49278b0e0d5428a83d50f6654ac4cd4661811619dc7bb453b825a14ea1aac7b106aa249c4969225130e54b44d581350cc149ee18483aca44b0d544938b530f6224b24c3c355129a249c082890a86ab23dc1aa89872ac604ac1ea85150b0e54ac1ba800f003e007400b8661126e0df45e9906e930f0d5449388f7121616bc4c394a324f617124c3c1830702229c06d81b1019a244a1aac92711ee2d4c3a983750b5e51d448a814528e60e94912858312522494a3088a71092056419482ff054e0d541bf891286ab1e1c1aa8597130e460aa3ac37d0b5e0dd45a9852f12522f4ca30d4a3279a49ee49284c709aa4fc44984b538272558a50ec14516a5249e4938a1b825a19861c08660924f249c50d87b11299286e2b68cc31166217c8b8837f126928660c1927a92930dfc4c2492792921ec4493856712c626ac4b589e9a3b24dc24e2c3d307ae12724d1d55d12c70e9400e8017028a51824a4c92706161ec497085b3144a215c8a884cb0f5e28aa493c9270f62287caad8375198622cc42f92d31301249e2bc956691ef286c47b87b1143923de50d88f7124e258c4f483d3063251d44a480b3138a07348f689a30e9e572c50c547591ee249c4b189e90632575ca3a52258af21d5cadc4a298f1a28a250dca1b244a51d64e280b38f1a062c05954638ea6466c3d79464a44b23dc493896313d2007400b922512924b844d18145074a518606b9182a44b23dca3a892694332864876cb690e6e23a48a892a291ef23dc0828a1a91ef43b450e83d31b8628644b189e90e6e4aec4a481c924b6258c4f492bb12920e8c8f689c513460dd43c3874f061a23da876c3d31b8628644b189e90a2a0f542c395632a5604ac09c89a312920e1484788a701b651840d94a29832202ca4b1c7b914361ecc50e946312c6565c4b1818b0f72286c3d98a1d28c628a46e2c0ff034128a63d98a1d14321ee450d897d8ad628a24b1c7b3143a51dc4d1874f003e17cc15e947b124e0c4c4be8949039643b450c922512c525f63d9801f0be651dc15e947b124e268c4e2838b03061ee48ac8a1a92c71ecc50e8a190e6e17cc2f0874728ee268c00f82bd28f6249c00785e9002e1b4419a8963041a023403b897d1b8951ee1e985f3066e370c08c86d0a8ef19ac49387b9143627141cc894928eb060ca3a915892fb07cc4be53ff81ae3fb2940d28127fd51d61c6897ca8e71d5ca37c1452b71518e00281cb12915186061897c8db7167c2ae46d9a2ea17022e9c6d90ba61b6a98dc12d2635517622a9192a87b06ecb4a5355808e07ba71dd3551c7547ce2be8a749f6b001c7da4e0f8136383ca2351af825e0c4ca2d91af28ed048609091f2a37b48ac8de5435866e435a0ecc1d90c5e1f22a19c30b197950be8af836e9c1b04bc70642af855e2162a0ec3b5283348748e84e0d80f215c418588f1ad8a055a477c0790c9213ac8e588ef11e23834403842ea5df16a424692ee884304bc3a7923908424b0a9fec0bd111d451608d91d30af607240c29313228947f61cb91fc86e357dc1d0878d032220dc96c82b106e14c8609c8fec8b27159439b94348b2302f41bd908a8a8f16442a38593273946de2b891b69ea303142698405025a4c848e841b5825a030c7a881b4a63715c403c931aa7b707840ef824ea78b187c9ed504b9072412a924c7570ab948c6a9982d49ea3437c7a84c7b8b5a31ea55bc02b156d43fe1cd8302896301e420280c709a603bc91884b0a1eb4cdc6df50d782322642850cfab1d6a0a1c7e14f4d8ada21c609788709e2f13dc9b94c1998320eb276dc0770306428237fc6110dfe1aea0dec1bd0146234684b80d88c0b125c86b45d5a7fa175435193fe8bab3c5c2ea860504e61a8c9df8f431e3a3cd431190e927be084411e82271b3a3d1c77e862d00a623447a28429226e22f446287d90fca07ec1718f2f058a3b6c7a5c14d004e01f2468c043092e02ec468809d03413c5e2ea860504e64ff435193ff1e863c7411c90e89dd718b47754f118c52195445e87d90512228a775c6552976439274bc04522024bba303c1db013201443e243e78a3a181c07a86b307cd1cee1a382bc8d171c7c3e14659843a19622eac6070c0a09cc9fe86a327fe4efc78e80430baa084411c823b047a089c79a8d9d1e8e3bf4015842700a618b432c82871d2e026c05d846f156e218c434886b0fb223143f394d70cae0c4c03e46598c5a109c0158607225e228c35794bc8bb3) (q (ReplayFast.packedGroup 6 0x171445380db267626c4335893311d6262a17bc737143d032e2d381a281930bdc29d80c9030616540658a2b126245641c68988819723dc1dd84d50192025c2b585950a76060c0d483d5003a005c87588a7115222ac06d915110fe035422380cb018a04cc315939d0a6a1d7c74d812b0a8a162c28490c513a61cdc49440cb89aa43ac45380db0195111e99d86a487771654064853b125a06a40e8835511ee007400b84470c86524c06284d90196035440887ef0ed626ac1dd876d8e5e1e623b5c3d30be60f542f0839b0ed601bc2288577130a1d1c1c687991d911dae9e38984888f1654064853b125a111cb248984888f165429d892d0ae603241aa83d30be61784407887f10ea111c3978747254244b4505948912fd111e408888d101e21d443f880d0cb615cc0d488f7003a005c3cc876b0eda150406a80c509b225fc7688ed51aae282c22392bf0b16363c9888a1e8f330f4c39b8b41143d1a9606589148cf71cdc51145958f72074229dc1d106aa0d1c290c5f3003e19ac15e947a895b175474f42f78f6e0742064c0c905ee07441bb84ad0f822532256c78707a6450c397873712850bde0e887b905ed12ae063893485ef23dc064894d12a613542b585af0a421702064c0c903a109362f785e10d75074625588f70cf6165417b824d095a0d5429d81d1143a480c4a389530bde17cc2f089d90e8e1ae44a587372c2d0746256853b0afa0bdc12684ab06aa23dc1e983d5039a07444a9890b09b20c642e6844b089a5aa412582492b9914ee2ca853b12c625322cac4ab11ee165433dc0c52b8d165629d82f7049a12b4255800f003e007400b8595067e24dc4d581cd130e480c48a89a1063257722cac53b05ee093425684ab07a61d3c186859512a628ac0e69203142a572c2da87ab144516561aa84ab095a093417b853b06fa0c343a788f7076a136442c887f235a16543cc86a516d2157c33d4799861a07344c392032a6e07342f785e10f421e8c35c8f371e3e41c43f683448b2b0f4c1ea894d0afa0414485923912be4b0a17bc2f70a7712ac12688f70ad6135c2ca42f7895a1e6428084ab129212b43cc85010a760bdc2bb8a1f095624b4126831906ea16cc1d89209020d0bde255892d049a0c6447b801d002e1d7ca3795b9129a075406a8381018a3a5417b8e988f3314ec4db84ac8a77093425684ab0a761e64a52953b135648bc4c3915712991e6628089ab125a509c3cc47ab8f56041a3ccc5730d4b1d3c1e98b9d10b221fcb5c8b690e5e1a9450f453b849a12ac47b856b0a76135c2e388a922a21e1c1ba85af020e1e6439789388d4b15dc8c7453b973a21748c684d721d514061e9800f07aa005c2be86a50a0214ea4afc06f25e91eae17e8b68849b0d54255824d145a12b43d58933124e289c84788a701b6461c4aa92e112c626c23d5c927144e161451683d70a2a0f54a9c89b110de25540c281390f56496a437c37d143109361aa824d020a24ca126c4ab06aa12b447b8927144e16cc12688f9120a036c42f918712aa073450e9229136109361ba878707a60f5c3cd86a3049a21bc27d849c849b07341269203146250a450b4925929a016450944ad895a12ac1aa895f020a2494506857313b2280cb5787372546251447f81cd23da21fcb5c899e92bf257c255801d002e266ca9b80d7039a1e8c845499b820a003c00b808f06aa5a9447b85f3003a178406a89d90e8e266c4d1895512a6252c03c86490e6e38624d1d18710221fbc26980792275266e2f985e10e8e5a94499890b126224a406295430e6e3b52437ca1710de25524afc7b5095b12ac2568a0b06aa28341ba878707a6450c39787371682280a4a1cb41129524e61e98b41134d12b625688f7099e15a425585958b8e22cc42f937122e20e044d18934895b0d5447b84050956134c4a1893912be21544248159095a165c2ca898506fe4af24afc355145a007400b898501ae0dfc8f7830d135604f4b008fed1299250e2698a2d125a0c6403c898506fe031c07790d9076924e606389848d9714541ea857b2a5519eeab38a1e8a77023422644ab86aa27f433d89f50ad623dc26b84ab12be16bc2e088b30fe614ec36589208a77261c29d467b820a12ac4af892100ee0d544fe831b002e003c046853b0bd217843da81cd23da27e433d83450c9637ba29dc4ab12be0d544fe88f71286031449c89210a7604144fa453b818a24e4490851507aa135c1ab853b071622ac4cd88752a5648642c289e2927315cc18d8eda924f15dcab3459b8e6e27b229dc3d3279a370c4f644ab86aa23dc2cd89f90956041449085bd13fa0f4c00783d5003a005c3c389d913da16cc49386430c92278c2be844b09f6279c02c86ab0a76250caa581cd01fe24e2493c9fd13b227b439b85b30f0e15cc26c83770f32249c48188ff0afa21e443f897f13c5249e2b98799124e23e43a485410e9e036c0ac95b925fe266c0a2894293b315d4ab349278f32454492544ab8b3627e41aa88f709561b3c4b944ab93f227f44fa88f709b212ac4f693cd115a236449389e313b224840458f770c861bea4ecc8f713fa27e426c89f5095627b49e688ab10fe04cc4a1927f12c6266a255c9fd13ea136425589272ace15dc4f149278c922762352c3d307aa1a922cdc59b0f6a27d2352c57d0a021a9229dc17d0a764eaa2cdc35511ee) (ReplayFast.packedGroup 6 0x25ac05e8913210a22ac45991ad0fe63d340778be912b1070e0838985131213b487588ab116622b443f87f311b226241a683d3003a005c05e80d301de0e741cc8185039601bc92d81c312d64f2cafd8912869b00141eb83d5098a42b4362879d12f1041e1a68985131213b41e9810713161b2c37d9085279a244c6e189808df7160c4b983d307aa007400b88b310be1fcc37d80bd01a603bca39806f12d6557c228922d0cee256237dc8a922a2262400290ad0d9225e2365c107131626144c4897709ce22cc42f87f3130a25cc1ba83b306f6557c1c0952d126a244c0a291851a91041e4c2898909da00141e983d707aa43ac45988ad0fe6236408389810d9612fc25e80bd0d8a03bc37d806f0c8619242278976820f26244c284ed12e643ac45491510b56041a365c973130a131c87588b310be0dcc1d983b72abe0c64365891292bb1b144c284ed0b5e26ec4ae495fa6f624d24aec5c513090f9621383e4896f026c25b929492a718c45c8494d8746448a4a4c02b225d102e2b8840a91ef16cc47b41538ae6054a1abc5b506ad251e052943c865b04f419644b3870a12ca288c5ad0a21223600e888c8dff1a3c37f46e188d21b824a1c60b1dad20e61eb88388977167425d40ab81564caa49ccf85000924ce926800492631e34ac249298ade25fa493c12f2c9d0ace19282b2890f1a6c243491589b243ca484c0c72be9241e19289d491f716b47d648f78aca481a46dc4e52d25232606395f8913b0654b14488d80364ec241cca570009139e2b484e69003049cb3b47ed841e01a441c47ab830627443ccc38d11b51dae27191808d4b1fa43f780db115a32ea330cbff1191160640583b50b1e21748c693fa8a77053403e45358b02161c3e14531808a100424d944f272914867c7821d1ec91406379833e899315540e044ab8b5215540e144218aaa16a21abc4cd18150d567278e6d052a387a173cfaf20520a5475d41d1964e1cdc597413396121cdc5874031a132156c8cd4005816607441738133006223dc2dc87b90f6e273c4eb856b0b5e13542e088a7115621fc8d6800506aa2474210899324fe0d5c4e54421806223dc09982e703a21ee43db800506aa24744e789d709aa15ac2d785c1115621fc3b185f30bc210844e58747250e1cdc07f93a5064655ac4ae91331e7e08ec6d44421806223dc09982e703a21ee41aa891d139e04b42d795670aee23ec4df435787a613242108577137d0d563b18520800b1ee400289ce83a300c44dc82e7035204cc47b801d002e03540e889cf09ae0d5c1c3896e83a326e40d48105123a0c647a889bf0a02275c26c80570b9a074425542e7826614d40188531123a15cc17389cf06aa06140e6853b13720c6494689d91326272c3a78dc5280114ee01882e70a621ee44e7453194520d52173c3550a62261c09980310a760b9c48e89bf073251ac4c9462b8e9e04bc44e4595a31e0b44296458b858a0b1c299453b85ce04cc018891d124e272c1cc93d5132514c61aa81330ad600c447b83d307aa28a44dc8535123a0c6429d858b00de16bc2e188ab0b2a1cbc31589cb0aee11442988643138118ae5148031137204cc39b8595826615ac01885af0b8622ac43f96b912c6264a2c5c5af063215ac1e985c3248222ac07f887f235a44b489489cb0a8a2da229dc9b9123a0c644df84cf294222ac8d6887510fe10142b58079081610b40a7891f0a3a052c4e54421a58648e421084271a1514d64c3835489934254483815286ab00c4059893e83a30f4c1eb85ef0bc21aec24e413383a204ca1a6c0b312dd04ce09980310166273a106c0b51d0907463d881d0826708340e883550f5e04ca074c8b30fe603a2099c5bd0a0e005c00e80d511ee135c01885ef0bc21ae425587530f1a0d34766813312a628542d680708267135c264835702660dec40044c98d56251a255c5e10bde1ae44e1893f13ae03143558ecc86ab074410685bd00620f4c00783d5002e1ebc283946306aa26fc2c1844d08962d4c33b808c888f160c22842e7803a005c1ca81cb05cd0f368b789f086a3234ca92434d818a12aa106c20d03a10b9e06b9438841b02cc01888f709ae0d444eb8355137e27c445591ad041a2474173893f069a0322173c56d0b060f4c1ea9473132604bc7a6895d0cee1144037815102ae03fc18594371371083647b803106a20d544df866109ae27c445385830be617a400f801d002e2d4ca9c80d5127e0af44c9820d018a2e3403a8e9305ce3a3a1ddc37b24b50d562de88f709ae106c284803113ae23dc00e801712de035ca3292ca86a300c447b8351137e41bc29789cb0b560d5448e83bb16a624fa1ddc8fb0256558a1aac8b30fe63524063896e86a313f49f8434d8d9e25ba126c1910f1a0e8c95841d1806202cc4ef40c9825a031426b8a732b8100c60e887b701920d542ca8a2d0f0e242447b83d3079a17bc2f08a31049a285c35c834d030600c44998dc3144e14342b084c880631aac2d78787288604b445388a90062554a1a6c0c906aa28c43c38595145a23dc1268a1708b21aac2f085ef0d7217cc0e883470b72007c4aa8399130e0e748d082bd1266153c2b695672cbe289c45491512b4650a41a683512061093647b80c906aa16545168a3109aa16bc0e883d307ae0eec4aa81cb049a128c1ce80af27fa422a1ddc4d50b5e))) (q (ReplayFast.packedGroup 6 0x79c69382a11a4e1c5417c43ab884e25220f3cd2703ce34ac1e18d00855316840d241e79a4e18240f38d391a5a0aa41d587f085530aa468f81e71a72536c666863b03c20c1c28b85150aa2154c2a482f90d1e17e430886190c3634d469d877f1a6211443b4842718d50be636b8d2c843f1c1434786ec83cf16742a886c503ce06a4304821f05f2434c25e80d885f318241548d1f05f234d438d8b9885f315442ce86c5098a33c410f860921a60a8c69986ef0952207210fc6c50552347c2ce8551042208c41198d350c52208437786f50de234cc69b821f098a25620f3c5510b3a1b140f384c5043f167c2a989390f59079e0f38ccd043e257436282a91a3e167c2a987ad077e0be469a871b2a024c145628acf0d9e2b5217cc1e7199a087c4ae862910421bbc15141e792ba1b141548d1f060e079c2cf855300be53a417c87ac92bb0aa468f82331a6a0844118862910421bbc37a86f11a6634dc4accd010aa215242e685070a1212542284821999a00a4923881f113e180c69685130ca619543b4841b0852109c69d8d331a624e1424a86d685f30be416994911a0120761108d2d17021c5436b4609879234022e8c42716ed0aa615485130ba2183c30486031a6234dc69a84012952208466f45d1855220742e84939817e34022e8c21312721744698803719e2441c69c87a905512066124829a8ba3174440c4821999a037c678881d9a0202fc69345d1903e227c40e87e50426144c022895d1a66256469a94a91042333420d802900a614ec2e8495d808a144c30284971a6a5a141fd862d1a76106c3b4865692b3144c2008d37008a18b437b86550ca6106c3b493591a7517462e88cf6927324e428989588553144c15489598c1e18246988d370802206666f82771a590aa61548823103224e69218033005e33dc66f85d1833a3402154cd2f05ca084c28982a9106a205c49c927d03f634d42e89243006e00a469894a9199924e610985130002014c9219247199a183c69a94a91a610aa66968d2f05ca154c183855503e20c0c10985a10b3e145c28c836d057a34a41a482a90556000c9d949138072145428c809b183d1fc63d48d2e8ed71b5c68e82731a2d1b5e13c826b1a6d1b2e67d814d19a512e667c814d199d11e62a485a888db18bca6883bd91421b5a14ed1470fc105960b2829d1ca609cc730429d84fa09d47e141659cd63f341389010817f210c05f895d03760ef40b281d509ea172c3d4897682cb210c05f895d03760ef49b3858512e60a744bb40bf8f4611b405f85bd03760ef442181d502ca1d4c2c3847909721b2c2a887a90f5e52c2365c55d0b52019ca4a44b98aaa4dfc0c5920c88f3167488a41bd88f6359a0b2c1bb2bda11b41de80bf0b7a075493b8843017a1e9c3d487a312721c7c0de859d0b4a11ac25c80d300c615742af8165034a02bc23c85bd012e171c3b5895888f31dac48941bd897a06f44b1446d90860ef415087a30f52118c38f81bd17d502fe0dd83bd017e0e9c0c5846d03aa57b408c81ab06c202ea236c8430f46258c3d481bb0b9a12f42ce86ca817f0e8405f41d188f235aa05fc0bf0f4606ecaf68843077a144c93b81d52cae065c3658980817f06ec1de923d12ba25ac3f881d10b6a02fa0e8c1d50e5e11b43d781d1131111b615187c30a6a0cbc3bf40bf86f606ec1de896b0fe202fc4bf937b0d5626243d781b197be316cb008c84817f06ecaf683fb077a11b40dd83bd0f461ea491e895d10860dec05e81d50fe204f44bf937b0362262403787af0b0e0ccc05f877f23e205dc16481970602258c03291db097925fe57e9245161506c69bd81b10f5e26223f8cbcd12fe31c20d8c98b036216640c1879518b630f448184dd0fe203ba4c5c80d102245443f7879501de1e1c2728c5a931331745f08b2f2c02321a4c3d0df278d261627484ed192107469bd81d09303144c2d445c7a2ea171a4bfcb1f2c02311a2b1c56323b925e66338c6b012e2c0a4bbd37322aa11acb4a49738b0a022c8aa496f89ca13b4647496b877a11b24b1c551097216a24afd6cf178d257638d893892b32c442748b1e8d971b2c23580d292730ef415046cb80c6019c2e586ca926b17342854913992632c427485ab111d1b2e3d3855c86c3004400d801d013643c21afc36106bd139e7138e6488ff06449d64107820e11fc3db897288ff0f5400283d7020e1b9c26280bd09ce13dc4bb84f312f21b2c4c5847f130a15ac26385af0b8222a432d834d130222cc3f988ab235a21d443f83d327a6256449a8dc31226052c18c891f225124d6083800509ce13dc4bb84f312f21b2c4c5847f130a15ac26385af0b8222a432d834d130224d40378079122604e44304935800a041c1eb83d50df7007400b80d32d3d1b2e3d7810689cf24e4083447f8f6a041a1a6c73708fd041e2f785e1020e0d344bc83998d7624ca1a6c10707320d344c581cd12bd0e660838989000a0d344c589d92b2226049a08976869b1ec408341c3884e3842083c107069a26244c281c312ee139c45688d911661fcc2768399017a0e7492d8d4912250e664c4800507ae0f5429f84c4869b26241ea800507ae005c00e80d312ba13120e1c1071312007400b81c313160d341cc80d2869b26144c48005215a25e42db88ad11b20d321ccc583130a13b41e983d5073a0e640e5908b24b6) (q (ReplayFast.packedGroup 6 0x486c2e14aa98c2e18843bf4a11898a0012507c4fd2d791d963a987ac833f329c656819f163a1d9463787b31962025c0cf8b1d0eca31bc5078c451452067c58e8a0f188a55fc5e5838f181d283e0cf8b1d0eca31bc50787b31961283e6538cad033e2c749a388a701b6283c55496491795283e0cf8b1d0eca31bc6538cad268e229c06d933b0cd6303a0cfc19f18de28445079328833f067c1d18c8d24b62aa2646c3a3191a46840e5855b267d32369f48c6f191a32c418c874f025e0e8c9fb82a713aa2f2a646cca7195a15b41d187b318de330c459885f27ee0ac46468c0e994f1ee46378ca7163a347c0cfcc4506ea067a653cd0b0f7231ba646d4331795067e3b28b1d030a2f2c68b8c4506fe32bc6568105039a2aa48f687b1181e32c4185812f173a507442c885b191a46b43f7857d2b22054c2e78ca701fe131c06391c7033d32be5e58d17188a0dfc1d9885d231a16bc9a393fb19621ebc6574d178eca2c7468f8d171959347e1d1878d030a07345d3803121161554ab64d178eca2c741d1925b155215b466188b310be0ecc1c193e88ecb342c6568bcb070e1d946228d1727d1342e3d88cb11a3e342c5544d1f9a2e47ac6074d179a2e2aa418581351a3d345e0828cad1a2e32c43d78caf09da27c445380db27822f2a68fd5e71795345e92b8bca9a170c64b678bca9a1346344f94d019a0234247cb827d1c95342613c827b1cf534067448fa104ee418267bc2171b7933c6a85854292cb3f5c3e7496183be0784a34844f1b5e2584274896499bf38a477482751dc533367e48f8304d6403265dc3352a1d307e1358fc69817152c2a6864097ff402c73282711f8d2fa67768bdd84d63c0a5ccc3d507ae12f40024b91a6a22e447c382731ed52e469a882792b7d2e361209506970f12f496c93bd097d158e2d8856296ef400c7e0826b1ef52dce7d5826b1f49202609688089693027ca884af38baa3cea567c4dd07b611ca562c5d51e2529ee130958101520702539c463295d280e5018a7304f64e42539ce4304de394a52bc757060529562ed92dc94530e5c5148f5314aa295c3db93e494af0e5c7858b491c6e09c47a04a55872e3bc452a8f0b04d63d0252ac3971de228a47a995151c6e09dc7a04a29872e17543c68f4104fa38dc04f8d08943f062c1b6432d87360cb250ec4ed279e42124c4c4ed22ea4212104c20905f5143e8a695f70562082631d820888330b4cacf81a10026327a104c20904161d7c20c43538a1e0d4c4c4834b1e09265e09d899694330ae43964a15a4b62962074c0e92799280e7c38fcd04da39aa4eac3832bc1249e8d6892701fe054a4a9d26715e60df458046dd8de63c9a0cac265277a098c0ca85a88c6318c44a986dd07120e3c57a46dd8dba2ba24e9c9a721c6274a44ec263113a09924e9c315061229ea4d6c4d316fd0ce619c89ac93971d242a092989383060c1c088ed076110b62b88875235a4c2c216447f874611fa4dbc0a501ad26c66cc80e31d21269e4d38a4d21c629524d3c9a7168e0c4c5b849a78616438c5aa49a38e161eb24cdc61d27be125456b90e9047a114a30ac26d04e2346a219c6150866157433c857907fd264e15d872c837f018c0df498ba82250542b08567158126261a98f2e92ff1bc43cd497784020c0a4b9c13d20960c1237dc3d50df600124b5d0b90f29258e31e87ec92bb28dc1bf8a328303060435f41d1843a403a0dec1d1037a35ba4acc33d0efd252628b85130e8d0bce28b851906b20bcc15e49398a2e144ca71481d903a35d2410ccfd1af614746b5481d9af61da46ac47f18f2635da382c59d0a264cc456b843b0941195e0f185170a2a1a5430e85f88ba3211c41244778d1e4ae21fcc5130aa21524a5a83f9007e114a0e8c47703a114ee11594ea853b1e4c669416d82da349a0bcc5550a9205dc0ce817883cf144c2a8854908a2114c24b933082db079c68b85a102da0b4414e83e79dbe069214ec705199a079c68b816d05a233dc0138211044e08e411e8d1f1a5634d4029862d053a34c4213853b0fc21f640fd82e3058e34a214ec05303ce345c1688cf7004e144c56b841b058e14ec14e8d2882db1c140f38d170a2615442a48d3b02da0f9c1088227047208f468f8d2b1a6a17fc3b485d126622b5c2298495092e34b469b827d19bd174669a862d199a014c0f38d171a62109c32b88bd0fb207ec17182c51a510f9e0f38d17008e34ec66685510aa6152487482cb03de34c469586171a6a1dfc2288769044a17420b6c1e71a2e16840b68d2b04720f9c69a950703490f9e67b81e71a2e05b4695823921d234c428e8705199a009c2a885550a92190c21384510fe205240b983c3103a337ca878d37057e0f9c694481d8a26167405780b5191a127c251871705491fc62a885490e0a190c2288ccd0a262dca0b6c705199a33dc01381e71a2e144c2aa8549060e05340bb87f10422089c11e8d1f1a6a014c31685ff0ed205b46988ad708364f423f8c705199a05340f38d170a2643a4698851d149e08641128d1f273234d2382c1e71a2e1fc416887048fe333dc3f88d2b03ce345c11d85130aa615249ef94fb21d2176c3108d351a6234ec3bf851d0ed22e1c10d94eb1a3d1fc60f38d17059a1c1669d93df0c3a34dc3c98d2c8daf180c10b862d0ca918266c684df12850be620d809283cf) (ReplayFast.packedGroup 6 0x22146104f398542377a4bbca4500ae2b0a357c7a31d2d083627286af04191e161f7897689ff13fc499870117311d36a93925906ad1d2e8a8938a8d6316d40cf4103863246fc42c91ad10fe215c8a8865b0ae61cdc2d9928b16d23b3c48f87971e72147c081874d0e961e148e886b12521463e0728e1e80f701ec5465171914a269a784cf0914713b3e2d996ca85770aec07e4e878baa3692712ce871c4a03947674e8781c6037c743431d8ba20c726facdf522e1462e8c181d4a30f18743604ea78932142a136ceb104da3a9a6e5cdcb1b090f9601583e4a30b13342718c78a3032a541898bfca2e3416c6fb842720a5372e6e5826d1b6539868b88e60831b02d4730413f827e063269ac3d507ae34d28b8ceb501c240328abd157034d45be6ec8e6101ca40320bbc55502ed18560b6861519cd45969ec8e34821f02dc0879352a2af06940c281d4a2a708b430b86398c7254028a6d4f11a2d438e0b493dc8cfb438c6ec46398c725394035867c91430a5434388a0a1c7438c8065147884e4d3c55b51379fc2526473c51358836142a704c05d1c1144ce6ce8e3521eb03947a245798af2160c56b467d80d219f281fc58301253ece6e58dfb04ea3612365c6cb1aa93e367ec904104de3e324b7c4eb12dd3e5e7cb90f51f653e5e7cb8215266e3e327cbcdb3042637a27b3c1a5111a16840bd42179ece085c81f82131f2d3f9e05f92809f373e6c1378fe6a0ab0194a234df5a26641542148df4a267108c2128df89fc73f8c830512f9b6637ec1378dca842f085c7b350ffa1fe4172895cfdd1f2609bc82842178436085c7c651299d86388413d8ea69cef09ec73b50f3a1e63ef27f1cf9704de3f8a891c0bf03414456753826f1d61025604a94469ecf3eec7b382211f653e5682e8f9504f639e287fcfe104de3e52879cf6704de3e9a875c1990d32361a747ce8f1cc1438e0718eb4a1bf05ac0ad855c82c7058c0ea50d9a53e10fa862d29f038d361e6c38fcc8cff18cc30b867ea17b093c31d938ea17306749b550a786ca1cac15e4cfb807a53ca470c8fd0601228631788a081ab035467d88e0a13b154c7e6507190024cc20dfc0a5037d40c6343846c99f7018c06a4a4d837607524a3cd651aba147467d46d796ca2932282c41b0a090f8e82889471e910a06307803707c60a0436b4fed88360ff21dec62f077a53727e6c1990b513ebe0f190c92cf13eb60a691f89f4b1e340ca4b8184920a7a5bfcb8109da2dfa7c7c4291c853e2e45e88bf0fb221940fc800107c51fee11b87fa9293228ca5d89489f0f01944db4f85a8fa51b24c2c4e313093dee2ed820a9eef027c0bd4f6b8de2534a7b2c0a502f53d0630e93de9e7f186c9934f3785ca49f254dca9b14753cc601c81a4979b2f3402c8be09e2301dc7884f2f807258fa54dca9b15493c7e78f80c329d93c7e58380c715b93c4e097830b28320ec2749c3851d252de65bc8b8a9823304402c8c269e2301e45ba4f09951e016454c4f058e6e5812778c381214d3b8e0618ba49db71aac5824d93916e364a76bcaab148601645604ed58bbe17b435d4ed198621cdc61b4ecd8baa3d22697cf491a5e3bba764c6ad0d6632ca448c8911a653aae2ef92fa9d331ab43598aac9d2b1ab43598c729b8b0a147e14b6580f201dc5b2497789ee37148ef47618ec225da749c12f06320abc1d847718e9e0c343b84e8f9bb2037c75a4e4f831e071a450c1f911421b525c1c37d07062eaa43ec769201d20a6186887c8fbb1d3c18687dc83b3076441449eb97060eda376ca551e661bb2392c31713d61c923edcc0f09391dbe1d887db0edd198627486609c972e64abc49d38752274a1b0c00906c10f9630083e494331d7c87f4949843a44da3c7c78f143124e630c894888ef1c0423b46138c2624e2446c0111119181602286048dc313dc370456f8dc61b7c37380050bf1052e2b7814a9b3f106c6cf492989d624a22c9c5b30b25390e10e8f109c5300fc9cd462b8ae618aa713c219228d3866269931a95b32b647484e118ec23712706d0f908a537162ab875b25d911b6254829508d936f618b83b69b5f1d148c54da98ec255ea508c3d507ae28426c7c435012136360a381ff060135de03b8d9a8b030c2c1c285809adf46c484e415780ee0c540ab4d6986fe49126b3d1650b6d355e86492b49a771d5c194877e9a73144c44887c69a6f487c90d4d35897e0012401c6ab100534ce22a86ba9a631614a294d2f84f638d2696c5a1038d34ae1c183b29a530a54755463d8aba18f497c4b9fa5261bf253dca7b1e110ce65cf8bf307062eba08ec11d0671349e3af878d0742268a119c24704664b425cfc37f06fa2e7a68fc78b2255345e75a919d1f85342e24685a88df70f5c37d4cbda2a6330a268d2f118b64bc461e92f109a2313a265c4cb241245c2401c4e10df11766908921d19790bc61858803242107d62b98319070604bc3a78e0d076a27543ee885510b220fc43f91ad05e2570c908887103ea17fca0385d9107932c61868cbc895f1b3c26c80c70df212bc07686a324bd192e32592270a8a570a2a0c54126310bfe3ad82fe995f58c42834cad8b4616941b54ca789d603ba646c6f5201d2cf62768b3c97a72f4c9fd4c6f8b46127a622d3c122de245a607c6b5255d2f2e89a96b8963b0e0c0f98309245a215442e883f231a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a32424c00507aa1ab43598a2b234a284a33dc5150cf628c2059c5ef0bc21edc35d8515000a27d44e280b3098e13bc42486ad1462288c4eb93cd0f0e0ddc8e588a8909316bc28a88491462288c4eb867b279a1e1c4b548498a2a34d4513884913bd34d62d7856b0b8222a48a884092b4226fa4fac7b7003a003c05d85ef0bc21aec69a89f49c0b1da48154d358f6e17bc2f086bb003a003c05d83c904ca4efa5a9c51507a6289c50b80b51d0528465c883c925010c8e19182bc93f706140e681a2924b14544928a2c93f32e643858dde8a2b1ebc28a49cf800a0f548d249b98846381228ac5ef0bc21aec3d985150b8e131c4dc82a113f6555cae749b98a2a27ec3d985c7236a003c2f089f903de0f4c2f7801d0a1619dc999954713e9171e69a8b9905424b640b24515800a478c4e284ef126614bc3d9851524ca02cc4dc83791d9914568f189c5098e24cc05783d307ae17bc28a801d01623f341328b530f6607541eb851507aa4edc15089cf0f42284405e81b92162157c2e349f98bde00741328e4093eb09940b249cf9456273c356966e937327d44fc919d0d7a26e25a9cb530df6005c00e80d30bd254b410781070bde178413286bb0f6602cc15083a70c6242847e2cfc504e6405a64fd353034217cc64f86d0a597370c08d851303161e3474b81a4979715ac5e593468357064c08c888d26be06aa95fc74115520b7295ec78d031650bc9fb52b5a372069a457c8af1985430e093857b1b860cdc96081cf286a51341e9817521865652915c1ed245548d620381a4a05323fc1c94121827601fc0905023aab203c24e0c5af06ea27023c7c33b0f1d2e7e3978793173d3bd603c90ab09d248d2361c6c3024e572c0d3849726d53aa60e6864d874600c2267c85510ba05648c694c0880b10142678569025a1934a504441886a11042ae4ea39d46407c81286f3204d3a8e75186f70dea40a2751d023204138f61398ea29c47388c70d827d1d51388e13c82771c4538ae715827904ee38f2715ce2b04fa3bd294aceed04f23c9a93ec2711f89047e2bd811ea4eb02948b2d3bd219a16a2678c2c724e932866788b90930b4f64a4191648b7f1ab42df411f823e58f24b7d27d158523ae4c2896e8903120452448399072041c4eb84c711d525be4b78ca109be32ca913c0c309da1a9494a431b8636247c9134987930e4f0284fd09f236d483e4e789cd01a2313a60ecc1d22b514de2b191dd26ad0c3e18788710a6e159c9078bdaa55f138c2748c02924f0e3c49393c09b27364c13352a98dee403a656ccad24de0d9a94cc0832cc5249e493880ea52b13b40774837906e4b425bccb7915fa2de45d5838f17dd20deafb917f106d0f361e689d0a52713ac9e952918b5a16ac0cf4c1d82364fd460e52879516025c51b526798ba2bf402c8c46983b307485f4b9b89c6499a5bccb7915de0e345cd4b7987165962569cb7915a549f626d8aaca4eb0b148cc526f893a545424f526789da2c8236dc6db0f59499600e951ca4bf00f401d82dc90c315ec430811d28fd49662ab919aa4571d0416e46a989d21aa22efcad70a520b5216cc1e524550486090817124b2004cacf94f90bbe0b6292cc1750b0a0244005803d2b3d408e3789022a4ab07942f181df0bea1d1c16a524d916e16a2925c0771439453628991fe85ff453485042b5856a0bfa8eec72f01fe0b72018c03123ba4eda8c0d42723013e3e37a8f8ea48700fc9544969862625a2452c31511493dae2fe8f6aa483051ca044cfb845633ea79fc49b1e7d10668ea8418855f04bc1574961898e25827b1c0b70d7d2dce5b98f629337266c998478f8f1e198c3bf5235885a22aa917d48524693d4e2ea8f52a45b1cdc418522989ae31b2727d5811c9e0982912c52f1515487e2b6830b242e330a90ec79917bd486e2b085ab2639132e2d784caa4333b9c80e851d205546762b094e0a283036474d50c78a3a3c827d6c72f106132f60f193ed218d20b62d586ad105a423a558c5af197920c62d788308a1f0e8428749bb93764f32424c5610d7920c6558944890570e9492d47cd810a01322cbc37d061a0ec2141c25b0d6602d4141882b1062212444293230b2e1f32609cc130b6d3d4627484e318c124a646a934690970e2c0c180c310964c8a3ccc1830f3259220a5c4eb00f221fc43a91ad029624a25b2d26f08111b5e9cf8bb080f71b5c5b2807a9097212c8a04483a4b2120a70cc0271f5923be8ce89028e971d2c8df488b8eae04f419983008ecf580452e45718d9e2ec217ec7370b662da417e94488a8301e42b883190a8112c636784b08b731eac5334547880a134c2dc8573025a03147a88e1911161d9c2a3454189d60edc47786490a822162908d30725bd483603090ce8d6316cc35852078d5a1acc5905107806e441a7b4c4fb1ed14346ae5805d260d1d2e3a5885680bb017403090d0a3e315cc18c839321da240c2a293a8a277136489d51ef9e561da479251eb952e0c4c19f48a5829222941878c009e0b3c1476748918a2622428e5d1511d9d0556275864900f205548e551dda5b250e28d4c74f16d144c653a8859173925a63a792648b1f22648988968835f1ab44c181af0b1e46a26bbc3151aed476e1999254a34f1cdc0cf4593861a164a8d0ca8b00ae28da265c37d0995322e2ea8c8a9e7313ac03c8f38a33b) (ReplayFast.packedGroup 6 0x457c06c8d16964b1afc76482a1202106c66428bdf18b60dfc1b981b1165a061412d82a1201235047e187a30f9d0d0eb168120866f04143e1410f8172043a090c343161a473c9608039066e046486181cf12a24d843d996150242327a58ec25b27923f7220ec373076d0d0e082834303922cb420e88b310be0de40828b2d15ca2c7457f8d2b15a9107683790ab211e27c45928b19165210745cd4b1d86fe0dd41d985af10ae21748a8918d2892423cb064ad5aafe0cfa1a1c3a90a6a46ec6558105165a16bc1d487c3067e04645728b1d15aa0d0c0b8806f01162c6427494a111661fcc8114cab8752041431b87c299534cf401047518ea21dfa614c16d1a8209ac68c4c1d889e13f43e14bdd86ee3172515ca2b1c623c74776826917b90c8e0c581870645303e020819b23ed2e6672e82711f7d2d4e9438a86964f36041388dc6955354a45798ac51d9a17547a98f5f1ec20d2c5b1822504363a1c77f94f5210e560a518d0410ed241824a2ca312049139ead7921904fa139a43ec945155209cc80a887d20052aa67e88fc10ed23f2a518c2731f9528b672680ba89b7136c6634a2ba52a3c7250bc69b0bf106ae47e8302800b00140d54a13800a3072068c00501a121860028860941b001465e478f800a1e3a505c0051ed11e160028784821f00140874461800a11824fec0051f5d238600288e093f3001461449f5800a43624f6c0052189279e0028d5693c7001470847db800a1f6a4efc005181d1d46002875093b3001494f49a5800a269222dc00508b5275e002913e939f00147374669800a19a247ec00511f91a5e0028696920f00144834663800a198a159c0050565271600293b8938700149a949bf800a4e5a4d5c00522f9268600291aa933f00148ca4995800a467a4c7c00521e125b600290be92d700148644955800a432a2fcc0050bf10086002802092970b141b34945a04a3814803493f8bc648ea49bcaa926a924ce4998fa104d63fd2499c27904e63dd22f9c5f31f2924b61ac82d48be717cc13c827d1c912496812900f04fa39a2490c2731f8d247659380591989245e8738e40921700142aa80631c2643540104849800a157461481b92175082617d8201041120e63a987c28f83161c3bf476d8aa6441233dc0b7017219ea37dcd4324ba33e233dc005253e423233cce3f1c5e0a3471b45f7844e54122f9cf9f04ee3a122f7ce2b1a5d17a6019810c8bc31acc3568c488b8f17842e384cd09ae32ca2f0c4d909ca13b465445c7997e138c655459b8baa3d6a29ec38312d914e62d781af0a724c7228ac93d2576276a27fd217122d0f5e4c783d58ebe07840f283a5028a0c121e9c78d28e10e6638b8e4082970674059410788f2173a059c1e32be1007e002820f0022019486c401d839a50c200bc85510ba036c8c689950365003e00281e327d900161ea814b073202cc1e9800f0bde17cc2fb801d0bc2005c6e1956713b215dc04783d72a6e041c002892d14261db450584df00f227e496b89ab0ade1e341d282670e3e376a002c3d7016654dcab3855f07a6370c00f80050f1a2d0448e872f09f30dd44184005803e0e641ea83d7020e02cc9a388b30fe6217c0c295670aee153c18c92fd07320c6408386ef000a07d41da837b038e02f46a489bf01d6267a00fc0b32ace15dc1e98dc30296007c1cc89e713c6248426f90ab115222ac43a91ad0a7a4f9a1ebc6fb07ab02cc4ec801f13ad052e059851513b2007c00283d5234a1f0a00fc01f016614541e9800f0bde17a42f080171b86559c4ec84f9109224b42bb89251416273c04786bb0cf2524c03c8e16803f0e6405983d31b8613e400f890b012e15ac5a095970e5e0bdc48e401f8166559c27c83d7115621fc1cc856b07a6003c00f801d002e2d04397909505ee052c49b913d127d052e1cc80b309f20f5c45584ff0b5e003c00e80972b2e58ac05d814b139e20e227fc0b32ace15dc1cc856b07a6251404b8b412b2e1cbc17b89be89f343bc05943d7a68e0e6628a80b307a60f5cab389d90abe28b42d78b410e5e0e644fe8cc3115245448bc89df03161e344c0439987a602cc5a0872f024e14544ec8a2d2ace157c007801d21de255417b89df2606565c01280ba85ef0ddc41840b381661784002800f07ae17bc1ea801d07321b0417b84f9170e2e6438580bb02c90bde17b83a90732555c2f085ef0d8202cc8f185c7098e0de49b74399816617bc2f089330f6a1aea17bc2f7073202cc2f785e10d7624cc4e1867b0a2a00148f184ff16a6083427a8a0c89ff02cc2de873700b227ec4a543998f6e0bdc28a859b13f90bde05982f7073213fc05987c113cd0e6605985e10bde0e6417b80b30f72279a17bc46f05ee17842f786b90be614543a3800f003a555c13290671ff209c405d8e8c85ef1ed4059c515000a0f5c05982f7138a26844fe89ed13ce1cdc28889e3119a25aa4ebc5150f85270e28a91a7142d26864b589f5138a0bdc4eb819f0e6e15ac0028cc3179622a44d09151072603ac4e14a2783925522511cf85100527d64e28515142e275e60982f6938b00141ea91a512d7145405987c285ef145405987c3139e25aa059c0b31092145451682f70be617843a380050bde17a44eb89cf0d762714277907c93af02cc4b5c8490a2a28b417b85f30bc21d1c00785ef003a284c05d86c1016a)) (q (ReplayFast.packedGroup 6 0x3c2a142cf011e2a3d5414283aa809f3704348869307a2187423781df0932010c24d8e33089e287c6868d33181e3d8c4b688d1212e013c77685cf10d61f9c6d18e9d01c63d623f3c7e71b2236846d38035072921ae7868f431e9e3d5c1a584d08fcf109c0158ab710d61f9c03e8edd1712038c7504d0d9a1e332c6888d0d1a2a2e2637a8b889c67077c33545d19e6a3c1c1388e3285231afc14f8227047608f410883df077e0f241e28291065b322c16883a90baa3cec7a98e871dfe2b147af8f6105ca014c3168285063e17440fe429187920f7c1df8f37053e0f247988f75263e089c1ef83bf078a175479d8ecd1ea63a7c77f8ac506960b941488a59065a2e3a7bac3df07924efa7b9c77328ae54621efc3df079258e47b843df877e0f241ef8f718346515cb4043dfaa160f7c0c582c503413bce7878f4504d63bca7b6c1192d993da6704808c9e73356410d8d249e6f252c8ea4f31808e010c0d34f139de63d6c13c8f449a2f15542a885191a2d3bb62a5854f00d93ace0c592e29b5336a48954e3d9d66445413c8e3c9b7343fc6dc827304f23dca6dccff304d63e7a6d6cdad04e636e271ece3d1d653a1674282711fe5386e0d381a3007625b2136c26d1c353a660878e989d6f18749aa4eab9fee41941358fa29d173a2c83282771f4534766b08ced04ee347270ec9d70039386e70e8e1b04d6388274cc96d03453a4e4998fe29d1b3aacb2843998732506a741c695230d39be9de8fd722120982711ce232251002e00c800b017537166e290089b5336a4139826b1f3936a67b882791fd5365e01c804102e132ce6cb826b1b29308e47e923f00412b3e8ec83b4934b0df4789498d80b632ca08ac11501a11fae61192a7159d1fa63f4898d0fd51e160d081a3008259723add34722c632c2370c6e10a2615dc8ef8da90eb61e144d2866c999316b499641d983b207f23a8c1e119910e5637a839485b30b643a84937859624da714ce292a9139761318b90948b038c5224e5784363cda5efc1e117bd285e0f18a169c930cec9154235846a438a71fc043093602ea715d20b1d251dbe18c876e835f0de40d74c5b85b248c2372c6e518b51d0e05587429c27178c0ef85f10d822e42708d601178d38160c281cd2b29269e5d080c7185d22968b889d3114a269a6abc16d1a8209cc6a54d3586960d3c7fe48a5914a2a62697d41b0e2a390268dc141004102b605b80ac947f28fc8f38a329a2f01b40104d09894222dc7204cc9a3622f7a663cdf104e63722662cf8d198a3db413c8fda998b09ac1398f90965b34643b5cd4104f2352a137c76b02da35841378d1a93fb27f474b47f18b3e167459687f11abd32fe02d800e997b3c8c72b8e90936326c47914a29a77a439c84b40238cf628a40114b87a77a05ec2a88b86945329146c4467b8cf628a2659d2e51e62023a655c1230226008264fc2b1068932160898123001d316e209865f2611306605294052b012f7e04d806500412e260158394965b35d42d44b1d999e16a256acd470b5105de2a48176942f18cc50b49eb8e5e576c3cb86f713d52b0e1bc90f6957f0ac419382d2957730dc619809715e91f063ab87c0955b3d1471c82771de52a8e20d814908c613c479c8a972422023a54bc05b2419205689d87e901b6056440a4a89807623f2533c701260929160708d808cf7038c33d4a29a31e3ada4bbc75f060905760ae81d492df24740cf483988aa186c360445d90724dda1a8c45d09b20d42497c0fd00412176684885c824b049428989a1124f27d403389f890970e8c3d1924c8faf17f4316821d0ca919ee75b80df1ccd14ae7e2900887a3187470a43ad916a42ea1cec6410bf10e5630084230c520f421a0d14b0fad00c61ca8341148a0e7401883a314ce2a2412d83ad13f6542c1508fc2875b0e741a08a4500620e8c5448a9706f60eb40d84031873a0d045228031039a14ac54493b70f1a1f0c3a9894d2336480434d8555032914ae1a08a45039a06c454b83ad06fe299a1d6cc13155a16bc1ca9245263a1cbc2b08569157614ac5514031873a2a5c1ca8341148a24bc8f680310cd60cfc54486bf1d320df4828439d8682291449783a90f720e740e583ad0cd7061433d81a2872b0d04522837706f22a241ca8a96875b1ecc4b74341868206c43dc834103622a5c53383ad06ea2a24abf833f24ae1ec456143ad94ce030c54b8387075a212c561830d2c0219aa1d6c3ad183221540c180db15124fbc56a484b86821ec40d8421984323eaa335cad51511005e1c380c3002e0eca2dcc2a11a050d061a0866b0b722a22335c7b315864d1c04b88a92b2e475432d933915750d062de81a9152e07544bb852f1576423c45380db13662a24abf9618861f07940ef8119067a0b4a141c377050506c60d8830f068219ac5968abf067e47f490e8c5a8cd706c4187866b067d0c3e0d88bdf061e2cb4425839518b6542c1bb838916390e560e583950061212e0d8830f28962cb2187cc85157e04bc5ef81b11096030c1c78c5b0366203c8d68841145256f41878b89066a249c3d98cc8945328a45ef81b11096316c0ce818b072e48d2514cbdf071e06c44258a2918b532160d88bdf039e4624596884b23ae316a5cdc23b053d2c9630c85f8836332141bc81b103162f7cabf878d067e0e0c59282a1201235041d187a923fe) (q (ReplayFast.packedGroup 6 0x15442a9804f12862bcc4cd8aa895e7000c02789430096144c99881df0a32152437d8497013e008494c85011a9e35043c98d4a95e333bc13e8d7a95534f944ef8a418e021902516c51300064cc42a88549044e08b411581e708a6125437d450180060b34874899b058e08f42808d4a9337154428985490006266c87489430cca195a4a1c51302da355c2008aa88f0b4a640104501800643a4351804b0a264cc431181df0a2e14642a985491aae1e146708497013e35140108d8d253219d41168a1715e214046a6429d853a336240ec19d1a0d12e63c98d6c87cf154c2a4877f1aba35946aa8d5f19ce348c23d876904362df2001c003058a0b4416585510a9212e44ac84511e8212e42a4855100060b2c16882c512b2114411d85530efe29044a183e704fa09d46ae8d651aaa357c0b6847b0ed21f445be821b1a450f9e00182cb05a20b1425c895907ce358440e88670fa205b24acc61718b5207600182cb1ab20b146a98d2505c6154c2aa830105a215442a484510efe20746ba823b1e722d524a1c00305a20f9c6778ce70f2633b225cc3e7000612e475b86fb8f0a338225cc5530a9212e42a8844b08a20f9c554816d148207b41158ce10f0a1bec32b47859a8209f46a544b987ce2aa40b68003058a0b4416580471482145c2a885530a9253ec30b8a17089a07bc8868675155205b42d08785097217343e144b98b421e142ce81d3195e0f0460c43e794820f9c25c96391aad1c0e11695068973000c0238a410aa21524a9884510476046451643e7800615442a48eb707ce08f47a0845087cf000c520819d2c724b52001ca410b42167c2a885530aaa15240018621058e0b34381845121820f9c1548af32a6254140b6836f1aae34fc69e822d0cee10cc25c834f06022a2c4148a7c90cf09cc1388cec87cf000c38185490aa211442d08d41047a0f9a381c003058e219c7a08d3d1a820b343108a4103be16842a885530aaa1524a7c94fb0456112c690830115e21c0c6a686410cae25540b6834f05122e3a433c0030c424f7c6a08d4b1aae09f45798ce08df71c0c32045db8b420682001c5db0006353a2edc2a9008629042d085510a9254c4228844b047628b40d0916912b2176c345400385522bcc520841b0df633e46a18943006a218c43387d90ff233e40b680431aae4c7ca878cf304220434085800301ea34f415f8d3f097253ec1158d471a4218b414381f895e72904b1c49598aa615244ac4abd99ce1e4c6774a418b422af40d28abd148213bc0ef85a10b3e145c2a9804309322bcca7d86172a0e08b411e8d57013e285c0d08d1710861eb2579ca410932010c27e81df0a3215442a484511736355c04f8cc700412af61658047148213ec27e81df0b3a152455e84a3033a02dc6558af319fe3434a7d9507045a19dc68b87c32a9e5602686c5490b3a2af425181df016e32ac6638af299ff54c4663d0470ee52bce2ce84a3148213f42a48d572a62411c14f4abd858a0b2c1688a4103be145c2a885490c3a126475b8abd08a2271462d8695158b2aa40b64abd9482126427e8f4115524f940b64aa999c209c46a04a418aa2152422694fb089528ae1358cda930b3f2c138900e91d72ae4520809715791fd671387f51c3121ae1a48b98902717c436047e7a01a09dc7c14633801203722edc039039e28b2255c5531a6510ce3db86be877f1edc1df43df88aa1b021dfca11077e018ca0d8c290c3234cc0578199031628aa1e4c6f507910efe03183bf1422506c61483df07960b743d18c0e87bf018c1df835d28350f267e79013078b09ac7c443bf80c6506c50883c725aa124c0578c291d6628aa1aec19d05b90d6e1ae835b2209087e05c87e680c7013c1df83c9078a0f7c3dc821f0bb621ac3db8063211642342a78559086636e4255931f11d600e4af544aba11a15640c28463239a1e8425544338d7e24fc335406380c64a0435f893f08c602e44bd84bf0f42154420a8c0f1385018e14f809b2d1a5a74af6881300c6548420a825308c6473431986ff0f4a09bc219849c90d71c7c2ed83df009e0f24428c85109324a02428c6bf25011f9e05b80208cf3198c12945db87be545402783c90bb63dda10fc7b70f720f7c02783c9043e545433c421f877e0f241ef87b70f66013c1e2928111ca0a7c35f9315016e02e410f87e7034210642d38c4c8fcf3b5449f812719564e2494e8e5a8cf319e428385c71e2519e605b928102f6176e6898cff04f2341a2e8c0d923c219aa1efc04f079226141e48f7087571eb49bb8fd687233e74740827720a10cb647592cd0b8d0c7637b86f51d15013e1df83c9078a013c14c87150e361ef418e93bf2a0a3b7c79b85db0bba2aa218ec2991ee50b9682082751ce50a166638de8809f0f7c14f823b0792013c74383c507920efc1ef829f009e0b94113823b047a084418e839104e62bcc77f8f5300a60ea4196828487230f2402783df1d990c761e483df009e2b12172c23d158a3b341398f5e8523385c6fc82731ba10a16172831d1cad013e148829f044e08ec11e821107be0efc1e483c507520f4402785d11c760a147168d7f1c6a38bc71b867900a6395c1a582e5104a21441c84285a7e61f9c237828507563c3424a80e51e1d0eae1388f43092a43d2142c3ab05091f9e77b82711df90eae55b88630fb20eac0298e570512) (ReplayFast.packedGroup 6 0x3be4171839b072e1ea48cb8b8e96cb36641088f2517121ea47944b2b80c64e840318af30346515c0c491c495e73c9c78e827d1c6120864b68821195523ae475817f15f62cac5b28b2889573deca8240fb957a2bcc65d8063095606641e5839b01f50af638687012be6277a07dcabd0956062c07d82bd0bda2e6a255cabd058a18740d083c10f6e12ac60c868f0d221eb260ccabd17371edc6e047fd829a1ff25becb7d20112dfe3db8dc107a21a446264733809615e43998ad7010619dc7064b7da4fa398a579cabd15e643a402582c503ca069c98181a5131e0f0407d8b7d057a1edc76a4b7d8ebe578a579cabd058a10cc0d393032d6e56ec0d283c10e2603ec1e88ed5189a0af2578cb7f299613640d84abd877e2bcc55e869500c654545784af386ca3f5a578c29d03290c8e16091d5034254a42f68322957b018c554cb910a86295e04f890a9483099c851942092bb257451c439d8aa2145c1ce4a2da30a31c2112cdb704420892509c5590aaa5b242624a03a41245e23e0c3330f81279e0ef8753074606444a6847f276e071c163869b0a9e1e3a4cdc18b13cd25deac784a292a70e944a949598a1247fc2854953828a25da498cc4d21f5242e596817a918b1dec3e145958a9a1652461c0a50136280a182c8fd0609222e19282bc840f0dec626863080d701ac0349249040d219e02d896c907b077c0f18b908fcf1f9c7334821816e068a08bd1d30236370c50992b4821f043c74c8117034d207640e80f7213120763c683a32132242c84547f18bba099a3e5c32914ad1f26021931e8f273aac303827304f23de23b4c3271ed91c1622a91051b0d1b866ca8d9d04f23692365d12f1b5a09e41358dd28cff1c7c38a85f28caf07542f7450186f21402317cd8304e23722305ccc52a0a0b92303cf9b1d55176e7288e7f206239f21c8c3910bb609f413c8e468bb739dc7c945d589c603c43f788ad0b6d1406354926c844b086c1128daa85cb1404172827504fa3f62172ce5504e60b92280cfdb1cea09c482044b98c0217fc2fe9076871712e44a98b0f0716300225cc953186d11ee05d8e4088eb4f842a142199bb2086480143e7825a427c524429d99c2350413b8d18852b38744fd41fd80c60f2a0fdc32702e3026c6cb817103cf016c01041dd8b0e0ccc3ab92bf027a27741588abf111608aca7c41bd827a1b8493b4179863215ac1c18ace82ef01fc010404f809e144c0018ad70b3a230c0de804302ee08ec93080bb21a612720bbc1bd0a0205e428981bd03ba54c4461800315ae16740ce81e702ee09cc0b6963926ce12720bbc1bd03ba0674a9888c302ee1404289800315ae35ac6ac8d7519ae33f4213814d153d079e0bb85010a26000c56b8d5d19a61b2c6af8427153d07760de88c30bb60b4416281e70c0e195c2ea41bd9186144c0018ad702ee0a84289859d0946067c38f81bd19d233b423a8cea82ef013c461817683b3018c9b3417782ee0b142d081a50a26000c56b8177058e251c2cf81d90aa609cc0b691270cae0d643d641d982ee144c0018ad7058a0b1c4104177853a354c0bb85a11ac21c140b681a50fa234940fe85011ab20b8c0ee851300062b5c6b583cf05a22bc4305872303b20d1c6f3883d0f9620943e481fb0d0a442c67a41fd8a2e18bc3168d791aea185c50b41fb9a4a015400185530a9207f40fd829504223ce46bc89370cfe35d20ecc72305c65204ac08d7919ea18bc14a805503b21a14131429d82ee0a743e8870502d90a761f3881d0aa6155428083010b3a144c0018ad702ee128c2d0829d09721da416882e3157a09f46ae8cd308f6300c21389590fe10f9e40e85010b3a144c0018ad702ee128c11d82d129f60f9c3c98af0903b05dc154476999ca09f46aa44b99aa209f4671429d9a4609f466e41778a02077c2d0859f008605dc0f3886706de0dac3e8809f2246345a0f3d531008614040ef85a10b3e14642a8855505a20dbc1b581e70fa2027c89385dd00421dcc9ef806d04224c7c05f846f0ed2344c289800315ae207414e84b88ed316843f8429d853a24c42138ab710d223147b58d7d0ed2356a498ccd10ed2336214ec29d0d5a451a40ecd551aba357c6b28d6319a61da4378914682ef195c0b6817705a2181c139881c8c0f154c2a485012a621dfc32b816d0a26354c6b08d7b069e0de40278ed082ef195c0b695310a02144c0018ad710ce05dc4988d6b1ab233f46a98d7519ae109c0a68607069e29fa498c2730c0d219eb4d82d68caf010c0ef87d1013e54a4ac085dd27be345a303d5310a02144c0018ad70aa615546aa89471aba35446af86211dbe5a6c2fb909119a61b2c1808d23084e0b8c53745018472168416581a107860a6a01ac3cf006a0f94303886283cf16842cf93e106dd000e28080030472219a001c0030a0243a411f82410452079c32b86fa8a03000c28090e890cf43a400145018006144c99885510a922aa4280823d0476114c27e82a08e0b219c6b0827519cd140651680030096144c99881df0b3a14644cd89430a02095421e80830942027c01045018006250c4cd8aa9145a012c28993310c46077c2d085170aa652a428086770cea285c3828d4f0f860bac6a0809f24060ddc1bc8d17108624c4768499b945a195e00185510aa6250c4cd93e51482195a554ca2d0a26000c99881df0a2e)))) (q (q (ReplayFast.packedGroup 6 0x3c09b82490c6a05d42a1819913f907de0148dfb0ba61fec7de8f99102e1f640fb83e2821304447cc802f1dd200cc2e980291bf6016c82e86c520c2424c3018629248e206c40f82dd0ff2227c32a841b0846415c01f861f07fe4c1c007851b029203cc08441119f3200bc77480331322174c0148dfb20ba1b14720803903ce03cc11190612126180c31492471036207c16e87f9113e195420d84232602415c0a4861f07fe146c084402f805e41840148dfb0076174c02d8223001e00ec2e981112c7e09248084223972208560318818805f174c0148dfb20ba3e6436286430c0618a437a802f103e227c329865514620854833402f80763e640f4802f006e39f482b809b0176066c08c8491131a4dcc81742158836108c29490568053417480882230052174c6b095810d8a02949de88d1032249d2014cf990ba6445c7de821500523f9472085ef0bce4104123c2470bd517be14494dd104e1f94346805300fa134c27583bc84473e64014905d0d8a418484986030c52088c21494408bcf0534774819d1e91174e80886c50bde37ec03185e71d860a6c31282110462092482e90931f7a11b4342868d0ba518962f78dfb0bce3b0c7cc871d0536418410882310c063ef432b95212486189232bc2111d863ef42f38f99092e189688390568bdf3b0c03180e326ce41722f3c5e703b2150a2f5c0630535179e7618e7d01c241722e9d3e11fc917461d185550aa625349004593825e50cc1c195de80d701ac168941b0a2f1a5414e84b99f4a098a1cecc29181d01ae03582d12a2a1afc95c8c2909261a449c143918a2e30a40f186950bf101ae02082d10c325454614839d0d820e442f584b90eea1de4035819d104112e6168951518520e741c885e70c324a82035c5eb0bce0af4101806a873b1a44349938287230b443899515199a30a438686190d82126c249839127061c9c95043918f6a1dec9c187270bf200544b0830f27b649a21b1c55307390d7e61991251859041e0cd819d020d0cbe575859316290c8e04d8caa851b18b47c5865484bf1b846ce80dd196507f612f81fd06460a6c38d871f05e602dc05c828d03c64f84a8593bd219a17740c5926f08f2101c1af89810a321e141ff428d864607f414d87b504be4a040ce836305ba23946d4828d0c620cbc0ea436386461c7c6dc825f03fa067405f82dd1c7a50341aec0e30d950a360fe93b7030a0a3413782f304be02e405b83230e361c2c14d8d6f06c6067416d835d03ca305c74b80210c4a523c4d14363830a17440e2435d85b60b74395888a851b0c8c38587930e363a4c314871f1b720bcc12f80b9016e07f414d82110dde129c231897b214a473478b90970a960614940819d017e072416e91991b52263411783ff0d9617ec2148655117a21ec14642f384be0c8c179965d263e38f438f8db903fa038c3659281281a0d72179c25f2a4207f4191829b04221c7c38d870b0dde0114020803905ba08bc179950b0f263a4c6dc86cb085212e43148655117a21ec1b18da9051a038c25394471c790a362e98293051a1b4c3438fa886c736e47f3839085e70c8c12f804105ba0b6c01c80092a421c7c20383a301a60f0c1798362878736e4365839181c638f21b1c18b013e45921acc04101750c8e531825f8f6a058e72081fd02c60e4412f948104c256047eb80a92562081a12fc1631c82150c9de93f706ca0d8c4d185530b51058e1918e4103fa097c130835902c60b5212fc32303fa097c08c83a50cad097e00c8e410786097c720826303fa0b54191816388fe058c2f7425f9c8200641e182d503fa177434e869b04be39040548543277a260438f8d090a861c7ca06829b048e002445d844f0a860a6c1178e41014a388c00c80090422078c377871f0cfe392c28085db81c2176a1e1c3591596098a1dcc26104c6006456543239c822b840d241fd83fa018c2a142799a3a09e413e8cda83fb284452b8a11013e542c86681fd07720f0c19185d683fb0b740ce892d03f90f1e1e3800095c316840c58e6e94c7295c5c842a580c60a9229cc3790a71273e1bd83a52b1a2b845318ba90f7e2f6a290c51326ca488c2bd89cf0ab908961128db70a4233dc6d84521844614820f3c0390136079a210c1850842071a646d00d191a404a662c5e30be21ae441e4cbb8a9a4dd262dd2e7033d306630c86bb8d2a1aea5f4d1371d0a09f41398e5897370ddc4da49b99372380c834842720d926e64dc8e01085241aa4dcc42513712d960f18e12965708fca7c435f86be59ea4c2c09f219a4bba433cd4b1a8e1bc46a6482584fa36023f6c2731dc11bde5c881652a0a541c310887c87370e6c4a282730dee3f221cdd2a920190e5e70f8eaf04e23ad218fc7ed1c120952171cfc904e2399a0fcc9851cd100060318b2b0002340c7bb400180c63c740318be900c64b3c595950f042210cc237849909363c8479182e30dde1c343808f251e5218042118629072a2e2432a80011b3222f411587d91df2465c0fc42e380c6340c9678b2b19763c6ca8782110c3a010c0ef8d33072e090c1158ef905c6219c74842e380c64b3c07d8f1905c63c94316843316561264791849b1e42108c3008f0307523bac87286f5104a3ca4423847723de0c7a1cbc06316564b3c21984991e4632ec78d80fb287e126c7908f190796543c2378b65045a) (q (ReplayFast.packedGroup 6 0x72c1348499033a0b5c23b82e10aa205b400189391a8a1ef41958d3509a10b8600081990c3a1edc69941cb805a03ec1e08257077e0cd400081cb041e10cc3d987b716fe0f446e093e51daa0f2c348869317322df40cb87ad06920b5c36885570982514424a84bd16f213442ed82e12009095e1df83350002072c107802d08660f0407d87b707a23704348869304ae1eb41e58557032e0b5c2608495097a036473043cb9b824f943488693158a16a21dfc02d041e1874219950f1d6e43a4add83c701f61c4c26091bc841f0efc031802d08664714446806b078e03ec16a402d80c600b20e7c55306061e0a016c20f2a16083c000819d005a05fe3008ee4805b083c5c88043078e00040e581cf0f6e00b41e580290a76400c3c386ad0d6600c42b68ab10e5e05fc90380b7172220f43d98b310dee0c4c43e833f045a23f450c417f839e00c404b817f0f6632da29dc5e10d5a00c40bf8afe87970f041e3853b0f6e083c01683cb0c0605340e783770f662d4a301c3cb039e02bc3018607006213b407887ef115a27c2303c3cb039e1ecc5c88cfb29f614ec303831310fa0b1c17d83770bb5181e2b6860716621af4580460786ee317c5d780c31311180e6f182731b8d18063f68ee6841f0f1c10745fba10602d444345e7904a378a107c06302ca150c10795188bb72fcc04b8ae6841f018c00081cb258200b43db820e865b07ac9988127131d083e0b2826100225604a4088b7065a32bc263854303da07ac0b288b7107a128c4c783d901fe0b4409392a507fe23ac21d843d221a443c12a8755041d0cb62ca84a106591656810900d04fa399a294ce1929ee3d2a016c02d0f6e06c43d98bdd053f1ab4014402d805a018c650402d805a0a7c0278e6e853f00b41e0950b29020eac2a98528805b0a7c0f5833503be1d8c3db859500c600041e081cb0a562de40a0875f005a008405b8ec924ce174e1bb80288b2b018c0b2429f8f6e0a7ca8c83c70ded14ee7e08273200d14a673781648983370434883d107821ecc3d6859527110f061e080008953119c8b6446d868629e419f4107803a27ec24c8493020d09b66e580e304d9105ea0d849917210f8e0b6861504e228aa1aec18912e90bd6968959e8517079416d4069882e157403486408437289c45241d18dce1c240e8912707c639820e8c7a90e121c1c0e886e702c61ed4377802902ca010c807900d0bfa086c3a8835d08823eac4a48dd884373f0c804900d04223ad4145867d04563eac77584d309d2590a0e8c7b70dce0bd410d917f06ba3eac6ec870703a1086e17a81630f6a1c1c38487a9201e11b47d5821d04363764801803d28163c740b4918a88db1b8c29d867c85eb1b9c37181630f6a1c243d482f5017a45fc1f180af0ee6110459d8b3f0b5e135c44744419b8a3eaa1f1d16f06bb016c81789b702c90bd6730867d0ee614ec8508b3b167e135c8064299a92e403a0b1c16302121edc14d429384f6361209cd02f2d3a56ac7978585119a103422581390b3a11043d3925a851b1e3468f41098212150a02ac0551141095e84e87ac82c7058c005810882ef064c0bb41099722027c0fe93bd051a0992005c16303fa0bd40fe82990016058c10887b50dde00a4137870b0f5e1a2c38d86071b723a4c34385fd0c52042423782570d9610a45c48f6b117a21ec36a86d3095238f406c9055030a43cc7c782931fbe1abc7ee425780521a1c1088231205e38f423690f2821318a401486870422383c71e84a908da1b4c46588c11ed6106c214842323721b2c1188fb68017058c3da86e70212081412b829903fa470c00582f51c7a1ebc3458e4b00720d746dc42f5813e4f849de828da19a2b842ee85ed1302099e3d7874684af042437381631722027c146826704ae4ddc2ab93bd2d3d095e3da816302120a345c887a7013e099c3db86e7049a0bd4261969f0e32167412b815d1e390bd6373809f04ce03ac126854b0ab215444b182510e3228a2133c6e704ce22dc8d984c10aae1054520871904a2095c17a96ac851b2e4410296868213058c04d86e7094e08443778029021256043038b910d0e1c7c38d8db91d2618a436988cb11823dac20d84290d96091401c969500b6023c86b80bb0392043a084c09b0dce1e3408495ed0176062c4e34109a76e11fc32685d1277a04220b1c5431c824ef4385871f02c6130425e9581014a496446841638f6a1ebc0b18e41277a0a3406c9581221606443c689811e650a363da87af02c639049de8211051a098c7eb82611e6602a44c0428d9c46150c3da867f0f5e1c2c0b18e41277a1bbc3c68d2715c226047998a5504ca004410785da8447394413a8fa6805300a48084213833226120bac187004100a6031802920ca1c2c1504029805205d480882270bd505d67de9011044637ec109905d02ea00a46b080e501c639f47618f4900c6067414d8f651dd208e47f28027208205342f7422383d200a2109c1d9202107de300828c83d308ec2f54175a02208442f541099f9a0d94b3e40298ba604240ec80288223125c017c045263d00a60148dfb005e0444031940c8223174c084cb91118635840bd402f8ba63e64820802f0442084c8089061222e3ef2017c5d3005237ec820805b1f3235840178ee900660444052810903ee18340f490670bf6183c82b8443295200fc98380910a4a) (ReplayFast.packedGroup 6 0x319c03991450c6e042c651407398120004550812f18ce0c2c1be8375144a01cc42b8859194645448d6852f193a504c95182f102ae1cbc07f851d16ea0cec81d8ad705b907ee0a081c92642289c08c81fa8c2b000415044d583ae2c6c26a87b1162d13562688621163213540eb8b1b0c2a2bac297957f162a2bdc9e688b310be18969b88ade8c43075c3d78b1a8c2b075c58d84d10f622c5c83788b310be0de46958ade8c0327cc459885f28662b7a0ebc601018e075c58a8737162e4d1c5e588a915d645441c9860faafe2bda0ebc0c70c022c5c268851303ae0dec30791d30af61cbc5e58aeb0ebe04f44b9904b05865a62307c601018e2c5c9c38a3a8c0723544f941d7962e243483741d18e96323a063c601018e07248a2925b1056494c621837b021607441ba8be724d630ea0e8c1d1180e48b45f341d1861a07448b38c3a83a30c34457410b987a30244268c9c818f1804268810b018e07441ba818524e226341d281d715420c645e1837f207237cc1928f10899f00043e141d7a68e22cc42f837503ae4b4c52e41d7a68e22cc42f831908390746268837924e202f43b181d10f1a30f453f84d70632133c1db41d180024c143e18a670e160742063cc0914de0c644f988a7115622cc0ac887f10be10745f3878d074615ac2d784d71726031c4e586d916d202bcade8c068217180c5508073187a11fc153812f0e9e0c344ea8bc280e70004550812f0ae62824502874f061a0dd4876837d173a1dbc1788c9d10aa216439787350e6203fc41f887f235a455c4b482ed0ee24b0c94480730c5a03d4014810b0d4e075a301c30d1251180630086030632183458a87370c1e1bbc30a8aeb0e9e43b40fa8ade8c2b16ccabf8adf1ad22bda307c6010c0618342688319162a1cdc082942b0ec6183c30a8aeb2afe2bdc1ba87871e0a1a0c19290450dda410a30ac7372d7223cc42f8cb115bd183e7bf8b188c1b007407f89fb008207348f6860d180e267497b881d112e40a45f3460d803a03fc4fd8041039a0c64082942b2846280470e881d06f630ec303c37505e1180e082942b153e28ec39b801d039a03fc97b865b23da23a4b5c8a6e8c0318040828e0514751806300818b0f1a2604093818b260655f40d08491217118067028af71c0a134409394790e5e15d41ba831922622bac3da8b1909b21c94ae48325159914ee1bf8ade89b71acc01444d18002318c2688c97020a2a7429d8c9b0632136c589801d039a03fc8f68c052846049c64a44db8002318c29d8c9b09a2325c08284db1539176e0148575112114ee268853a89b75b445df44d18bb614bc5bd8cc30002176c26d8c3909a22c4c63188b310be448460283a324b62efca198a9c8bb7000464d84db1872318c2688b1313fe176c64a87371796301495b81031539176e0008c9b0ad6318c66188b310be13445899145135e2a7226dc00118c6176c64d856b09b6330a2edc00118c613445898637153a27cc26dc8b310be4dc45df44d189a2176c61c44d189b6134454e44db8316136c64d809722b9176e00089b318c514ee3d88c9689b7000463187af193214e400084db18c513460008c6309a2136e1c38bbe89a304b42b688f50002318cabf8c0528662efa260c185260a55bc938448b826a15b4185951288670004219447786fe4022219c47f193e20da1e3cf2b218e3b621e0d00d1bb21094805429985323eaa1dfc72b0e4e0b6a081c37902050eee0c5968e876318641ef43a9830a27b219ac96d125d0cae0c589548327000451684e3245105c60b88b510f6200040b88b51020a22941a28193067e0cac5a2818b0f1a0a8c69f95cd09ca13645a591ff16990cae000817116a204145258b47114a0d145aa83752d5e3cd40e68ac6832705c43da8b5082e300045a38171158e4aec5aa832b066905c6000817107522d141d1852f169e16f43d7845d067e1b1427689ba82e305c40008379168d05c60008b4716aa4d1c459885f02e20004183834507760ec20b8c00107522d145a3895b077e274c10d8119032607240b89320877f00045aa93471166217c1db8b46875300045a383750f0e0ea45aa9143268e1cbc39b88b3169e217c8e988a508390ea6000852f169e15845a38bf100022d1c1bf8b32866b0cd43d7833e872b0dd45e9433580022d1c2d78688865700045a3838716650c7e0a68f1d033a3b92170cee52b5e03d41638ffa85ab2e440b28dd900a23c740ce8ee52b5e3d2c166900284d32fa438f816484af178c409420f854235020c7c12d23a1018e000818f05a2188403194f9058e083c56287c30ef24af400081650f8637043c583d10eca00040d28185074e09748ab420f831e018c87482d127ca02c60d280b112ed063ea0d8c190a85018e00082d10c420b3416381eb00c6059495c83d10f861e2c3ba87770ef21d94107800102ca4c5456280b31a66063c1d38d8d131d063e1d29285031e0c7c010420f958a4af2031c2d11ecd00b61d38001805a2af400083c700c6083a01bc0370729083e16982d5033a01ac2a1402d878200b20e9c2711f9d03ee24588b702c900b600080fb03a600b20e5caa7163a33e43fe8d3e81f7101c3dc80fb2aaa00b207dc7b70f66018c07d8165058e0b1401683a92b7a3d9c99884e7033e316c26d416d80de17ea016c06304ae0efc19a8001041e00b421983c101f6))) (q (ReplayFast.packedGroup 6 0xa5c1578073210a229c06d858117260bc61c38966855f002c14b87b1055e0bc46208c0d03060c2c40542f18812002a157c00b052e0d1c17883192da20db41da82af17250db600582f12da20a5c1c28b9285e31ec40058297181a0c2c4af42978016108414b92bb00e6041417896af0ecd0bc60058421052e0db426882f1063204b42c7957f17450bc60058421052e4aec039810505e10db6210800b052e4aec039810503521d8c1f98a7f1536248c3c695f703160e841b684f108c61a6c29143f3852e1084abf83f2852f12bc22f81cd052d117e307845f0a7628ea22fc5710016041403985af08be2b7a29dc00b08420c642b9858d00e614ec457458d8842002c18c857103ae0edc42b885922a221fc8d686c90726192c5888b15159a13c4ac5832513d640f2257c00b08421d8c37791ed095e28ec18c827f00e615c4abf8af70f0e1b0c58a8f050d060c9479a457180160dd4307427f800209fa257d1ed001610840eb8763020a01cc15185af15ee2b7c1ba845f86fe2f4a210c42108be0a5c03985af00164fec459885f2afe189457b445f8f624acc58d44218016108408287b1154a55fc50d8c408843002c0398413136655fc005938100e614bc61d908f114e036c2108a7f1492030c5d14421827a04644ee806f244e2e8a209c0010dde1f0a1f9c3f3174510261f996af17450fceb68800a87bb01fc4b6429790560a5c52e807309da002c4f888b310be4dc4178d57f14fd0a5e03984ed24e202f41ea86ef210a492c4c488a9015e454414b878d1a3e5adc2048b59064a0504091930d01a20b142848f6e852f01cc2769085115a236429f9304849b04d41c281ae840b2a94005830b06e23032080cca500622c64b688bc480f759f46dc400b80020a5c0c2810100e6002c0d080ff00f631ac4be959518c901ee000800b052e27840c281a10346010440e8c2b176201ec63080b706ee096c4ec8a7a80f70004005829713c206140d081a300822074615810100e61ebc6348cc925b622a2005c001001631a414b810100e60724546856d00f61af4615407b800208143a9800b18d20a5c0c2807b020201cc22f81c9151a4a5c45688d90ada0e8c3c6919b0d8a288c37c8c610d46118c1ee914f08410816000800b02021f0a03dc001020201cc14b800b08be07245469297115a236445987f3114e056463484d10a122ec40008909095e3182005c001020201cc3d78c6b268e22a48a88297030a0bc45d886e7039209346308205138e002c526898d0f1a347c03d829b1bb509360008297020201cca939191185602f4126400b80021b9c14b818513c2469427989c708261e243c6866913be2654615872103da0ddc00542f1800215c43d78c6b052e07245468185020201cc4f086a924f20bc4455887f235a1634630859317ea42540a993d524721cbc07f8c650c862d0444691fb22ae144c8cc83f309223f343d187a1132a27b482a8c0a8b2705141d292710ebe0dc41928e4f2bc60ad43b0944713be09a22c6c0010ae2134414b81c9151a040403986a924f222a442983568ae304042d7807285e3000414b81c900f6040403986a909a22a3493c88b30fe61b1c5d842978002040417882970f5e25e214bc001020201cc14b82f10ae23d444f888a701b62c0c2c680eb2d862fd22c6c001020201cc2b88f511606134428180c5228115c6000810100e60a5c17885af0f1a062c581802503462fac0d084d10d521e345cb807106f6154c3b6836b1a160b1478942f180020a5c0c58b03020201cc22f89f111661fcc1788025034602bc36b42f180020404039845f13e222b446c85af18d20a5c5818c6117622cf4401938d17e90a5e0008b031856040403985af1762274406d88a70b8a4d1c52987af18d504063d880010202318414b8b03020a2a342428c6a82030004178846309e20a5c5818105151a04b44f08bb1018604044e893c1035a29246158bf502fa0dec3c695f70dd2148e37583dd167104060008bb1020a2a3414b8b03101a196c080879918550d462d9891a820300040828a8d0f6231ac2b982f108c613c40c5878d130216a463285510b661cdc8e681010a450bc600084d10f6a31a414b8b030ae20d4214bc7b1000207343618c6518d6007407f8105151a47b49f18bf483bb04640ee4233852e0e8c92d8763046601cc377834703ae0a8c373919b268e15342ab874911524694429915105e24abc2c68c0285e34d1c455887f061a2f2c5b4872f2b122a7c0fa8bc0852f1d8c119807303ae0a8c575875b15bd08ce95d807283a30c2c55240738002319c03981d1162d01ce0398c3d2afe00040398c3d18ce08cc23f82a7052e328c550831918121d3c2c98bc28547000407587c2846701cc61e8233262e2c5a14bc0011786319c0398c3d2afe30241c1852f193a1d4c3c6818b140e08cc58b83a323364edc23f863721f61a6c15c8aa128260c2c09788f100de3c444f3833b0cf108ce0008c6703a32f0c0398c3d2afe30241c188d6821747fc26840738002319c1b9800100e62c5c633818322722f0a039c00118ce1e1c0c281a9140e01cc0a081fb24e22a840858ca3018e0c64068812323f60742085c00118ce01cc93880bd074a051429787cb193a1ebc0f885b303622f0c00083a50f0e0dd41bf92d32012215442b82a3046620cc8a8904f12fe0a5a039c001068e) (q (ReplayFast.packedGroup 6 0x1c2413487a30f3e0eaa101c06911c60e541be804b0c46077c19a81a5094212a40898127058a0b2c1688cab0bbe119487c80830cea32ec396856f0bf2080c320439580d239049de84a1000201a49b38542866b000403490e9066a125414d8542866b43a40348335053a1c5469793bd09410a762a1829d19a90cd6000829b00d2238c874941b011f1e3445a4069872a023c0ef862300d22652133c67306760b62034c6e3011e43a432f849709360e54311826703be1c8411393df22062b5c678859f008a02dc093879f0c8201a42ac833484cf023c874862303be0e54133865f1329099e13383950936125c3d0872084cf023c874862303be0e54a98822704ce1b8c0ef899484cf302c4ca408f872a126c0fe861f0e4e298c047852526b6160c3a3408f89360e542cf8491092e01143da8f7704ce0fa405b8001001636e42cf871b0e163a4c0b1879f0852140436590971c1245140474267893607f41ca861f0e4e099a1cac0010936124424b804508f244042a885190a260df4596826f03c6027c0fe829b00424d6c041945486fb144c0018ad686b31cbc197d10f00150abe1cc8f6e85430de4014429f8e4e1cac16b4297889e002a145c30f041d08ce00087210f5218c4295420f8bc6077c2fa8747051508160008af5063228da045c08b0015075e901800a832306441cf917683675144005410b88c6041e9b9800a82031c4c6fa40c7a5a20afc4a9407380022ef2012c4e91e89002e01280c7020e040401281b3018e29fc08387b500e6002c4f988b310be0de401281b3018e29fc0058319076d031e10780c7020e1ebc5e340c7820e075c3da80730016083c11989f3115245443c383750ada2ac439792e1040a061408580c71d9e2f045c98127168249c40a081a5008a0342119c1b314b9083e107800b06fe041c3da80730b5e06cc5f892450abe15843979589153d083e005837f06ea041c3da936300e5081608381d70f6a01cc0d9800b07aa248c970899c83af042c08387af163606cc0858a3b0016041c3da807313e622cc42f802515ee0c6497e8ade8367041c0858025001604143d780732c5a2bdc58d856b06ea06cc58a8fad23a506ce0828073020e1ebc085962d163615ac0128af700160dd491641078216041c58c81b32c5a00c20d9c107036632942b9800b004a30fc0eb833f06fa042c58c8205003a03fc30342058016041c0d98ca50ae6075c19f830d004a30fc1be8acf00e5075e08381b3194a002c0858b19030a009461f928d1056073401880730ada0c644578107001600940eb8c3e8367041c0058025187e06cc0ebc37f178906ce00587b100e6041c0128c3f03660cfc0eb92e10061075e083810b0c6e2c620d9c00b0f6201cc08581071632009461f882b03ae00c2085c10b020e009461f800b03660e0403981830b5e23b49b88bc48367042c083800b004a30fc3d88105194a5abc018410b80161ed403987af2576002c70887b500e6009400592bb02031ebc6204025820200943d7878d00160de40c5823300e6304c6498beb09a241bc459885f07660edc1bd810b1636496c102410b8202002c012823300e60de400b8bc6804b002c0808073020e06cc58c820f004a503c085420f820e324400581d18d7e04561bc84da8217041c0d98b19022a32943a9800b03161e340808073182616bc6488071021506ce083800b020201cc326837103920cfc018817986f2487a08ac1070366000408a817909a2062c3c6810100e6025c26b895905423c8a0bcc1070f1a062c08a91ff0b5211ac0bc81b387ba2c620bcc18b020201cc04b91d506b2068a08ac001020e040403985d11632025c2dc4101820e002c3da81050f623aa40804107822a58b400081b3020e2bdc0c5878d00161bbc26a86ad06f200a435f820f23fd04560bc81d10f6201cc3a9800b020e045414b830b14fe466c29786c509da26ec54f429782f21ec4039800b0b5e0de44de41d180161ec403981150366180451d4179836605e458d800b0366041c57b818b0f1a0a5c37784d50d5a0de41978029229a1afa0bcc0010dde05e40e687c282f3002c08381150c9a310453f81d100e605e45d141d1830a1bbc005860d0d5a0de42ed410780020454377800b068e0abc1ca8073020a1ec44fd801d020e0744150950b06e60a7c80141d180160c340e8429f85962e42083d04d055e0e5403989fb0dde041c14f893f0f46387214fc347055e0e5403981cd13f602dc083967900160dcc766410780160abc1ca807306e6041c14f43958016132c08a42af801604541be82af00e616bc1ca42af801606cc08a837d020a1ec451d8b1b0ae62e743ee88570e5e4544ac583931629045614b8b93055e04545f343dda76e1e340c285d10f9d0456000811500e60a5c0d98aeb0746496c5379085115a236427686ef0a7e1172157c11500e6002c14b837f055e301c2b08bf0855f0454039800b052e06cc575914514de075e2b68bf0822b0a5c0d98aeb030a267400581050f6227ec00e81cd14de303470e804101fe0c641bd83b510b246b4a2d812b0382075c08a860c8367002c15781b307ba01cc08287b1154a495c52e43dd801606cc1c2853886db457456d883b07b906ce157829714de041403984ed001627c495d88a71166303406d885f0b0e2e4c1c380c3244e22640d9806f060e04aca6342af8016) (ReplayFast.packedGroup 6 0x2dc6a08fc3219a4412080c5eb2d0e3f0a019c7790332025401c80330a92172c0b58f2f24d2393404981d5002a160c22289ed099e1c0485487a30e0900ce2f580331e7e040400587130edd040604a80330126041479f800b0bd63a9c3b74033812a17aca8782590ef200cc38985cd086e30a401c81010ea6133a019c779033204e4019840d2442112c24d8220806717aca878033053204e404a803904b2056c24d844b185233342ab8af1020a3da20adc139012a1de40cc815b020a49a420886d7244208861fc87c682b717ac2e3900c8273025401c8779033a0664a878139225a112c33685570aa2103c3828f6908aa0efc0b4828b164a0b7209cc095007217aca878033053209643bc819909360fe430d843508aa04044cf875f02720bfc4ab4101a1be3da204ac779020217ac6a082210202056c33e8cbb22aa02520adc19909321c4c2e693331a721002019c779033217ac6a0900f08aa00cc080823502b615649e584530936186c38986b8846b0404110c5cb0b0615dc20087350e26133a0adc7790202066422a81e121361044228855d0c36267a019d50f0bd63df43bc819d1dca00cc6a0823500be400c9348221029205ac0ad92472d56206c16f87f9108e17a4190851b0ec65b32080c00b1e7e040439a849912691de62f58f1c827f004404d813e84330864a988f968eeb109c80547719e8a3d0c2118f468edf40348078423201504063868100821b3eac80994cf10461fdc8fc810d1ff60b1cad7476d8de2403a3b3cdfd20b2109c83147599b7e3edc2138fba8eab3f349674749a016248480e4747805a18c42954735889e37d4005465f8cbe17e209fc13f19511cc6213800a8e5b2e4459687ce8e5700840f5959e8e4f150c9da941a8e4b0dd44274723abd2002a041c08300151c760918039034d1a7e0c2878d276e260434f88cf0a9a5b044cf46f9865256c237bd23300151bb609381b28dd7103400542a18d5a0a82374c57d0015049600e81cd13f6144c2ba87a30f4e41fc09246e1a15a002a36fc45f254a15ba36cc9ab0f1d1b5e2be844a86bf0d1c72e400180020d7a236c00108d9086e000821a8dab00044ae42078002081a1c5c00107150ab600082ac8da7000446246c980022a8a363c001134d1b0e0008aba8d5f000445246a98002535219bc001066d1a9e0008c1c82bb00040ae4131800204c2350c00123d51a360008f088d1700048c046898002455a342c0011da11a0e0008eda8cf3000478f466980022932099c0010265195e0008e948c6300043184653800248f229ac0010a69192e0008cb8890b0004242463f800227da31ac00116d9189e00089708c4b00044a041d580020752310c00116cd183e0008c6c8c1b00045824607800231d2300c00117ed17fe0008c728beb000463845df800227922edc00118f917160008c768b7300045da459380022a422c7c001185d16360008b068b0300045fc4571800231e22b7c0011861157e0008a928a7f00045fd453b800231fa293c0011905148e0008b6e8a0300045b544f180022dc226dc001151d13560008a9889a3000454a44cb800229b2257c001186d12b60008b56892300045f2448f800230b2244c00114f9117e0008c3288bb00044da442180022e82204c00117650fce0008bb6874f00045dc439980022eea1a2c00114b50ce60008b0e866b000458542ab80022c3214ec00115d10a6e0008b0884d3000457a426780022b72119c0011471080e00083448403000460041ff800232220cdc001190d02760008c80811f000461a406d80022ff2035d4b72835006634a8265296e002400c8e4a80d301ac38a800100d601a4036936726b901b6000806b00da023c373829b000201a403585a70b4a1684a9a80d90336066404e81631c7a0de478f409d81b207fa047c06d00d2027424b806b0b4e16942d0808f2a6a066c0cc88d1212e4a040ffc62304724f7c9be8c8b147e12b2047c001053601aa036c0690b423dda035c06900da01ac87481ff0a862e4424b808f0dbe1ebc39095b707d23ccc0fe41ff80da01ac874806909361ad4047941a80db20f424d80b280d701a42d385a50b4201ac35a86df0d4201b4737419582762182036c18b00d101ae03485a70b4201ac35b8623032a2e42035c069011e01ac02284970936027403687070ade1ea40ff820105720d9a100c185046507fe19288fd056901b60008069011e01ac24d8b91013a125c022899f0b4e1c8450787ad048608b432f8ad70bf21cfc94d91e9132633c4010854b0a9e4444036408f8b4e16840ca406b933e01a42d387b502ca506c386870100961eb4035808f04aa0614000818b12da07fc1d3408fa836000402585a112da020c03f8e0922ae149c56b406b892a0b2c5958229057e0b343ac89df181609a48cc8ad680d31bbc03483350406186c35a87150e021c34059829d0732099c4ca878d0f461e7c04794c9040208ac6058641081e2b5cb5b806b2b11080600081f916fa189c1be804b0166123c24a821104aa080431f86310cd62124b5b806b0a4e0b14a0b8ad70bfe106c32a88bd106a45bc5cc886b0e460fcc76882ab200a0c3419c43f3876e039472994d91cbd0ede5938dd884cf15e4a628266853b080c0348715053a023c697439986fa33521cac00106f22e6a134cc0b2205080e1ca820300d20df424485a9098e))))) (q (q (q (ReplayFast.packedGroup 6 0x10a42118e0b04e63732088c9b9052d04360348c6e821302140bb40f58b564aaa079c42703f10266655898e806b4064213901e80571c6c30a4027806a009c38f802700561c6c39a407d847a17aa015c02b166e009a015c099004e17ac015802901e639047d98227047203d411182e500fa0b441638cdf0fea3f4c13a8e7081e7026401385eb042200ac0148035277a03d433f810904f603cc14941099c8a03946d940f58422089c11e810881e71c6c38f870b021239ec73c842901e6002c78b8f8681e7038c0728e208133009c04c80690c29028e0278fcc8133011401385eb0422470ca9080bb12da028404c95310c4617dc99890fd0a5e56544c0857701461c7c11a40a3899e173488189948133011498f965d00561b2c71e80e31b720764013407d899e009c8748239047a15e488c84ce80a71dec12940518b3e169c699402b805600d630a802680571c54013c027014600ac20085131e7e126c02286bf16ca00d4028870d0a6101463898026806b10444b68838805f1144005402b80561cd40138611005e009c0518d411e3a0664699402f8e1a009a015c0270e26028c8e08027814600bc0df80431a82009c78e82130055009e05181bf1a82009c38180530532002c8058029201e17f46ec802f0f9212dc23784fb202609b455b86a70c5221a43b1865080573f0c0ed8dd900a6402c01583cf014606fc6a080270e060a64005900f008600bc41e8eb500a2026401a846f09f62adc43187c501e602dc35390f9088d00d67e18eb5013237640288f1d03b6014c05181bf1a82009c3819521033a05fc0868035042212aa01ac0a31bb201447e18053201600ac0df8d41004e1c0c14c900f05aa01f401a818d01ea0afc7fd410d9bb2402c01583cf201e1f843f187c510ca0b841f240539bb206fc01780a30222125c8748f1d1d6a43f4998907104220674028841b08724664163832c804f0874967821d014606fc021802f033a0664977802700a6125c12c4053a01e3eac0148dd9037e00bc051900b0532196400590a108821f242778842804f37647d580531f8605fc01381bf005e20f40518605171a185c10c81b7053e1a5c8098289021908767bb80a2837f298c051402f814619f404d802f165a06fa017c0a3201a3c740cc819d005e106c41e8003043a37640bf80271f8608a4a838b8d045a086480181b71f56014c2f7832d1e96404c16387e30d32405443289c50c120a7c74b900a8453028c78e867d0f9208740148dd91f8606740bf802f0006066420d883d0e6a0e6c1f590e91d2e0b5c34c82eb045218ec14f85f885d7403c7d582550fae0b3415f88bd202a3fec3ec8835280e096c45142d78052403405180430cfa1f2410e8dd9201e17f47e1802f05d6404c7c787511f55087601780a30cfa000c04d817a805f002c10e867d014640341e08dd909d200bc03c8069006204140d8421d89d640320dfc17b172106de6ec817f029a400a0c6c31f20050576318802d16f903563c6818b21c1028e6a0818d037e45bc389821d1d1e52dca0d861d2742018c05983d1099e0f2c98a8ed5132a1d4c3b280a3036e19a40cb853501aa12d40ae952b07760b5a10ec4c72ba106fe6a08e8f1eca05920c6cd411d1e45bc1908165031a2bcc96c80a50b9a133c283850b236a1d4c8668765037e498a0c6c3210a860594747916f0e3206347c384f705fd06367d58dd922de1c640c6821d12490c8619086be865b3b947fd852920050c86389916e85ff002c87e829885e713f400542af820a00c2136c76d2025058e3c68fcc8213042438981630f6a0634084871f04da125c27e800b053337643ba900e84db0634084871300521c2438f86ef2c7209b420d8dd91f56403c7e190130bfa390a136c00b21fa140c3ac8767094e1a1c6ec83bd05123f0a0c6c1090e261c7c0c6800b1bb21c7c3898925084e402c034826c831b00a449285fd0dde106c27e826d1f5618b432a88bf10ca37640c68ab7201509b62a18259a66243a440082548213096439a867d22de011404d810903be09b487e933128be15dc8d88e0c84db01a439a410984b245bc1288033021109662f582358e6a01a412c800b21fa09b40228715005217cc6808429046909b687e9395251e07f212cc73500d20c8412c802f226602fc13696610aee0fc406c91b1253206e450687151c8208e4172426d805e09b400380090092035c3da8d310d1109b699894b51176187c0fe42598e6a01a412c933104da1004b4282f284db4cc413682990be6388c07180e11b090a6631994b484db09b41574259883659842bb9299065a1c5439a806900521c2c39a86ef04b20bfc14c8e24865b15dc881873507e20fbc2898069238602ec4ca907e86431bbc183871b0e3e1cd43858715005217ac034825321664cc487e96610aee106c94c82ff065a383c12c829901c63b1217fcdf71f72417c82d8f6b0bfa22f472187d91fc253444db8ebe8533038c0728ead1d8238842fe8f8f008a597475842599b7e37f46fb90311b1508d61498db28443150c30c872682d700b432988e082b756040b28eb7283504e609c81a2812715f40494139831606240d3941f1e623adc0f787f102c904061528d40812b00cc04a85eb2a0e1dac7be4095806617aca838f77172100ce3bc80330e1a18440cc85eb1a8234ca019c0330ef206642f580950202) (q (ReplayFast.packedGroup 6 0x7d64938020831f027c7b19280803f048400e82c9059e27ec02081cd030a04040a48ea9251a495452a831f052a341479a8f2d0f52212c00f8f3d1e0e3bec1a7828917590496090855b0f4e2e9a080ce05024102760928294811f0484047801d03ea06140e680ff2c5a144c176809c811f09640d881f50a26027428c8121030a063c047863f06de1cbc39b81ff071e47ec44681a506ee0084013894700be040424b873306760bd21c7c1b1031e023c3c381f50a2602742b0859d01fe03d41ec83771a0e21140ce934a86df158417b42ed82424a343d8833f063e508c0ff41f583ea09660c7808f0d7e195c2e941f583ea063c04783770732185412d8fc283eb04840c2818f011e3ddc51389fb034a00c40d880ff024e15b404e80f507b20ddc6c9934d109d063e0c783710241063e0908ea9099e04841d1833f24b600c475481b10ada330c45591ad10e2148c9db878d0eca1a6c23f863f05720cec4f386630c2a42f2090c18f0242133a0eec6eb097d04860c781dd02420e640fa88a701b627449e08259011d07d60c781b103ba16bca2190ab0b6e423c01885ff0dee02720eec18f03ba00c4090818f036207d4abf843b067d096612c833e83eb048477881f4855b10e44e141f5831e07740c781b1024200c43df89f3114e036c1788bac831f07d4156844b067e1ec40ff874f024204d41cc838f020a1a84018844d2782023c407878d031646b4420818f02a60bb410480ff054e4c0c44692bd06de1854a8a82ff088911363a794fd101e21fc8d6818f0dd245845b4809c855b1ec42de82ac87eb026465581eb07ea55aa225c1f5089655fc047444b83ea04843d58398889316d483d43518aca0d42223c11b0a410af600a82bc888b0374485444394ce133a21ecae10f9d0b560ef82d488770e14245401983c6006221cc123104110de3178026886b013c7b240f58ac203d209fc009027d074623781d081f7123407d40ad831202b21aec0b706b9106e3ab86f88123106c048442988361422212c41b0b110ffe20d83fe87f7106c1fd400b88a6002a208c44b0015103e226800a87e30fc4005440d89de002a1fec4f700150fe621d800a87df10f400543e987d2002a1f6c3ed00150fae21a800a87cb19d400543cf8ce2002a044c08900150f06332800a877f197400543bd87d6002a1d0c66700150e76337800a86d3112400543238886002a040c0810015021e043800a85fb15dc00542798822002a131c40f0015082e2c1800a8153098c2f282610022082c1188027118e1f44a8582790152259200fc1e1003d0aae8d0848883eb07d4abf81050062048419f82ab2da20de471542ab8f62041418f812100625b3c5f141f58242041401887b103ea317cb688bac83eb0484b57960117c50486090836915fd04860fa81210362041401882ab06460cfc3d88b310e9e0c7c4d28a2505fa002c42c91f316510da6155812103621ec4598810500620c8c1b4833e83eb0aac09081b10f622cc4082803106460cfc1ba81f482430aac191833f024200c44f988b310be50cc5724323864604840184323873a25441d0800b0ebe0ef45948a0b164216d415587b116620c64abf958b15fe1cbc8bc832312090ef6155839d0f622cc44a78102873b0aac0d889f31166217cabf839d15fd0e863af83a1165214bc26782ab083605248688394874301e4155957f15fe47c459887b1036227cc459885f073b4dc4572439b870e1f4c178439586f2009a191c85f06450da61a381f583ea2b921a1c161131d0cb633b800a832b004c0ca420989f6002a0eec4cf04120d0c0d8852f013a423c45380db065a023c0ee833f27820e62196c52f013a423c45380db13a20e62104c343065a133c18381b10a5e082419f830906d24f0406d88a72156423c2db800b170a067c963839a86d30cfc297839500160da41cd8b8510de2d821cdc119132e14bc18787d50cee156409b89112b3e1cac4469330872b04d41c285690c9d0da696381d1179d082610481b106d206c41c8c379002d0da64d98bac865b133c1a1832d067e04d40d88391068e0d0c96395e706f20da2196c1b106860ccca5382091382315c847832d17590e462368343138214bc62b837922cd0da61a18bad03ba0cfc5e783851acd0cb68b1889886474bf45724321928a403a171c2e320190c7e19f803106160c4c0ff4003a9f6000c00585a10b3e350c6a2842315a90c7608c81a485ff16741be849c85d752dc9d042e59b9e108c2148dcc85c33fc47f784251ba100d6227800b05c20b9401a8dde85cb108c2148ddc85c3113c005901f1bc2109480d42d78bce009a16ac6170cbe541a14fcccd2936108c3b78c1f1f01014e3bb8052853301a49de926e85231c5430a41b7836e009a139cff120f209cc82d418d8aaa34b20bbc02702ee0a440c6842504e63fba149c373004d09ee18e8d0084eb402c732827d203909b6227873084b30ca4104c3a127761d7cafb82b122f6133c34d83290412599c36c850e846b13d4005422d87a60e52111c379044508a62c2800a844f07040d080650645088e1bb845e843b0cec169421997221a4434985e50bba0e442d4421397221a442f285dd2836126c20b839d03420e4488f41db867a0da20e1c475172106fe022841b07fa17749f086cb1b7210a449941b79b9e09cc0e19072831b385c212907482ef) (ReplayFast.packedGroup 6 0x61493881a5049b079c1ca40c5818a04fa113c217017e03fc093897d1509085e06281f38f6a007a062c489018a2a0437781d0818b07cc51b84890dde1ab410b8a6b0ebe050406280bf110614e2062c48906f200a41ca8a3712321ec415580c5044e144c6d78575215e01744b68d32844f2a2c2448379150a1cdc3cb85cd1206226c1a840c5951612241bc83951232079c24d821f2b962a5c542938915061cdc0628ec6842f12241268a3683e7246424481f3017e1ec414a809d15160dec1d28a850e6e20a41bc83ae83e712242de84ed002629ac93880bd13e222cc3f9822683d706140ea41c1804223f481641b18af6493a0cac58723b504de2d785be823b09a40098ae680f709e42ae4025867a0c3c05f801306f2009c00b802500f601d40308063043e05045c740638232263c230808524be13cc2f5806280c3118c040806100b642ac27484bf268a22b427986c511b2549400f407b861e45cc09d810e804b0de460980171749004e1bc811d00264514012811d244a02fc012875b14b1009605f856d025e0c2c009811d030a102c17e852f024e56240d2852d0e5e02bc1ec83e9004a312c2d789f31562138c1f04025979602fa009c0bf002600940bc8a36804b004c0d880bf11620c4454540138362047405f80130a2a009c6e18169022e38a401283e8802704740d882df017e0704013857b289a435c8e9873f02365b046e18513032a52e4acf84190776004c09b81eb09d23fb45ae849b00f507ae191808b2d56085c5b192bb159106562bd944d1b86046c8e982c7032a25b4ada821f272653e20cacdc30022065487441c1817e435c8e9872f023615ec16f81a502fa061cacf9467131e04ec61280810ad242ac45388ab01b621fc84496b9160106c6297811c827f1ebc00f411d823a0c2c09f81b106f60e0c50a41b1823a0c340d880bf243631620d8c0bf027e0474185863724362a1209fc0bf023a04fc57d8017175104fe18682df017e16ac84788ad11b204fc5e984ed06f60e2c0d7c82d2a4a1e043628764827f007c3d780bf0b56158418682df07164c7208ec0bf023a272429e9166823b02fc08e813f150a27cc459885f1a562ea209fd503017d047605f85af01a626f400f811d15f64aec3d78c58823b02fc2b0908f27f222ac3d7887f23522c02069c1c92642496c1bd91671ace067c087805b004d02fe05f8bef08be034c62e8bab24ae2bf408e962d150d047622f80bf17de2e0c06981b118b9034e2978c55017e2fbc22f8b8301a618dc5438567061604bc080c10111e1034e05f8bef08be2e0c57e87af026a06bc00f40bf83822d7c4e6845f01a614bc0a08c55027e20ac09e916b0232161c3d78afd17564da49a18e49023a007cb5a80c30042022c1ff888d09d6311c89a83db20d2406405f8eca827f2a1c22f8bab027e0e6c57e413f9756050406981c116be0cc43af89cd028a0e9493887af261a0ad4af195810ec2007c0f5832f0962483c92f813e83d71d044d582c7132a1d944df868f288e3902069cc5d03e6499c0698afd028207045af8325139a117c5d596d1150e04644468259043e00840f587cd07ee0fd212cc07f26924902069c9cd01a6016c09f40d38282087c06981d50872069a069c11906c2034a0f9c1c116be0c9462e845f10564b4454383190446009c11890028383117c12f8a87062a070457e96cf175507060c2845f04be2a1c18a807703822fbc93880bd04b2117c12f8ac3150d070622f825f150e2eac18a8383286607cc69b81c084bf097cb168afc84bf097c42c887f08be0a2462e83172caa151448f872f23a62da462a428984be216c3f7885502b2036c10885870f5e007c5d582a52782030c48a8bef2526313c375952b0446350212fc45f04be2bf4b5a845f04460eca12fc45f24b620ac1bd8bef044649ea12cc85910b646b43f7814f2292039a0ffc3fd0dd610420d8c573061604bc478806f027f088c0134125870a04bc0d741218dd6130a047c2fd14e900c603b831501ce0ed405e837b2305007e09080312c46007a018c1210392007e0478121024a0e9419f803106160dec00f81b110ba0ed2092c121027e007c0d8925b006215b4047825909ae049412f8c50824b023c00f81b104b2138c27484c7024a1d7c0908145027e1bac30a828906e635040ff428982421854047818518920de48e68d410f4247fa12fc9e917ad033e0678caa84b304840929271017a496c018801f03624a5c45987f3011e089e08080ee83ff133c105855c83eb0fa429641c1861604bc03b88f0831f002cad6840e827f55fc092c01f0362048492d8031067e05e4047410180de0e5200fc2af0f62048400e80ff0202023c00f8a2f14420c64945401f82420074089812513f601040e6801f059604fc2e7818f13ea027c428418f839a173c00e89fb0082026c0f381f5199601e410480ba827f048400e801f0596044c4fd81cd030a153c37481c1027e01e40f3825e803f1ec4090801d0226007c4fd8041039a0614047818f0a9e172437481c100f203440f38db51b36134c18c8cc0831f048414a87b1003a044c09289fb008207340a4818f063e34143d1907f03e9063e1d28294803f1cbc0928121003a27ec02080ff039a06140808113059e0b44164801f0afe063c19f81450836089c180418f811e0484097830b1a0a063c0fa94251441))) (q (ReplayFast.packedGroup 6 0x45641bd8c4c800311bc2c78001246d01ee2578491010e007c047800706261d3c8e4807a811f124404384af011e02fc3748087003e001c2578313016209a42dd8059091e0824026811b036615ba058c00706261d3c22e801d013a03fca01856e811f007c00394590921021e04387b5017d021e257808728d6001a043c7b5017e01ee003857319864f54455808f0add018e17e958880bb001c058806300ba02fc2b68cc3257606b4453405d80c60174058800700f607ec625407b810e01ec37480630b7a016435585cf046a314c4648bae810f1394058807b0dd2018c2de8059000e01740b9812702462ebc48483870186314c24086eb046a01bc0c7407b80c602c42de80590b6a1aac003812d00f605cc07f91b7035a1ffa03dc5bd00b2001c0ca8007023a068a031c0b10dde017404381d115f1017605880870ebe1bbc003814900f624f458082050d5a081c02e81db111a06942d28187018a192403c84eb0dfa018c46e40c58dd2082424f80c507da00820edc007029208140ed405d927624f400380b706f20e54081854115f61ba40fa805d1341081e0038b010ae605241028129817e0de427f407b81621bbc03d8057099e001c09686ef03ae01e409441fbada22e920edc0ff2516049c57d41738162001c0a4808703aa01ec62584e50d56076c37e81730c862ebc48483870186314c1f38481046a1bac2e5806f0015076e058800711a606b606d819785e22eba0b9c07b189616d435580b109ca001c043879d0d8a05ccb5b8195815e2ebc27283870fd24e7a0b9c007175e081cb6780c3029a120203dc007010e05240ea8007025a02c4377807b00f221dc094c8150d92314a08ec17d175e0e1c0da407b8dd2082403d80ff033a065c08e8173024e04a20b9c49f0b3a4b140b9875f081e2a242ae4173a58a09e4655411d80f603fc37783e900920ef40628129023a15441318995095232aa094c007139249544ed830725150476377811d08ce1284699846709420df40944147937e12f2094c6bb07c504763af8c22818b1d7c008814704f215741be8615283d01ee058875f111a07d410780c5034a0aa4add818707da008447e807a818b1bbc1bc83950d5a00a4019938901060aca058c087000e117425782690ae604b405880bf00b2123c08d888d025205cc3748209018a07d4406856f0d0a196c2d9899906a2147c25680b907b2050408e802082e7001c377854702e504a6003812d0dde04a403c881502e71b242c7412982fa1ab40d28599000e04b4257857308ba1ba410481f50ade1a14030899907b212b40a0821f023b09e4041840e823703fc0938007025a12bc2b9856f0d0a16cc97b8739112601e406d80c50b321ab486e40c5800e04b4b4181ad0b1e02f437590ce81631bbc13f409181fe4bdc093856e810f1bbc16f83d701030e9414a84ce80eb118c0ee4063900e21e421740618b664c9201fc03f07f5013639b850d0e9e425496b88f711ce01bc20f83d90c56100c2074025a89a04a4857946707e20132003c0c5000e041405f40078b7a0314003806300c201d431b8025023901d6062806300c218dc062806300c21d5c2c38075010242ac45987f309d201bc08c8e0924e60aa203ac0c500c60244030875706660c3c2c38075007225b408c8141257e087ca7c85eb1692328410c86c080eb04640588061061e01d4043898e80eb018429785bd0b6e22ac43a84e300de001c03a802515f502c6030809101622d6c57c831d00c20ccc09e830f12da047c04392911dc61982058c30f021e05844c7888d08c200f401f80b10e260a94a0f409180c201bc04590ab09d222cc3f98091061e01bc07880af010a2be49e38ba4810b021403f8343021d03a608d81a4812342ac45987f309d24ab203ac5690a220f6c39784310c861f02030c00700c204ec08c814103f6065403a807f010a024203ac19500c204ec0fd81410232001c03a8081010e0246010888d182603a203ac19502e6018409d81fb00ea423c454865b064e04640ed8091007a00e401f87690a6e02c407441db80be06540b98061027607ec03a908f1166217c19380070ebe306cb4c419580c201bc8dd9549045202bc85584e9290d05ce2bd811b2d8242bc6e18061027604f40a08173011621844468fec82e715ec8578dc30a26018409e875f1c12363c2ae413b864e435a030c5bd000e004c5f992bb00c103a6625809715f101d662c809715f5018e0628395000d0186b168ae6800f58b42de80070d86018413481190a5e06542b78491211e229c06d93c10841001e030845d000e045c247856f0b6e1584455887f2ae62b6c9978491095a12bc3429250800f018422e810f000e004409d84470ade423c455887f023255cc0ed8adb02e6124425784ad056e08a2030c45d00c255240578063091e043c1b68081095a13a491790aa80c71174030846f022e15bc08c80e880c301bcb16826908ba16f40b486c30a5e15bc84788b30fe6089c24780750f5e007c27680f100c202bc0314227ac5a16f4361852f0ade05a40378259010e089a12cc4e3211e22ac43a85610a220f6c39784310c86446a113c1192c5a16f4361852f09c615bc84788b30fe601bc22e808112da1b3210bc01f079e07fa074c1a7015e01bcb16826909c603a40618420818b03145458489042e004c5358141017e246411392bb146e) (q (ReplayFast.packedGroup 6 0x28c0769515013e185413290cd277a542c0fe80ef0bd6062c4c080531e6503be07685eb0c2a08bc3da819d05a62ad40ce950b277a027c86682b11f9a22e4848818d03a903b630a96870e3e0a62073cad905d62bca06fd2cf224e2bca064c54f0ab21042062c4df09d217d205fcc85283502c605880bf1de503064728000817f02c47878f451e46166c1388f411c7254c405f849b278502fe7ac8da104da3d5a058c0b11c7202fc74d8cbd01be36840f480b1155902fe0588e391e8a52dc13e8f5a8163027c687817a81530f9400f40918dd2173a043c34f000101ee79186dd1e510176afb800080631c348c9402f9d461c8400f401386a60d9c0004007879e007a000c007006201dc000805d002605c4194802f028a1d5c03c820b24e24b441d2917f189a167c31e402f80ba04fc0008007006201dc564807b017e00bc84288a701b6021a018c05d0f6200c2043c2f1166900c602e813f000e02fc0008013006205c450e80bd24e2001c05f84ed210a22cc3f980f1015e22ac8d6856d006200040a481d51592069c09692048063021c04888b30fe600c2048c9f3000d00c6003802f012206142b6831510be1f7c0ab814f025603fc9d18030812316f402e852f000e00bc18a8001029207540548329012240fc6bb40a98026001c5f6880915cd024618a81490eae0ca46bb8d05012100be017848f000e01ec05f8001095a01dc2ea802f016a123a048ce090e3a0232017c02f010f01ec05f402f800e15b466188b30fe6000425685eb00ee021c017924b01de039c00f84c7015e01a4048815b2b7502466798e6f072d021e003856d198622cc3f98001095a17ac03b814905f204dc2748d491bbe007c27986c6805f02f437086c6800301743d78007003e01ec05f9085115a2364459885f11524544276802f0b5e549436280870002163c3678420810f007c356837913061e6c1bd87811899000603d8007003e02fc84288ad11b213b4a9286c50b5e1ab445987f3115245442b6805d005e0cc43ab8001091e118c04388450f2a1cbc5cf832f0a9601e48fa8ca6810f02fc0038781189a4c141bd952304d100be02e802f003e021c009849106f2001c02e856d0b5e330c2768bd3115a0dec46c852f035e2fb2000c01300ba000424887af03a1000602e852f000215bc60981d10f7602fa000c05d0a5e0cc405a846f01224cc400080a9003e178430a84e5200e39ac80e83db065e0b44058950b02fd02c6003814d2b9e175405f40a980ba001c2b387bb017e138cb0888a910a630849f383db06b100062d880070ace02d4237805d0d46000435f40918b62001c2b3805d0a5e02d423780a9012202c435186bf0802000633987bb017e584447d88a907b6214c10581ff18260002058c0a900ba2aa430a87bb017e138c38f8db8815301741988007116a2aa430a80a90ce61eec129816d017d024672093c32835006e00d800d03be078c12b847a811f214c27180b08027004c017c7af00b9004e02e802f0f62004a017c08f003e0174134802f010f1ec405f402f800e13b494b88ab235a22cc3f98185025e00bc8db80ff010e0692017c05d000e13b494b88ab235a3d34256833b0a5e16bc0c2845d025e082c1968091005e03fc72481a5015e223c3a9877f0d8e1cf43758463081a051a017c05d041615bc2de8007252e22ac8d6856d0dbe054446f83d9005d024600384ed252e22ac8d68f4d095a0174196820b0a5e15bc19d88a90ada04bc24780910182054446f802f80de1cbc88e802e8183214c27680b1a7ce1474610409180ba14bc2b785bd07b24cc436f91dd0681023e00f800700f602fc009856d188a108203dc7b100bb001c03d809100ba02c4092801e80bb017403d808f0122001cb688b8e81230244058c7b5017e001c03d9387011d0246047807b000e0c642b9805d003e024457380b1003a04a2058c00700f60174047831901fe4a2c0938bec8123007c047807b000e004ca2c86e90122076c003807b011e004c00f94590dd2024449d80b109ca2be40d9810315f502c6047807b000e004ca2c86e9012202c457d8a7503664664296888111fe030457c40b18ae61cdc25987dc81230c644fd81cd003a02bc2e780ff098e054c40291ad0fde216407685910769023e02e807b000e276c5f980130616023c580801d013a03fc62c8baf0ace1762047c07b00ba2fcc047807b00ba2fcc3da8012811f007c092800681031bac1fe91a280bb020405f87b500ba007a040c07b000e15b40408cc3114e036c04781971601023e03d9387000d021e0578872810301ec043808100d2001c1ea83a5052a02fc2b69271017a06143af8cc3072a22cc037805b10be1fcc07380ef237e2b0c6a480af098e0c1c18c8b630112069496281c081030f540404087800e01ec0438c4b06320f541d282950c0602fa043c00707aa0e9414a80bf0ada49c405e847080f712bc03d805d003e1ed405f808704d206148f6808f01fe06744be930f0add023e03d808704d249c405e83a5030a12bc02e801f0f6a02fc9a388b30fe61d7c047848f012202bcb5b8443134656040b24091895e01ec02e801f0f6a02fc043826909c649c405e9175268d023e0d280af01da13a426b858f0dd64692043c4af00f6017400f87b5017e4d1c454865b012e024400380870d8a1b9c064858e810f001c0d0817d0b4e) (ReplayFast.packedGroup 6 0x1ae6eb8de919a201ac6f8827d1eee360a03dc71f003d019e24d806680d74f9474187170531019e6f68def1bd6108c14b404980920a5a02ac32b0001012617282e080273f248068fff0656021a007c047000211fc00981e3001e050c0a280f70aaa429c86d8caa808f004c0078143190a004c1a39481068e011c00785590aaa061400990b51b25004e009800f0246011ca5589d903be390469785f10bc6011c00786b9030a118c0d181b91425011e02a806700d634bc0c2807b038a01ac033804900aa003c2ad85590aaa153c0ef80471092168c2ad89a280f701240358067001e156c0dc80cb134501ae30a804880cf0154009c19d13ae07940094049801e050c0c28049033a275c80081c480930154a0d81650c3a01240078555030a0f7a02ac00f009206142aa80ab0b521a742aa84b88093003c0a1814501ee155402481e50cd606e465584a9214e0d72024c07b00d2003c2a7855b00aa06140e2806700f615542ac814b009227e4254835d0d3a4db4007854f0ab601540c281c5033a0734033807b0aaa15640a5804913f212a41ae869d0a8601ac311842907f20b4416582d9099d01ee02a800f0aaa01ec254835d0d3a227203dc18500aa0714033814b033a003c2aa89d9008e506c2a18d9301aa32b2033c055030a019c0e2406b801e156c2ac85550a9e061425288e3009212a41b589f91b26077c7204067833a185438f871500d21292032c1df127e390202ac00f037219ac0f18012801f460c02a800f266a460c84680550076496cb1f800f047e016c0ce80be801f019c032800e80cf460c02a805b24b600ec974963f174e0f9419684ce80cb460c02a805b24b600ec846963f033a08ac11880be801f460c02a805b001e077c067806524b6003c02a9183211a00ecb1f823b00b606740338713190a0592033c0552306423401d925b2c7e08ec0ef805b033a06148d88cbf004207b40b280a7158a11542d4810d0d81019692d800f00aa460c846803b2c7e06740c28113047600ec65f83cb02c9003e8468055230600ec92d963f049e067402d86150e3e34bc052800f170e46c202ac127211a06745d3918324b6061407f8123022601ac08e871f0e2a1c6c07681e3086a3214068806500ce044403d82c905620b041b2822504a6048400589a30aa6015425283d90f5e086c07a80791dea26b46da40f5949e03d4528412186ca0482088c185275a01ac08e9183211a067409380ed030a02946c98d1f0aa6268a076c71b0e2a1c7c0918d2f01da077c162800102224cc4311810d0942119c1ff809900ce002c090c54d1345044614b81110e6a0d2c1a482e51fa90476846812300d606740c28121023a34bc0b282cb0e021c344988255291504760909183211a06740c280a501ba150ca8d8d9321460472090c123230642340358127033a0a340b287130e1a0434a5a803480d742340ce9183030a01ac2cf8615051a506c1e5927502c901ae30a806a823b154c3d6406ba11a06745d39183030a04741e5806a823b05942a180a52a36428c07cc765099d03b64a58d2e81c713ac20740e1a76e000203dc0a501f228341608065039e364a02ac0a50e86364a029cd451a961bcc6a6404f89061e52022c5cf016213ac37440318c2a007c022804f01c600c46cc8de5199e1bcc37a8de300aa3782027c01f098e01140278ebd19e61bcc0298ebb136201560cc945c80a71bcc75d8eb52a2a3abc02a950f00a5015675a824300a709ac752404f803e03b437a86151d7100c602284c7003e13ac0908031009e1854794802f1a9a409ca8a8053003e353426386bf0792447c6e040538c36126c0cc87c6809f2e0400f84eb09b213940278323098e3ca4029809f29f61112029cd4d1f9e2e448a982431f620a1c029404faa2a18547e7901329f60f12018c045098e007c275812109ca13b426c86f30dea013ca8a80310116185402a8237065a092c1218d2917b216e4530831916ed0156a8a8c8d1f960a3c1bc85b880635454152950f2936543ca8a812129ce34a45e48bd5012206641098030809f048400f804f054a01ec017832300a6539c173405397920664a1d95070e59013e090808b0c2a00bc11b832d04960b9c5ec90070b720c645304045898e007c27584d909ca13b4027804500aa038408e86f30dea014c7448b811cd5014e0908053054a39a47188ce106460da4308863906aa2f245ea81052b76447c01d808d291e3822029c61500a639a208ec0e10c2a39b202ac05501db185475e4055803e013c02286f30dea015476982151d75015600f86f509d6013c0228055054a3ae430886bb072d015630a8eb900a7090c1ce86bb2835013e26386150cf5011602286151489011630a8d888057164c367834480370a440ce80530bd6084400d81e90462091408e826f13220b4c39486150e3e1c2c3c9802b1c7a01141ee87b50f1a075483f8108808b1bbc000837700520154879402b8072026c81780bb08c652bc03487da803700ac148819d00a604a430a85eb0e3e04ac14b8069008a006c05d809b07860a5c027823903da4cc483f92830a4a03b44b5412b804e040c034804507f63fb40df87452c25040e0bb81028253009c092c377000104760f4824505b9046e3d78614820706dc13940f18072547c97440ef83ca077c10e40ed84c6002a051c6ef0c29014e04f90cd277a)))) (q (q (ReplayFast.packedGroup 6 0x4c24d8035007207d4001829f18523334a4d83c9008e09e43d0907f02ea4412023c013001209dc208820b0825000e01180090026126c01a849303b207d40ed82090c3a000c646837704c9008e0098009004603d4023941b03f2082437a80f71919011e0048047004702cc00980090b2a12842a184a502ca03b42758467009603a401140478d2a4ef40c0403180ee019a009c01301460152009c05500ca07d40e0823908ca038c0568013158a30a405c94fb0e06345a009c0e300aa0194308805103f6004c01881c108ca002407a8fcd0089004e0328055036e061c11c81c108ca038c056861100a2076c0ec81f503f6011c004841301f21df43bb809501ea33347e480132a1e38fc9c18fcd29f6096c2c5873b078e093a04ac0550826038c023800909da13ac111832d012a3982071c05500ca08e40fa80e5001215242a88943158a351448980e281cb019402a861103ea07ec00481b7030e061406c810b239a13ac20a821f01e90196023803b00ab011c004815b024601a424e846506be53ec029c377004d011e0238053001201a409181b9093a11940e1800900d21274232859d00fa09ba023c05300d2049400484a504da011a029c27b00aa019405182390012014c554861705fe285c03ec11d03d5014e04f82390012014c0bd406580aa08e42758009094a0fa4a5480a3004700242a182d70046039496c8e6b0de639b202ac05500ca01f430881d903b6028c562826480fb390403e816480ab13ac0b580471aae20f45c886172a0e0f0402a811d04c9011e2f5823d008d05ae27584d909da002437f810b02d617ac00d824903ae009c102c3790ae105ae30881f503b605ac0e08493093613ac004812100aa081410c847904b253ec2a8840e84f700240518d4504f6333421581df0c2e07640ed826484f7028c004823904f6165211cc611047109ee04f8009014635140bd42778dd21042077c0ef041d03d637780f4814f1bbc05342758dde1412032c6ef00c9007e539801e8103020400f40f98dde03e2018c6ef006109ce3778dba84e30e8400f426f85aa007a136c299003d07fe0ff801e84431bbc110426b868e1d1a111c34704450146377805080031a7c0004269a62e0002133cea9000109964cd800084c3233c000425f88660002034c069003d09661ad800083230644000425787ba0002129c2a30001093e1a389ce84970d1c6c94243868e0ee2120c3470da908fe15e801e84731bbc35d42378dde3312117c3472cf9089e33f801e844b175c00041bd837a007a10ec6ef0da5086e55f8000842b1b9400f42139a5e007a104c6ef07a1081e3778336840b287c00041fd87a600020fdc6ef1c2907d6377893e83d74af40004005800a00020f4d2cb00010796326800083b71bbc98a41d98dde3b520e9c6ef0cad07464f1801e839f1f6c00f40eb803e03ac00041cb8dde34e20e2c3470c610706377919283031bbc0c041bf868e53320ddc6ef0f8d06e65ca801e836f1bbca2e41b3868e56020d7c01f08b600020d6c407000106ae975801e8347192c0004199a60600020cbd1e5000106561a38486831f565c000418d920e00020c5d457000105feabf800082fb4ebc0004177a3aa00020b9d213000105c61b8800082db466c000416b92d600020b1c791000105863c6800082bb1ad400f415b8e36007a0a9c715003d0536389801e82971c2c00f41478e12007a0a1c707003d04e6380801e826f1b9c00f412b8dc6007a094c6b7003d0496388801e82471c3400f41218316000208ec2b900010446158800082130e7c000402d868e00b2079c015001a4ba205bc119051502160938424808f006c940403b8d5a174a004c1d90012105c01d84990a2d00ee20b8543013e00ea004c047010a002437d8e6f010a1bec0c581a5058a4af2004c0b7003e02149de800908de125c04f8773224e542c866818b087a219c12086131a9e072c0ce8d02816f02149de800905e601a405b809f2a1643340c5843d1a862c7421387191a8d02de16b8275084e1c6449240858e264f92023c009008e125424c83b717fe021438780f305e502160238009004e12641e5818b0249011e0238165091a355c3aa40478012009c3c681248013011c6818009008e02dc0bd8499259d011e0048499016e00ec07d819d0212011c6ab848d017202142468162821302e4817805b2d3a1034abb92e881f708ac02f84aa810b17346ab8199107a3f343d1879f0a5627b431886a90355011e00480b70076126441e848d0ee6542c86685cd02123f342e881d48077111420b40098076173401d8009031606940b083dd03a90026004804702ca523420b4047aa3222d42a1400981f6000401d80b3010a04440088009111a4ba410483ef03aa128c02381bb07590446059808500760984a0f816502221c4c1e54111830a17340ea403b8166068ca2b81a71c363dc409c81850312507c01d805f02ba08fc162816b05f504361c68381068903de0e98e6c81eb1f9c9f282e281db1284252846721d2245c13d85f281d3020c04c40d5877e007a067c2670c1a24242c640cb8f461e9c9d385f113f102feb1581eb261d02ae07481d50345029e26285cd0a0d02961fe801e810f0e8c000406b88fe0002033cdd71bd2019c6d882771b06006c6cd40679bae01ac142871500d610dc1428dd70bd608f435f91c100cd) (q (ReplayFast.packedGroup 6 0xc0f9803f155616d45608a770e9e1a2c01e84d1000a003c02390ed15724664033c72f14062892023c005001e07cc01f8ac114ee1d3c34584d1125606140d280011572019c5b4403d83e600fc56084d1000a06142a6803d05fa2ae4023800f034a01a453b868b0e9e43b41304069800a0614023800f034a153c0e381f3007e134449581410499019e479885f19622992023c047074a0012023c005010e07cc01f8ac114ee1d3c345803d05fa2ae487684d0807b07cc01f84d1000a0614023803d03490196043854d04c1011e0f98085007f58b400240139b2e02ea002c00500d204fc001801303e600fc58f807d0006004c0f9803f163e32d40b9806724ae019201fc003002607cc03f807512de01c41ed84df00060e541bc803f008e414a038c00303e601c403f80750232004c04a93310436019c04b8ad301160e5204ac01306f2025204bc1350612579c0324095800607cc03f807512de04640098395022a022c74685eb2b5d01fe038801300fb58040324071800616d400981f3165e01c448e85131b86474c2bd96c10e5e01d41ba9179120a217c2cb807d15dd01d600191d30a26004c09083b1022901c6038800303e62cbc39b85650232004c1ba92a3120623fc482889b10fe217c2b196b904522bbc12e808b1b7a2b4a038c1f3165e1cdc2b2801302e62bbcb5c88f310be32c45714069800a01a4009807100064aec09f839117a101c60028c13002501a609f80690ad601d4038407d827a0c9c0d8811f1fda0faca954075a3a61cbc00984f903d101c6001807106f601a42b580132522170c45488b322a2217c03e841d060e0c5c04a807500260dcc1498119027a0ad403f86d0812b046400982dd0e5e45e203fc003058e4cc43af8303045617acad78ad080fb01c41bd811900fa04f4193821b032e0ad49eb407d800601a42b580132522170c459885f00eb000c8df8c13061a2bb2038c069002624349a340698006004c6098b2280cf000c0f98c1080cb000c0f98bcc802707cc009805f827e0032025c8ef2a4d004e0258013027e01ca009c04b0026019402f85b7114e036c9e0813f04010196001804b00aa000c009804b00ca370c1ec857b027607cc2d685b7114e22a406d885313a2048405580af289a42dc0de813f0bb5019600181f32522017c2db88a701b6274409f875f04a6058403885da80bf000c02ac13f0c0d012e001801303e61d8c2b5804b2522170c45380db00aa10249e089d10c021d7c129816100e2183a02ac003002615ac02592910b8622a427180552c360fca02ac0030026025c27180b10ad6012c94885c3114e036c3b189d100aa07cc0d140558006004c2b5804b2522170c45380db2782138c454961b0a7d012e00180970ad6045c8ad86270bbe1a04090401783fe0294375827101aa06ac0e8804a8027000c00b88a90c1a138c9f3872f23a6004c0994017800616dc306401380061834271852f05364f34454885318420d5c1ec83db00261632002c003000a07cc0ea801700aa08cc26d834509c616dc05888a701b64f04265813f034501560018017000a07cc0ea8055147a28cc27185b7016222cc42f805f027e094c5238cb11469017e0f981d501b228fc02dc07b1d21015600b8055257604fc53440558006005c0f981d5027e015427192bb155d01561c380c301621a9403d93c7273e01bc05780e6802f000c0f9813f1dad00160f9800514863d742684005802e138c0028233079a0d12002c017000a191c2db40178006136c51e8a5f06ea005a028c37502fd012e96485f8808f01ec805403d872a00de00180f0806b1acc014837702fd00360068334803f000c26d860d0812183c0668404801b000c00685f48027082c10b400d80b2066a004c2f9011a09e42084005821a0902001c0030bd6004c00480a300d2001439a823b04da084c00d87710006028c00285eb001201a40098735047608c413682130036004c2378eef1e8e3bf41408f42800b000c05185eb001209b4006823b000a020c1168003001209b4109801b01720ab2002c0090006028c13685eb001a08ec011800501e6007a011c1531b71007e03481f309d2134c1118121035e0812006c003014601a400980090019001600180a300d2004c004826d000a003614b81530205001600185eb00fe08ec122800904da435c087801b0425000e0018069002600249628035001a007c3b78377000a017c011943b093a167421e842b0642108c3a44023802604a40ae8139133e08fc1b1807c800b04840028cab23f64ba200fc009000601a4962801f01ba007c004800300d2004c01791270949007e004800300d2004c01a800d003e032496281f3004600bc25292f317221ea43d2902f01f60ea4060826b01be1aa41814023800601a40098009001a00d49628037291a00f411580830132087c4b684930a32008c131875d0256190201bc00300d2004c004846f1852526c1098ccd027200dc1bb812102c2441201bd00b00663df48098211006d0036004800300d2004c01a846f002a078400681df03c620f40598c2929362dcc14f84930dda02dc046821101de4e0c11687a3201611040fb4023801216a43c481ce803f0024001806908c6127c05c801f039e004c064807500b6079c4b681130575000e01180090026000c01780470f5206b2023c03b0007008ca8a80230012) (ReplayFast.packedGroup 6 0xdca9e80bf0a75002e001801703e604fc00685f50016549c07093bd0101002e00181f3002e0e9c09f800d033617d435980b5000e1cbc00288ff120221fc417909500da05c4111965a800304fc00180070e5e07cc00b819b000a0064036909511d245442fa800b0a7600340c295270002565200cc003002e07cc005853b0a2600340c285f5000e0ec401a400b8006005c0f9819b0bea00140a4800b00da1a2c00c8635040600c200cc0070e5e001484a874f11ee0f6447489a90152008a005c1f302fe088c0134007802e00140f9800b003e14ec00c863500ee00a400383a524e205fc09f800f033600f439b8e071bfe0d2c0d98dd4800f000c01480050016005c0f980190c6a01dc00f853b0bea05240ea800d000e0be46cf402983e6002c00b806d000a006431a8077003e14ec09f890f0335006600b81f30016017c001801703e6002c00f853b0bea1acc05a813f03361cdca9e80a9005e0e9c0b8874d04b6088c2b88fe9005202940988018805f000c00b81f3001617d405a86b3003e14ec39b953d000a0524036868b121e1d3c84a88f700de23a41ec8023852e131cb0d401f800a008c00f807900c5008e00183072cd1007e0938003002e07cc00585f5000a14cc8cc83d905fa031421688811841002e005801f0006001403c80170bf61804a358054803f002c00f800500f217ea00fc005001615b42d785c311661fcc45380db003e49c405e8d48803f000c00b8409000a052400f860d2c9203aa005c003000a15b400b85af0b86229c06d81f30016064c2718081026e168c011860100ba4c1420489d10c19008e001813f002e002c2718607000a15b42d785c3115621fc93f8063033d002e0178185027e008c93891ed006600fc09b87a10296050c09c800b02ca06fc0b8400b800612ec81790eb08f21544005403f805e008c93880bd074a003c002856d0b5e170c45987f3260a471cb5b4033874a003c93881f3014a053403d814703463ed48d8930503665adc5c88bdf018d008e0018023027e00142b680170b5e170c45482010c024f9c00b873700c614fa017c005029207cc0174023827e00140a481f3004600be0ea80b1014a036402d80170cf1008e0018005002e16bc01180ff001e46bc1bd808700e60a0c30340238006008cb09804b000a15b42d785c3115621fc8d68f4d007e061416f805102c2021c070806b21f600bc01982bf04a901460019613000600142b680170b5e170c45591ad025e22a4029806f25860544303808f0a4d008e002856d002e16bc2e188ab10fe46b47a6803f030a04bc16f88a7107e052416e82db060e080c153908100de0144128802f048601ec011402f83ca000403d802e80a30b7c0f882ef05d21d3c1bd807321f60e240b0404b800a15b400b85af0b8622ac8d68f4d10fe13c493f8500807f005c0028643015248e427840338006584c9988e83000a15b400b85af0b8622ac8d6806f2d0e4b0c2738526800f082c0038d3a805f000c0ad801b044e08ec9988296802f005c017803f06e600060fe8000805f000c00b852f009600bc002814903e60144941872f00660c6418a86af171605fc2b688308067000c00b804b00a24a0c3a2899103e600bc0028149017e00cc2898f35000208bc3054001800a05240f981d5017e021c0004051802e14bc0f9802f000a05240258203007e075401e8026807f00fc00b404b824e005a017c003002e144c002814903e600fc0ea8185017e006c12b8293007200dc05d82fd015241fcac495650f420ec41f7802e807f000c002814903e602fc0c795950526062438e80ba802f005c002814903e600fc09f898b009607cc5f08005025e0c2c1c18100809700fc0bc8004807f04fc001803f002e07cc6138c13182900fe0288017000a05240f9813f131600fc02b89f31166217c0258b4325a605fa02bc00503e62e2c18a8077009621648d68157029e04b407f8b2f17c200140a4825f074a0dfc01e8df2807f000c09f801703e6015c65a803f17c200140a481f31e3a07540bf83a508ed015e00186b1000a07cc0a4813f13164c741bd805703aa3c740a5875f02a60eac766405780060dec00289f31166217c19281f3029204fc4c58017028a003c15a86d102221c949b886a3006a2f42025d0f7000900fe0a98114802f0e54001801700de001418c82570f0e47c43a5819e807b00140a482f924e23cbcb1f89ef01023ed200bc0050632180c0018005029207cc0ea805700de1d8c4b791f1121e05fc5774013830a06742649382800b04fc00181f3007e00f405f80050026005c26d84e300ce1cbc5a0958907b2012c0324067800600fc00984d5002e589426d4047a7ce22a201ec003002e004c01f84db0b5a138c26a856b0b8222a4b0d855e8027005c002803d228a02dc134837501a60c1c001800526420724513809b002500f600b8c13000604fc52f8003002e2abc9a388b310be4dc43ad817f14e1005e09f8017008e00f40f9803f1256001400185130ebe0e9426092712226003cb5b8361289a346a00bc003000a011c0a2803d03e600fc5608aab09a224ac55c873700ce0e4c47c89030ebe0e949388159113602f4444834d07b2005c55984cd10da50b420186c50db5019e02381710009011e0028047010e000c0f9803f155616d45608a770e9e1a2c01e84d121da2ae40339588808f))) (q (ReplayFast.packedGroup 6 0x261c408806f11b21c8c3218018801f021400d400b800200342de80070352041403d8201005e01e44c38072800f0034009800f000e05fc14e40078002000c00a8027046a1ba4009800f0672048408282330626001c0058071002e04cc6b9804c800f0004082801304660ce41898003002a009c11a86e900ee35c4824804d000e562c14d40158026003c19c8105046605fc027829c801f00040828013067208cc00785750dd201ac00b4013820a000c00e89fb039a4acc07f80af002a049c00080130a4e011c04540138002004c035855e8027000403c805b0a7e0c4c3a7807c801f000419c8105046615cc312800300ee16d43c3800f002e04cc035879500c208d4375890107b2104446c864300c5003e00085b52aca5b04ac5873f07b21cbc4df80270f2a240c47f888500a2008423e4003801e000c0008047001a16f402c85db00be01ca007c00d030a00744fd81cd0082003c01187a3003e10fc00985550ab20284058401f801a007400780230f521e9c0e689fb23c2026c04e80d722263454006801d04ce4acc07f810500561e1c016801f0b02176c9f185c4805b000402380732a960fca011c001003a003c13392b313f6010401381cd030a15242a785750dd210fc05580a9205e026c089824b0f461ea404a85dd0bca17b422a80990e760194024834f206a40dc02590328043115c059401b8002009cae780010036020200bc0010a4e121414d4015846a0242000c00500021ec401b8021020a008c00b802d007a00ec0bf8035212a239c06d8014805b1ec401b8031003a027495980ff007e508c01a401780021ec401b810500460c4c01a92b302fe00f43cc8016804b060c1c6806680431cbc39b958b007d0006019800d0a5e00fc2b08001006a020c0bf4015a782005a000c033004a27c445380db002e00049e0803c800300cc006802513e21d4c45688d9010a000402b80118d8a05b2004c0470891001e0038247059a02145544007859a022400880070b9a0b3c0d34007810a0024008808913f6390400a82cf064a0664003802d038a029200ac7a1059e0664154819480230b3c00482cd010a2aa400d824500a605da005c61900ba144c03640098ef6002404481050406014c0bf40098ef6002c00480870ebe080a005c16f01260222004c5eb011e00240af816702d2025c01c82cd0586002c704896d01fa008404f80851721002e2d093128013025c01c877b04063cbc7b4808d29e60b3c16185510a2616742d08011002a0c14005800903421ea40534097859a025a059c235020d025e2f5809680770214000c03b0001000e0008003019d02c600180ca814f000400180a6815b511400040ab8002000c13a402b80560002022c045000102a600183fa814b191400040a38146000204cc2730001025e00080030441025600193a6811f0004001823681171fac0004089843a0002043c20700010216001904d0001020e35e800081030834000407fa5ce000203ec155000101ee001868c80ef000c341800080eb000400181d280e3000400181ca80db000400181ba80d74d04000406980064cc2033c1b500010196849800080c7236c000405f9192000202ec0031d19016e44a800080af549400040558f3a0002028d49d0001013ea2c800080971bc400040478d56000201fc003033d00f6001860c806f000c303403580061802019c0030be900c600185de805f1374000402989c20002013c4e50001009627680008047000c26d401f8d9e000200cc6fd0001005e0018408801b104c00040078002000c27284ed209a13ac26c84c7000a17d4307810501221ba43d8803b09b60734303812102c218340be85bb0c020c4c026819f004a2604987846b017500160018001209a0a82000c005000e1cbc000856d05ee0034002814903e600640ea818e801b000c00c8017003e0034306401f800200142b680070e5e0bdc0018001000a15b466188a701b6005c00f837b1492030c0068408803f05840018001000a15b400f819f002e08941f98c7b022214fa00fc003000200142b68cc3115621fc0a481f300320754003872f002e237c07f9215044a0444006860124fe015200cc13f000e1cbc00c80010046007c023908e8047000c00280010032423c455887f000e1cbc00b8607212a180400280010ada001c39782f702e1007e00180190a36000400280070e5e237c07f820f211e22ac8d6887f06820f6400b81f3098e03140c984e30c0e007c84a80a90c020a5c0a0808301120344010846b03b9007e0018005000e1cbc00b86070636188200cc003000a000400b81f30032064c94b88a910a6007c2e28357033d007e00281f3030a001c0a48513017e1d14aca801f00060614003801b07625414554401f8006001c0f980050002005c0c99297115621fc454872f27ce000c00380050e5e005c30390950c02000c0c29595000e07cc0028149017e144c000856d0e5e006c17b83b1155204240c640198006061400280010ada001c3978017001a177c303819f0e8a1cfc2d785c3115621fc8d690950636180431082150bf211a44c082f702c5003600080070e5e587c2db400b80064f12000c003002e07cc2fa80070e5e001405a85b50d6604fc0cd800d0002002c0c9857127ce11643a688e9009e42543c0819100d90006001801703e617d435980b50002001c39780050292) (q (ReplayFast.packedGroup 3 0xcec1969119058e07aa005c001010a40741ed820b15521d040f689372431002600080850011001e04280070316048400381a10002058405780070b5a16dc4548853008e02b468984572705001e00080070013028c03f4007800216dc4548853005202bc00383d900ea11ca003c19d015e000ca978007001201d408d92188013000400187530b6e22b446c88b30fe600a41f9939f0536004402a4007800202bc2db88a900521cbc00440038002000c00393790019000e006800b000e06a400185bd020a01ec0078235002605fa007c001008a011c0074013804a01ca005c0010402001c001800d008e002c01380732782) (ReplayFast.packedGroup 1 0x50076028c000800700061ec40048085008e14bc29d87531552352c0348043203a0f6c105800b03de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39951 : (runProg 6 (evenMask 217) (s39951,get4 s39951 0) p39951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h62 h64 h78 h87 h90 h94 h110 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z7639 u24 24),(R u1 Z3 1)⟩,⟨Z971,Z4598,Z971,Z971⟩,⟨Z1782,Z5669,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z6856,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3674,Z176,Z176⟩,⟨(R (R u22 Z1118 22) u24 24),Z5004,(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨Z1966,Z5775,Z1966,Z1966⟩,⟨Z2679,Z7012,Z2679,Z2679⟩⟩,⟨⟨Z463,Z3877,Z463,Z463⟩,⟨Z1410,Z5265,Z1410,Z1410⟩,⟨Z2092,(R Z6242 u16 16),Z2092,Z2092⟩,⟨(R u128 Z2868 128),(R Z7317 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4400 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,Z5399,Z1575,Z1575⟩,⟨(R u107 Z2275 107),(R Z6719 u24 24),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3105,(R Z7427 u24 24),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7674 u24 24),(R u65 Z34 65)⟩,⟨Z1004,Z4678,Z1004,Z1004⟩,⟨Z1847,Z5694,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R Z6892 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5024,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R Z1993 u110 110),Z5807,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2731,(R Z7065 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u90 Z501 90),Z4084,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1437 u26 26),Z5288,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2177,(R Z6354 u24 24),Z2177,Z2177⟩,⟨Z2889,(R (R Z7336 u16 16) u24 24),Z2889,Z2889⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4484,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u127 Z1611 127),(R Z5532 u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2324 109),(R Z6773 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u127 Z3239 127) 128),Z7479,(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7737 u94 94),(R u65 Z66 65)⟩,⟨Z1030,Z4931,Z1030,Z1030⟩,⟨Z1878,Z5722,Z1878,Z1878⟩,⟨Z2626,Z6933,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z305 8),Z3795,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1336 90),Z5048,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2046 u111 111),Z5847,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7140 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4214,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1458,(R Z5336 u87 87),Z1458,Z1458⟩,⟨(R u43 Z2222 43),(R (R Z6458 u24 24) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2987 90),(R (R Z7362 u16 16) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z772 u111 111),Z4522,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u128 Z1661 128),(R Z5553 u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2457 u16 16),Z6800,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3310 128),(R Z7568 u24 24),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7787 u94 94),(R u65 Z118 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z4972 u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1913,Z5753,Z1913,Z1913⟩,⟨Z2662,(R (R Z6973 u24 24) u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z357 8),Z3842,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1361,(R Z5229 u87 87),Z1361,Z1361⟩,⟨Z2063,(R Z6054 u24 24),Z2063,Z2063⟩,⟨Z2816,(R Z7215 u24 24),Z2816,Z2816⟩⟩,⟨⟨Z602,Z4278,Z602,Z602⟩,⟨Z1507,Z5369,Z1507,Z1507⟩,⟨(R u43 Z2243 43),(R Z6586 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R Z7393 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R Z5578 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R Z6824 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7599 u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R (R Z7652 u24 24) u94 94),(R u65 Z20 65)⟩,⟨(R Z984 u87 87),Z4603,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1802 43),Z5675,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z6863,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z183,Z3682,Z183,Z183⟩,⟨Z1161,Z5008,Z1161,Z1161⟩,⟨Z1970,Z5783,Z1970,Z1970⟩,⟨(R u49 Z2687 49),Z7027,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3962,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1418,Z5271,Z1418,Z1418⟩,⟨(R Z2100 u72 72),(R Z6262 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2874 128),(R (R Z7323 u16 16) u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4408 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,Z5408,Z1583,Z1583⟩,⟨Z2294,(R Z6736 u24 24),Z2294,Z2294⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7431 u24 24),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7682 u24 24),(R u1 Z38 1)⟩,⟨Z1017,Z4694,Z1017,Z1017⟩,⟨Z1856,Z5702,Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6908 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1275 u26 26),Z5030,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2006,Z5818,Z2006,Z2006⟩,⟨(R u62 Z2745 62),Z7078,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u90 Z505 90),Z4100,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1443 90),Z5299,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2201,Z6406,Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R (R Z7340 u16 16) u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,Z4494,Z724,Z724⟩,⟨Z1625,(R Z5536 u87 87),Z1625,Z1625⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6777 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7497,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7755,(R u65 Z70 65)⟩,⟨Z1034,(R Z4938 u87 87),Z1034,Z1034⟩,⟨Z1883,Z5728,Z1883,Z1883⟩,⟨Z2645,Z6940,Z2645,Z2645⟩⟩,⟨⟨Z315,Z3818,Z315,Z315⟩,⟨(R u90 Z1343 90),Z5197,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2051,Z5863,Z2051,Z2051⟩,⟨Z2791,Z7150,Z2791,Z2791⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨Z1467,Z5354,Z1467,Z1467⟩,⟨(R u107 Z2226 107),(R Z6477 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,(R (R Z7366 u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z804 78),Z4530,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u128 Z1671 128),(R Z5559 u87 87),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2478 128),Z6808,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3319,(R Z7572 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7797,(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),(R Z4976 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),Z5757,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2667,(R Z6977 u24 24),Z2667,Z2667⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3859,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1381,Z5248,Z1381,Z1381⟩,⟨(R u8 Z2067 8),Z6074,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u127 Z2827 127),(R Z7261 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z608,Z4300,Z608,Z608⟩,⟨(R Z1514 u94 94),Z5375,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2247 43),Z6637,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,Z7406,Z3067,Z3067⟩⟩,⟨⟨(R Z907 u26 26),Z4564,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1768,Z5655,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6839 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R Z7603 u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R (R Z7656 u24 24) u94 94),(R u65 Z24 65)⟩,⟨Z989,Z4628,Z989,Z989⟩,⟨(R u107 Z1819 107),Z5682,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3688,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1165,Z5014,Z1165,Z1165⟩,⟨Z1976,Z5792,Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R (R Z7056 u16 16) u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4067 u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1422,Z5277,Z1422,Z1422⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6274 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2879,(R Z7327 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u109 Z660 109),Z4471,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1594 u63 63),(R Z5522 u87 87),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2306 45),(R Z6748 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3151 109),Z7449,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,Z7708,(R u1 Z42 1)⟩,⟨Z1021,Z4712,Z1021,Z1021⟩,⟨Z1863,Z5711,Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R (R Z6920 u16 16) u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3763,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1281 90),Z5036,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2021,Z5825,Z2021,Z2021⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z7098 u94 94),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u43 Z525 43),Z4108,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1448,Z5307,Z1448,Z1448⟩,⟨Z2205,Z6422,Z2205,Z2205⟩,⟨(R u62 Z2947 62),(R Z7345 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4504,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5542 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z6783,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7509 u24 24),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3610,(R Z7772 u94 94),(R u1 Z89 1)⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨Z1887,Z5734,Z1887,Z1887⟩,⟨Z2649,(R Z6950 u94 94),Z2649,Z2649⟩⟩,⟨⟨Z344,Z3825,Z344,Z344⟩,⟨(R u90 Z1353 90),Z5202,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2055,Z5990,Z2055,Z2055⟩,⟨Z2806,Z7161,Z2806,Z2806⟩⟩,⟨⟨(R Z587 u16 16),Z4238,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1472,Z5358,Z1472,Z1472⟩,⟨(R u107 Z2232 107),(R Z6498 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3028 107),(R Z7372 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z816 78),Z4537,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5563 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z6813,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,(R Z7576 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3651,Z7805,(R u8 Z146 8)⟩,⟨(R u22 Z1103 22),Z4994,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1949,Z5763,Z1949,Z1949⟩,⟨Z2671,(R Z6983 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3863,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1385,Z5254,Z1385,Z1385⟩,⟨Z2077,Z6118,Z2077,Z2077⟩,⟨Z2841,(R Z7299 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z612,(R Z4382 u87 87),Z612,Z612⟩,⟨Z1518,Z5379,Z1518,Z1518⟩,⟨(R u43 Z2251 43),Z6659,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3077 u64 64),Z7415,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z936,Z4570,Z936,Z936⟩,⟨Z1772,Z5659,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6844,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3397,Z7618,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7667 u24 24),(R u65 Z28 65)⟩,⟨Z997,Z4652,Z997,Z997⟩,⟨Z1833,Z5688,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6876,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1245,Z5018,Z1245,Z1245⟩,⟨Z1985,Z5798,Z1985,Z1985⟩,⟨(R u113 Z2719 113),(R Z7060 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4078,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1432,Z5281,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6302 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2883 128),(R (R Z7332 u16 16) u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u78 Z699 78),Z4475,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1604,(R Z5526 u87 87),Z1604,Z1604⟩,⟨(R u45 Z2311 45),(R (R Z6767 u16 16) u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7457 u94 94),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R Z7733 u94 94),(R u65 Z62 65)⟩,⟨Z1026,Z4927,Z1026,Z1026⟩,⟨Z1874,Z5718,Z1874,Z1874⟩,⟨(R u113 Z2605 113),(R Z6926 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3773,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1287 90),Z5042,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2035,Z5838,Z2035,Z2035⟩,⟨(R Z2781 u126 126),(R Z7113 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4208,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1453 90),(R Z5331 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2214 43),Z6438,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2963 62),(R Z7356 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z755,Z4516,Z755,Z755⟩,⟨Z1656,(R Z5546 u87 87),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6789,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7533 u94 94),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R Z7779 u94 94),(R u1 Z104 1)⟩,⟨Z1042,(R Z4968 u87 87),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z5740,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2653,Z6965,Z2653,Z2653⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3829,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1357 90),(R Z5223 u87 87),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u8 Z2059 8),Z6022,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2811 u63 63),(R (R Z7176 u16 16) u24 24),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4260 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,Z5364,Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z6554,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7383 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4541,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z5569 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R Z6820 u24 24) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z7588 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3658,Z7833,(R u8 Z159 8)⟩,⟨(R u22 Z1113 22),Z4998,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨Z2675,(R Z7003 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5260,Z1397,Z1397⟩,⟨Z2083,(R Z6186 u24 24),Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7308 u16 16) u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z616,(R Z4392 u87 87),Z616,Z616⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5392,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u107 Z2271 107),Z6690,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 Z3090 128),Z7420,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z959,Z4576,Z959,Z959⟩,⟨Z1778,Z5665,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6851 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,Z7628,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R (R Z7643 u24 24) u94 94),(R u1 Z9 1)⟩,⟨Z972,Z4600,Z972,Z972⟩,⟨Z1784,Z5672,Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z177,Z3675,Z177,Z177⟩,⟨(R (R u22 Z1119 22) u24 24),Z5005,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1967,Z5776,Z1967,Z1967⟩,⟨Z2680,Z7018,Z2680,Z2680⟩⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨(R Z2097 u72 72),(R (R Z6246 u16 16) u24 24),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2869,(R (R Z7320 u16 16) u24 24),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),(R Z4402 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,Z5403,Z1577,Z1577⟩,⟨(R u107 Z2276 107),Z6721,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7428 u24 24),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7675 u24 24),Z35⟩,⟨Z1005,Z4680,Z1005,Z1005⟩,⟨Z1849,Z5695,Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6897,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5025,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z1994 u110 110),Z5808,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2734,Z7069,Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4086,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),Z5289,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2178,(R Z6366 u94 94),Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R (R Z7337 u16 16) u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4488,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u127 Z1614 127),(R Z5533 u87 87),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 Z2325 109),(R Z6774 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u127 Z3241 127) 128),Z7483,(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R Z7738 u94 94),(R u65 Z67 65)⟩,⟨Z1031,Z4932,Z1031,Z1031⟩,⟨Z1879,Z5725,Z1879,Z1879⟩,⟨Z2628,(R Z6934 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z308 8),Z3797,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1337 90),Z5051,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2047 u111 111),Z5853,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7141 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4216,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1459,(R Z5337 u87 87),Z1459,Z1459⟩,⟨(R u43 Z2223 43),(R Z6466 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2988 90),(R (R Z7363 u16 16) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z773 u111 111),Z4524,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1668,(R Z5554 u87 87),Z1668,Z1668⟩,⟨(R (R Z2458 u16 16) u64 64),Z6801,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 (R Z3316 u126 126) 128),(R (R Z7569 u24 24) u94 94),(R u128 (R Z3316 u126 126) 128),(R u128 (R Z3316 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7788 u94 94),(R u65 Z125 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z4973 u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u109 Z1918 109),Z5754,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2663,(R Z6974 u24 24),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z360 8),Z3847,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1362,(R Z5230 u87 87),Z1362,Z1362⟩,⟨(R u8 Z2064 8),Z6058,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u127 Z2818 127),(R Z7218 u94 94),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z603,Z4288,Z603,Z603⟩,⟨Z1509,Z5370,Z1509,Z1509⟩,⟨(R u43 Z2244 43),(R Z6590 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,(R Z7399 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R Z5581 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z6825 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7600 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z7653 u24 24) u94 94),(R u65 Z21 65)⟩,⟨(R Z985 u87 87),Z4604,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1807,Z5676,Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z6865,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z187,Z3683,Z187,Z187⟩,⟨Z1162,Z5009,Z1162,Z1162⟩,⟨Z1972,Z5789,Z1972,Z1972⟩,⟨(R u49 Z2688 49),Z7031,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4056,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,Z5272,Z1419,Z1419⟩,⟨(R Z2101 u72 72),(R Z6265 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2875 128),(R Z7324 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4412 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,Z5409,Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R Z6739 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7432 u24 24),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,(R Z7683 u24 24),(R u1 Z39 1)⟩,⟨Z1018,Z4696,Z1018,Z1018⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u49 Z2578 49),(R Z6917 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u26 26),Z5031,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2017,Z5819,Z2017,Z2017⟩,⟨(R u62 Z2748 62),(R Z7083 u24 24),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,⟨Z1444,Z5300,Z1444,Z1444⟩,⟨(R Z2202 u110 110),Z6410,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2937 113),(R (R Z7341 u16 16) u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z741,Z4496,Z741,Z741⟩,⟨Z1626,(R Z5537 u87 87),Z1626,Z1626⟩,⟨(R u45 Z2330 45),Z6779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3250 127),(R (R Z7503 u24 24) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7757,(R u65 Z71 65)⟩,⟨Z1035,Z4940,Z1035,Z1035⟩,⟨Z1884,Z5729,Z1884,Z1884⟩,⟨Z2646,Z6941,Z2646,Z2646⟩⟩,⟨⟨Z318,Z3821,Z318,Z318⟩,⟨(R u90 Z1347 90),Z5198,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2052,(R Z5966 u16 16),Z2052,Z2052⟩,⟨Z2793,Z7152,Z2793,Z2793⟩⟩,⟨⟨Z573,Z4232,Z573,Z573⟩,⟨Z1468,Z5355,Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R Z6478 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R (R Z7367 u16 16) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z806 78),Z4532,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1672 u94 94),(R Z5560 u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u128 Z2480 128),(R Z6809 u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3320,(R Z7573 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7798,(R u65 Z130 65)⟩,⟨(R u22 Z1100 22),Z4991,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1931 109),Z5758,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2668,(R Z6978 u24 24),Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3860,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1382,Z5249,Z1382,Z1382⟩,⟨(R u8 Z2068 8),Z6078,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u127 Z2830 127),(R Z7294 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z609,(R Z4376 u87 87),Z609,Z609⟩,⟨(R Z1515 u94 94),Z5376,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2248 43),Z6638,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),(R Z7411 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),Z4566,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1769,Z5656,Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6841,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,Z7608,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R (R Z7657 u24 24) u94 94),(R u65 Z25 65)⟩,⟨Z991,Z4632,Z991,Z991⟩,⟨(R u107 Z1827 107),Z5683,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3707,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1166,Z5015,Z1166,Z1166⟩,⟨Z1979,Z5793,Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z7057 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4068 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1423,Z5278,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2880 128),(R Z7328 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4472,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R Z5523 u87 87),Z1599,Z1599⟩,⟨(R u45 Z2308 45),Z6758,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 Z3176 62),(R Z7453 u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z7718,(R u1 Z43 1)⟩,⟨Z1022,(R Z4923 u87 87),Z1022,Z1022⟩,⟨Z1866,Z5712,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z6922 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3764,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1283 90),Z5037,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2025,Z5828,Z2025,Z2025⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7103,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u43 Z530 43),Z4112,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1449,(R Z5328 u87 87),Z1449,Z1449⟩,⟨(R Z2206 u110 110),Z6426,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u62 Z2952 62),(R Z7349 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z749 u16 16),Z4513,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5543 u87 87),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6784 u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z7522 u94 94),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z7776 u94 94),(R u1 Z91 1)⟩,⟨Z1039,Z4948,Z1039,Z1039⟩,⟨Z1888,Z5735,Z1888,Z1888⟩,⟨Z2650,(R Z6959 u24 24),Z2650,Z2650⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3826,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5203,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2056 8),(R Z5994 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2808 u63 63),Z7163,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4240,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,Z5359,Z1477,Z1477⟩,⟨(R u107 Z2233 107),Z6518,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7373 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u78 Z819 78),Z4538,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5566 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),Z6814,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,(R Z7579 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3653,Z7819,(R u8 Z152 8)⟩,⟨(R u22 Z1104 22),Z4995,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1950,Z5764,Z1950,Z1950⟩,⟨Z2672,(R Z6992 u94 94),Z2672,Z2672⟩⟩,⟨⟨Z406,Z3864,Z406,Z406⟩,⟨Z1387,Z5255,Z1387,Z1387⟩,⟨Z2078,(R Z6122 u24 24),Z2078,Z2078⟩,⟨Z2843,(R Z7301 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z613,(R Z4384 u87 87),Z613,Z613⟩,⟨(R u22 Z1521 22),Z5384,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2252 43),Z6667,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3078 u64 64),Z7417,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z941,Z4571,Z941,Z941⟩,⟨Z1774,Z5660,Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z6848 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7668 u24 24),(R u65 Z29 65)⟩,⟨Z998,Z4656,Z998,Z998⟩,⟨Z1837,Z5689,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6886,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5021,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z1988,Z5799,Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R Z7062 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4079,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1433,Z5282,Z1433,Z1433⟩,⟨Z2155,(R Z6314 u94 94),Z2155,Z2155⟩,⟨(R u128 Z2884 128),(R (R Z7333 u16 16) u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u78 Z702 78),Z4476,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u127 Z1605 127),(R Z5527 u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2312 45),(R Z6769 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7458 u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R Z7734 u94 94),(R u65 Z63 65)⟩,⟨Z1027,Z4928,Z1027,Z1027⟩,⟨Z1875,Z5719,Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z6927 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3774,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1290 90),Z5043,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2038,Z5839,Z2038,Z2038⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7114 u24 24),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4209,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1454 90),(R Z5333 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2216 43),Z6442,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2970 u26 26),(R Z7358 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z758,Z4517,Z758,Z758⟩,⟨(R u128 Z1658 128),(R Z5547 u87 87),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6794 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 Z3307 128),(R Z7534 u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R Z7782 u94 94),(R u65 Z115 65)⟩,⟨(R u22 Z1044 22),(R Z4969 u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u45 Z1898 45),Z5743,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2654,Z6967,Z2654,Z2654⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3830,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5224 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2060,Z6042,Z2060,Z2060⟩,⟨(R Z2812 u63 63),(R (R Z7179 u16 16) u94 94),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z596,Z4266,Z596,Z596⟩,⟨Z1504,Z5365,Z1504,Z1504⟩,⟨(R u107 Z2240 107),Z6558,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),(R Z7384 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4542,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,(R Z5572 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6821 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z7593,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3665,Z7838,(R u8 Z160 8)⟩,⟨(R u22 Z1114 22),Z4999,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1962,Z5770,Z1962,Z1962⟩,⟨Z2676,(R Z7004 u94 94),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,Z5262,Z1407,Z1407⟩,⟨Z2086,(R Z6198 u94 94),Z2086,Z2086⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7310 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z617,(R Z4394 u87 87),Z617,Z617⟩,⟨Z1572,Z5393,Z1572,Z1572⟩,⟨(R u107 Z2272 107),Z6694,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3091 128),(R Z7424 u24 24),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z960,Z4578,Z960,Z960⟩,⟨Z1779,Z5666,Z1779,Z1779⟩,⟨Z2522,(R Z6852 u94 94),Z2522,Z2522⟩,⟨Z3418,(R (R Z7634 u24 24) u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R Z7646 u24 24),(R u1 Z18 1)⟩,⟨Z982,Z4601,Z982,Z982⟩,⟨(R u43 Z1789 43),Z5673,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z181,Z3677,Z181,Z181⟩,⟨Z1159,Z5006,Z1159,Z1159⟩,⟨Z1968,Z5779,Z1968,Z1968⟩,⟨Z2681,Z7023,Z2681,Z2681⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3879,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1412,Z5269,Z1412,Z1412⟩,⟨(R Z2098 u72 72),(R Z6254 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,(R Z7321 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4404 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,Z5404,Z1578,Z1578⟩,⟨(R u107 Z2277 107),(R Z6722 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7429 u24 24),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R Z7678 u24 24),(R u1 Z36 1)⟩,⟨Z1009,Z4682,Z1009,Z1009⟩,⟨Z1850,Z5698,Z1850,Z1850⟩,⟨Z2574,Z6898,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5026,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z1995 u110 110),Z5811,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u62 Z2736 62),(R Z7070 u24 24),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u78 Z503 78),Z4088,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1441 90),Z5294,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2195,Z6386,Z2195,Z2195⟩,⟨Z2916,(R (R Z7338 u16 16) u24 24),Z2916,Z2916⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4490,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u127 Z1617 127),(R Z5534 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u109 Z2326 109),(R Z6775 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7489 u24 24),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R Z7739 u94 94),(R u65 Z68 65)⟩,⟨Z1032,Z4933,Z1032,Z1032⟩,⟨Z1881,Z5726,Z1881,Z1881⟩,⟨Z2633,(R Z6937 u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u8 Z309 8),Z3799,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1341 90),(R Z5194 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2048 u111 111),Z5854,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2787,(R Z7142 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),Z4220,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1464,Z5352,Z1464,Z1464⟩,⟨(R u43 Z2224 43),(R Z6470 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2992 90),(R (R Z7364 u16 16) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z774 u111 111),Z4528,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u128 Z1669 128),(R Z5555 u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6804,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,(R Z7570 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7791 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4974 u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u109 Z1924 109),Z5755,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,(R Z6975 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z366 8),Z3854,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1365,(R Z5231 u87 87),Z1365,Z1365⟩,⟨(R u8 Z2065 8),Z6062,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,(R (R Z7229 u24 24) u94 94),Z2819,Z2819⟩⟩,⟨⟨Z604,Z4294,Z604,Z604⟩,⟨Z1510,Z5373,Z1510,Z1510⟩,⟨(R u43 Z2245 43),(R Z6594 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3056,Z7401,Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4558,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5653,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6826 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7601 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R (R Z7654 u24 24) u94 94),(R u65 Z22 65)⟩,⟨Z986,Z4612,Z986,Z986⟩,⟨(R u107 Z1815 107),Z5677,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6866,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3684,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1163,Z5012,Z1163,Z1163⟩,⟨Z1973,Z5790,Z1973,Z1973⟩,⟨(R u49 Z2694 49),Z7032,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4065 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,Z5273,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2877 128),(R Z7325 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4469,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1586,Z5412,Z1586,Z1586⟩,⟨(R u45 Z2300 45),Z6742,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7444 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7693,(R u1 Z40 1)⟩,⟨Z1019,Z4700,Z1019,Z1019⟩,⟨Z1859,Z5709,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R Z6918 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨(R Z1278 u26 26),Z5032,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2018,Z5823,Z2018,Z2018⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7086 u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u43 Z519 43),Z4104,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1445,Z5303,Z1445,Z1445⟩,⟨(R Z2203 u110 110),(R Z6414 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2942,(R Z7343 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4498,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5538 u87 87),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u45 Z2331 45),Z6780,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7507 u24 24),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z7759,Z87⟩,⟨Z1036,Z4942,Z1036,Z1036⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨Z2647,Z6942,Z2647,Z2647⟩⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,⟨(R u90 Z1348 90),Z5199,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2053 8),Z5978,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2794,Z7159,Z2794,Z2794⟩⟩,⟨⟨Z579,Z4236,Z579,Z579⟩,⟨Z1469,Z5356,Z1469,Z1469⟩,⟨(R u107 Z2229 107),(R Z6482 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3007 43),(R (R Z7368 u16 16) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z807 78),Z4534,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1678,(R Z5561 u87 87),Z1678,Z1678⟩,⟨(R u128 Z2481 128),Z6811,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3322,(R Z7574 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z7803,Z139⟩,⟨(R u22 Z1101 22),Z4992,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1939,Z5761,Z1939,Z1939⟩,⟨Z2669,(R Z6979 u24 24),Z2669,Z2669⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3861,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1383,Z5250,Z1383,Z1383⟩,⟨(R u8 Z2069 8),Z6086,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2836 u87 87),(R (R Z7295 u16 16) u24 24),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z610,(R Z4378 u87 87),Z610,Z610⟩,⟨(R Z1516 u94 94),Z5377,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),Z6646,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3074 u64 64),Z7413,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4568,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1770,Z5657,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3394,Z7612,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R Z7658 u24 24) u94 94),(R u65 Z26 65)⟩,⟨Z992,Z4636,Z992,Z992⟩,⟨(R u107 Z1828 107),Z5684,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3708,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z1981,Z5796,Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7058 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4076,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1430,Z5279,Z1430,Z1430⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2881 128),(R Z7329 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4473,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,(R Z5524 u87 87),Z1601,Z1601⟩,⟨(R u45 Z2309 45),(R Z6764 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7455 u94 94),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z7719,(R u1 Z44 1)⟩,⟨Z1023,Z4925,Z1023,Z1023⟩,⟨Z1867,Z5713,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3765,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1284 90),Z5038,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2029,Z5829,Z2029,Z2029⟩,⟨Z2763,(R (R Z7109 u24 24) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u43 Z531 43),(R Z4200 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1450 90),(R Z5329 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2212 43),Z6430,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2957 62),(R (R Z7353 u16 16) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z750,Z4514,Z750,Z750⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5544 u87 87),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6787,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7526,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R Z7777 u94 94),(R u1 Z100 1)⟩,⟨Z1040,Z4949,Z1040,Z1040⟩,⟨Z1889,Z5738,Z1889,Z1889⟩,⟨Z2651,Z6961,Z2651,Z2651⟩⟩,⟨⟨(R Z348 u72 72),Z3827,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5204,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,⟨(R Z2809 u63 63),Z7165,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z589,Z4244,Z589,Z589⟩,⟨Z1489,Z5360,Z1489,Z1489⟩,⟨(R u107 Z2234 107),(R Z6534 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3033 107),(R Z7374 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z828 u72 72),Z4539,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5567 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6816,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,Z7583,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3654,Z7823,(R u8 Z154 8)⟩,⟨(R u22 Z1105 22),Z4996,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1955,Z5765,Z1955,Z1955⟩,⟨Z2673,Z6997,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,Z5258,Z1391,Z1391⟩,⟨Z2080,Z6154,Z2080,Z2080⟩,⟨Z2846,(R Z7303 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z614,(R Z4386 u87 87),Z614,Z614⟩,⟨(R u62 Z1523 62),Z5385,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2269 107),Z6674,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3079 128),Z7418,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z954,Z4572,Z954,Z954⟩,⟨Z1775,Z5663,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z6849 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3412,Z7623,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3495,(R Z7669 u24 24),(R u65 Z30 65)⟩,⟨Z999,Z4664,Z999,Z999⟩,⟨Z1840,Z5690,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6888,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5022,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R Z1990 u110 110),Z5802,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2725 113),(R Z7063 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4080,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1434 u26 26),Z5286,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2175,Z6334,Z2175,Z2175⟩,⟨Z2885,(R (R (R Z7334 u16 16) u24 24) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z708 78),Z4478,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u127 Z1608 127),(R Z5528 u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2322 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7464,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,(R Z7735 u94 94),(R u65 Z64 65)⟩,⟨Z1028,Z4929,Z1028,Z1028⟩,⟨Z1876,Z5720,Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z6928 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1306,Z5044,Z1306,Z1306⟩,⟨(R Z2043 u111 111),Z5840,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2783 u86 86),(R Z7115 u24 24),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u107 Z548 107),Z4210,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1455 90),(R Z5334 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2217 43),(R Z6450 u24 24),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u90 Z2976 90),(R Z7359 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z764,Z4518,Z764,Z764⟩,⟨Z1659,(R Z5548 u87 87),Z1659,Z1659⟩,⟨Z2435,Z6796,Z2435,Z2435⟩,⟨(R u128 Z3308 128),(R Z7535 u94 94),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R Z7783 u94 94),(R u65 Z116 65)⟩,⟨(R u22 Z1051 22),(R Z4970 u87 87),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u45 Z1904 45),Z5744,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2660,(R Z6971 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u87 87),Z3831,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5225 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2061,Z6046,Z2061,Z2061⟩,⟨(R Z2813 u63 63),(R Z7182 u16 16),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z597,Z4272,Z597,Z597⟩,⟨Z1505,Z5367,Z1505,Z1505⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6574 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7386 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4543,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1745,(R Z5573 u87 87),Z1745,Z1745⟩,⟨(R u113 Z2507 113),(R Z6822 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7597 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z165,Z3671,Z7844,Z165⟩,⟨(R u22 Z1115 22),Z5002,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1964,Z5771,Z1964,Z1964⟩,⟨Z2677,(R Z7005 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1408,Z5263,Z1408,Z1408⟩,⟨Z2087,Z6218,Z2087,Z2087⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7311 u16 16) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z618,(R Z4396 u87 87),Z618,Z618⟩,⟨Z1573,Z5394,Z1573,Z1573⟩,⟨(R u107 Z2273 107),Z6702,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3095 128),(R (R Z7425 u24 24) u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z962,Z4580,Z962,Z962⟩,⟨Z1780,Z5667,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z6853 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3420,(R Z7635 u24 24),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7648 u24 24),(R u65 Z19 65)⟩,⟨(R Z983 u87 87),Z4602,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1801 43),Z5674,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),Z6861,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z182,Z3680,Z182,Z182⟩,⟨Z1160,Z5007,Z1160,Z1160⟩,⟨Z1969,Z5780,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7024,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3881,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1413,Z5270,Z1413,Z1413⟩,⟨(R Z2099 u72 72),(R (R Z6258 u16 16) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2871 128),(R Z7322 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4406 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1580,Z5405,Z1580,Z1580⟩,⟨(R u107 Z2278 107),Z6725,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7430 u24 24),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7679 u24 24),(R u1 Z37 1)⟩,⟨Z1016,Z4684,Z1016,Z1016⟩,⟨Z1853,Z5699,Z1853,Z1853⟩,⟨Z2575,(R Z6905 u24 24),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5029,Z1254,Z1254⟩,⟨Z1996,Z5817,Z1996,Z1996⟩,⟨(R u62 (R u22 Z2743 22) 62),(R Z7073 u94 94),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4096,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),Z5298,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2196,(R Z6402 u24 24),Z2196,Z2196⟩,⟨(R u113 Z2924 113),(R (R Z7339 u16 16) u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4492,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1619 u87 87),(R Z5535 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2327 109),(R Z6776 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7492 u94 94),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,Z7750,(R u65 Z69 65)⟩,⟨Z1033,Z4934,Z1033,Z1033⟩,⟨Z1882,Z5727,Z1882,Z1882⟩,⟨Z2639,Z6938,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z310 8),Z3800,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1342 90),Z5196,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2049,Z5857,Z2049,Z2049⟩,⟨Z2790,(R Z7143 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z558 107),Z4224,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6474 u24 24),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2993 u126 126),(R (R Z7365 u16 16) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z776 u111 111),Z4529,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u128 Z1670 128),(R Z5556 u87 87),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6806 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,(R Z7571 u24 24),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7792 u94 94),(R u65 Z127 65)⟩,⟨(R Z1093 u86 86),(R Z4975 u87 87),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1925 109),Z5756,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2666,(R Z6976 u24 24),Z2666,Z2666⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3858,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨Z2066,(R Z6066 u94 94),Z2066,Z2066⟩,⟨(R u127 Z2821 127),(R Z7234 u24 24),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z605,Z4298,Z605,Z605⟩,⟨(R Z1513 u94 94),Z5374,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2246 43),Z6630,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3061,(R Z7402 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z883,Z4560,Z883,Z883⟩,⟨Z1756,Z5654,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R Z7602 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R (R Z7655 u24 24) u94 94),(R u65 Z23 65)⟩,⟨(R Z988 u87 87),Z4626,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1818 107),Z5681,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3686,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1164,Z5013,Z1164,Z1164⟩,⟨Z1975,Z5791,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z7054 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4066 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1421,Z5274,Z1421,Z1421⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6270 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2878,(R Z7326 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z659 109),Z4470,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1589,(R Z5521 u87 87),Z1589,Z1589⟩,⟨(R u45 Z2301 45),Z6746,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),Z7448,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R Z7701 u94 94),(R u1 Z41 1)⟩,⟨Z1020,Z4710,Z1020,Z1020⟩,⟨Z1862,Z5710,Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z6919 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R Z1279 u26 26),Z5033,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2020,Z5824,Z2020,Z2020⟩,⟨(R u22 Z2750 22),(R Z7095 u24 24),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u43 Z522 43),Z4106,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨(R Z2204 u110 110),Z6418,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2946,(R (R Z7344 u16 16) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4500,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5539 u87 87),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6781 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z7508 u24 24),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3609,(R Z7771 u94 94),Z88⟩,⟨Z1037,Z4946,Z1037,Z1037⟩,⟨Z1886,Z5733,Z1886,Z1886⟩,⟨Z2648,(R Z6947 u24 24),Z2648,Z2648⟩⟩,⟨⟨Z341,Z3824,Z341,Z341⟩,⟨(R u90 Z1349 90),Z5201,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2054,(R Z5982 u24 24),Z2054,Z2054⟩,⟨Z2797,Z7160,Z2797,Z2797⟩⟩,⟨⟨(R Z586 u16 16),Z4237,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,Z5357,Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R Z6486 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),(R Z7370 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z815 78),Z4536,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5562 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2483 u110 110) u111 111),Z6812,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨Z3323,(R Z7575 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7804,Z141⟩,⟨(R u22 Z1102 22),Z4993,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,Z5762,Z1943,Z1943⟩,⟨Z2670,(R Z6980 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3862,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨Z2076,Z6094,Z2076,Z2076⟩,⟨Z2840,(R (R Z7298 u16 16) u94 94),Z2840,Z2840⟩⟩,⟨⟨Z611,(R Z4380 u87 87),Z611,Z611⟩,⟨(R Z1517 u94 94),Z5378,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2250 43),Z6658,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3075 u64 64),(R Z7414 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z932 u86 86),Z4569,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,Z7613,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7663 u24 24),(R u65 Z27 65)⟩,⟨Z993,Z4640,Z993,Z993⟩,⟨(R u107 Z1830 107),Z5687,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6874,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3710,Z194,Z194⟩,⟨(R Z1173 u24 24),Z5017,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1982,Z5797,Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4077,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1431,Z5280,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6298,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,(R Z7330 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z698 78),Z4474,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u127 Z1602 127),(R Z5525 u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2310 45),(R Z6766 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7456 u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,Z7720,(R u1 Z45 1)⟩,⟨Z1025,Z4926,Z1025,Z1025⟩,⟨Z1870,Z5714,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6924 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3769,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1286 90),Z5039,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2032,Z5832,Z2032,Z2032⟩,⟨Z2772,(R Z7112 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z542 107),Z4206,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1451 90),(R Z5330 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2213 43),Z6434,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 Z2958 62),(R Z7354 u16 16),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z752,Z4515,Z752,Z752⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z5545 u87 87),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7532 u94 94),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R Z7778 u94 94),(R u1 Z101 1)⟩,⟨Z1041,(R Z4967 u87 87),Z1041,Z1041⟩,⟨Z1890,Z5739,Z1890,Z1890⟩,⟨Z2652,(R Z6962 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3828,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5205,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2058 8),Z6014,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2810,(R Z7175 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R Z590 u16 16),(R Z4258 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1490,Z5363,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z6553,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),(R Z7377 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4540,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5568 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),(R Z6819 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3327,Z7584,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3656,Z7828,(R u8 Z158 8)⟩,⟨(R u22 Z1112 22),Z4997,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨Z2674,(R Z7001 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5259,Z1392,Z1392⟩,⟨Z2081,Z6182,Z2081,Z2081⟩,⟨Z2852,(R Z7307 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z615,(R Z4388 u87 87),Z615,Z615⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5387,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u107 Z2270 107),Z6682,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3089 128),Z7419,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z958,Z4574,Z958,Z958⟩,⟨Z1776,Z5664,Z1776,Z1776⟩,⟨(R u113 Z2520 113),(R Z6850 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3413,Z7627,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7673 u24 24),(R u65 Z32 65)⟩,⟨Z1003,Z4676,Z1003,Z1003⟩,⟨Z1841,Z5693,Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6889 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5023,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R Z1991 u110 110),Z5804,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u113 Z2726 113),(R Z7064 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z4082,Z500,Z500⟩,⟨(R Z1435 u26 26),Z5287,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨(R u128 Z2886 128),(R (R Z7335 u16 16) u24 24),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4480,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1610,(R Z5529 u87 87),Z1610,Z1610⟩,⟨(R u109 Z2323 109),(R Z6772 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u127 Z3238 127) 128),Z7475,(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7736 u94 94),(R u65 Z65 65)⟩,⟨Z1029,Z4930,Z1029,Z1029⟩,⟨Z1877,Z5721,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R Z6929 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3794,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1335 90),Z5047,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2044 u111 111),Z5843,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7139 u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4212,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,(R Z5335 u87 87),Z1456,Z1456⟩,⟨(R u43 Z2218 43),(R Z6454 u24 24),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2982 90),(R Z7360 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z767,Z4520,Z767,Z767⟩,⟨(R u128 Z1660 128),(R Z5552 u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2456 u64 64),(R Z6797 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3309 128),(R Z7567 u24 24),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7784 u94 94),(R u65 Z117 65)⟩,⟨Z1088,(R Z4971 u87 87),Z1088,Z1088⟩,⟨(R u45 Z1905 45),Z5747,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2661,(R Z6972 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z354 8),Z3835,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R Z5226 u87 87),Z1360,Z1360⟩,⟨(R u8 Z2062 8),Z6050,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u127 Z2815 127),(R Z7184 u16 16),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z599,Z4276,Z599,Z599⟩,⟨Z1506,Z5368,Z1506,Z1506⟩,⟨Z2242,(R Z6582 u94 94),Z2242,Z2242⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7388 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4544,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1746,(R Z5577 u87 87),Z1746,Z1746⟩,⟨(R u113 Z2508 113),(R Z6823 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R Z7598 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3672,Z175,Z175⟩,⟨(R (R u22 Z1116 22) u24 24),Z5003,(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨Z2678,(R Z7006 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,⟨Z1409,Z5264,Z1409,Z1409⟩,⟨Z2089,(R Z6234 u16 16),Z2089,Z2089⟩,⟨Z2867,(R Z7316 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z631 45),(R Z4398 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1574,Z5398,Z1574,Z1574⟩,⟨(R u107 Z2274 107),(R Z6715 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3102,(R Z7426 u24 24),Z3102,Z3102⟩⟩,⟨⟨Z970,Z4593,Z970,Z970⟩,⟨Z1781,Z5668,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z6854 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R Z7637 u24 24),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39951 ok39951)
