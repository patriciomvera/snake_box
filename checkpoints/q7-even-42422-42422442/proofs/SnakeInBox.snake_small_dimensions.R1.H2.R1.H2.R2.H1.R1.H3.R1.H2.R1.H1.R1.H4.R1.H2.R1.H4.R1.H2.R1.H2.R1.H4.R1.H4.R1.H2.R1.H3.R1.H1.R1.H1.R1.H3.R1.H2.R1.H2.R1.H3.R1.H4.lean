import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s18492 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8264916051025648255006) (lf 1106053) (lf 1106053)) (node (lf 12013813906) (lf 6567806579146423091212) (lf 12013813906) (lf 12013813906)) (lf 1013431976446263456) (lf 3391869)) (node (node (lf 112709673787525) (lf 1008919572671741992) (lf 112709673787525) (lf 112709673787525)) (node (lf 13893181639) (lf 96766955749396) (lf 13893181639) (lf 13893181639)) (lf 16980484325) (lf 107213926875180)) (node (node (lf 1319049) (lf 1144027563506122804) (lf 1319049) (lf 1319049)) (node (lf 53331750412305) (lf 96768029491236) (lf 53331750412305) (lf 53331750412305)) (lf 17114833147) (lf 900799095143366672)) (node (node (lf 57727649128457) (lf 87970326142988) (lf 57727649128457) (lf 57727649128457)) (node (lf 8120967257) (lf 1062952877964492848) (lf 8120967257) (lf 8120967257)) (lf 3375413) (lf 3624206364))) (node (node (node (lf 4630585349) (lf 86869472100382) (lf 4630585349) (lf 4630585349)) (node (lf 1414164371210584090) (lf 1098981672567603212) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 8929278100447367282850) (lf 900827137522073616)) (node (node (lf 113809185431687) (lf 1008900880973856812) (lf 113809185431687) (lf 113809185431687)) (node (lf 7969930299079227113608) (lf 792724804620124198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960209) (lf 138549404860468)) (node (node (lf 1279072873654419468) (lf 112158239719478) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14027432081) (lf 93469628776486) (lf 14027432081) (lf 14027432081)) (lf 139104664527037) (lf 79168327188496)) (node (node (lf 59926403964941) (lf 1004400584444756004) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608356753915930) (lf 1071960077353467954) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195205) (lf 1144008871808172060))) (node (node (node (lf 1006706695) (lf 9371900839435329765406) (lf 1006706695) (lf 1006706695)) (node (lf 8523341879) (lf 846770197963816974) (lf 8523341879) (lf 8523341879)) (lf 16443547813) (lf 116559171977244)) (node (node (lf 79724190736521) (lf 9298086849239174463532) (lf 79724190736521) (lf 79724190736521)) (node (lf 51132458639373) (lf 1062946279820984368) (lf 51132458639373) (lf 51132458639373)) (lf 16846315699) (lf 13087211574)) (node (node (lf 1319057) (lf 918844283200045128) (lf 1319057) (lf 1319057)) (node (lf 134704738771093) (lf 12617826342) (lf 134704738771093) (lf 134704738771093)) (lf 1148555360443678942) (lf 1134986279256490000)) (node (node (lf 8707709976289488486564) (lf 7674593206973476683784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510321693) (lf 9002947961154144174142) (lf 6510321693) (lf 6510321693)) (lf 3473749) (lf 138546787041308))) (node (node (node (lf 900799099506311300) (lf 112155286732840) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1630403) (lf 103364831641620) (lf 1630403) (lf 1630403)) (lf 13282128667113555558440) (lf 107212987891742)) (node (node (lf 46732801187861) (lf 139646432886836) (lf 46732801187861) (lf 46732801187861)) (node (lf 100948774286038799349235726) (lf 8560036937906308562980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121147447) (lf 1135020368882270286)) (node (node (lf 125355399856260) (lf 9298113889528636407886) (lf 125355399856260) (lf 125355399856260)) (node (lf 1777875) (lf 97867943788586) (lf 1777875) (lf 1777875)) (lf 3522845) (lf 1143993478646005776)) (node (node (lf 7449600043) (lf 738678309214519308) (lf 7449600043) (lf 7449600043)) (lf 1040479) (lf 3211625) (lf 1135030259721961500)))) (node (node (node (node (lf 1597573) (lf 86865042898974) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 8707628891700623392780) (lf 64324987412517) (lf 64324987412517)) (lf 1990885) (lf 3539325)) (node (node (lf 7527046280383705464964) (lf 1135023662652096552) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8486430125394151096454) (lf 104463537258516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484269) (lf 10939187252)) (node (node (lf 1269787) (lf 1144030862041055284) (lf 1269787) (lf 1269787)) (node (lf 114912858317001) (lf 97867541135396) (lf 114912858317001) (lf 114912858317001)) (lf 17114816747) (lf 1008885487810871312)) (node (node (lf 876587) (lf 950349691261059092) (lf 876587) (lf 876587)) (node (lf 1777877) (lf 8707718983484380266544) (lf 1777877) (lf 1777877)) (lf 3359031) (lf 8053391388))) (node (node (node (lf 4630814725) (lf 900806794946347038) (lf 4630814725) (lf 4630814725)) (node (lf 1414197356559417370) (lf 114358605185036) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 7852630117) (lf 1135014318145765392)) (node (node (lf 927820697673220230) (lf 954857684640120876) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8560262142083443753096) (lf 801734202898137130) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906709713) (lf 139646432993332)) (node (node (lf 10551960982613777399822) (lf 113257751363638) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15101206673) (lf 7674638259462424887334) (lf 15101206673) (lf 15101206673)) (lf 1139548161054703804) (lf 79172890591248)) (node (node (lf 59926403915789) (lf 1004399485067329574) (lf 59926403915789) (lf 59926403915789)) (node (lf 2056413) (lf 104465550524466) (lf 2056413) (lf 2056413)) (lf 3424585) (lf 113254932578332))) (node (node (node (lf 11208351879) (lf 1134993975838441502) (lf 11208351879) (lf 11208351879)) (node (lf 17047216286) (lf 846774596010393614) (lf 17047216286) (lf 17047216286)) (lf 16040927463) (lf 13087211548)) (node (node (lf 114908697043081) (lf 1008900882584829996) (lf 114908697043081) (lf 114908697043081)) (node (lf 130305886871693) (lf 11946688562) (lf 130305886871693) (lf 130305886871693)) (lf 68727597867061) (lf 109964249989192)) (node (node (lf 303139) (lf 9298167929425630068808) (lf 303139) (lf 303139)) (node (lf 9003002018649834406036) (lf 6567833617236861780010) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9408965512754617893054) (lf 79172890705936)) (node (node (lf 8707709976289488437388) (lf 8560081958509419560968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8389369933) (lf 127556503011396) (lf 8389369933) (lf 8389369933)) (lf 3424599) (lf 954875276826345500))) (node (node (node (lf 13624254603) (lf 8053489704) (lf 13624254603) (lf 13624254603)) (node (lf 97926681079912863791333380) (lf 6493992585651732906004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449976939) (lf 10939170856)) (node (node (lf 116558232961156) (lf 109959216431156) (lf 116558232961156) (lf 116558232961156)) (node (lf 131405532684431) (lf 6567806592340562624548) (lf 131405532684431) (lf 131405532684431)) (lf 139654554599654) (lf 123158389522528)) (node (node (lf 15436406946) (lf 9371954912317672259668) (lf 15436406946) (lf 15436406946)) (node (lf 2023635) (lf 8707718980185845383210) (lf 2023635) (lf 2023635)) (lf 3473695) (lf 86864908501020)) (node (node (lf 3288703017) (lf 1062937482385784844) (lf 3288703017) (lf 3288703017)) (lf 2089183) (lf 3244397) (lf 1144052852273938460)))) (node (node (node (node (lf 1204363) (lf 954849988058710046) (lf 1204363) (lf 1204363)) (node (lf 1387172460461703188) (lf 846773496364531724) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1990887) (lf 3441023)) (node (node (lf 1171471) (lf 138546787581992) (lf 1171471) (lf 1171471)) (node (lf 57729796874249) (lf 801730904363253796) (lf 57729796874249) (lf 57729796874249)) (lf 9298226494919463764140) (lf 112163272884276)) (node (node (lf 10671579283) (lf 138546787582004) (lf 10671579283) (lf 10671579283)) (node (lf 114912858284177) (lf 8707718976887310499876) (lf 114912858284177) (lf 114912858284177)) (lf 1711436586065756252) (lf 711647908646338576)) (node (node (lf 1053936882281627786) (lf 122606956314666) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 761931) (lf 8707746005082144538672) (lf 761931) (lf 761931)) (lf 3522871) (lf 94561624227868))) (node (node (node (lf 13221568645) (lf 918821193455861790) (lf 13221568645) (lf 13221568645)) (node (lf 1564735) (lf 9002677718788222386190) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 107213926793244)) (node (node (lf 1187857) (lf 1144008871808253996) (lf 1187857) (lf 1187857)) (node (lf 13893197963) (lf 1044928582776586282) (lf 13893197963) (lf 13893197963)) (lf 130857723101360) (lf 112163272884278)) (node (node (lf 8191210140627843104918) (lf 1144030862041055286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1728707) (lf 96768163708966) (lf 1728707) (lf 1728707)) (lf 1139544861982818492) (lf 9297933711458680799248)) (node (node (lf 103915460059277) (lf 765699906710355976) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728667) (lf 1098992670905106512) (lf 1728667) (lf 1728667)) (lf 3408207) (lf 138546787024924))) (node (node (node (lf 7305658333200028598407) (lf 918828887084204072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564833) (lf 7674728318260832927758) (lf 1564833) (lf 1564833)) (lf 16577847527) (lf 107212987334686)) (node (node (lf 7674638256168252850316) (lf 1144008871808794668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8707854109071898132676) (lf 12751994942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664461525) (lf 112161125761100)) (node (node (lf 1400995) (lf 8265096220299510841420) (lf 1400995) (lf 1400995)) (node (lf 729159) (lf 8707655929791062081578) (lf 729159) (lf 729159)) (lf 3375377) (lf 927820696129224720)) (node (node (lf 7449485355) (lf 12617580552) (lf 7449485355) (lf 7449485355)) (node (lf 15101305037) (lf 129756331606096) (lf 15101305037) (lf 15101305037)) (lf 3375457) (lf 954876376337989660))) (node (node (node (lf 1155085) (lf 123151745204264) (lf 1155085) (lf 1155085)) (node (lf 125908377247941) (lf 90169885884436) (lf 125908377247941) (lf 125908377247941)) (lf 16040943787) (lf 123156241842216)) (node (node (lf 1302679) (lf 1008918473160097844) (lf 1302679) (lf 1302679)) (node (lf 8781650092566125265038) (lf 9002776810074652622884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872496543863466164312) (lf 1144037463741677664)) (node (node (lf 22542605918217) (lf 1135030259722158176) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630359) (lf 9003074050948594499626) (lf 1630359) (lf 1630359)) (lf 3227941) (lf 927828389891653660)) (node (node (lf 11879686289) (lf 6493992581253686394892) (lf 11879686289) (lf 11879686289)) (lf 1585320401457348696) (lf 3408249) (lf 954849988058611742)))) (node (node (node (node (lf 1597587) (lf 1144001175226843166) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 9002803818478277361676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1925315) (lf 107212047613968)) (node (node (lf 5301854223) (lf 900814488306352172) (lf 5301854223) (lf 5301854223)) (node (lf 128107132035269) (lf 1062939682751217700) (lf 128107132035269) (lf 128107132035269)) (lf 17114718439) (lf 123156241842228)) (node (node (lf 10478164980977407000588) (lf 109959216431158) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14027432137) (lf 9003074047650059616292) (lf 14027432137) (lf 14027432137)) (lf 139105067245805) (lf 711647914015047696)) (node (node (lf 26941055131661) (lf 1728672) (lf 26941055131661) (lf 26941055131661)) (node (lf 679963) (lf 129754184122416) (lf 679963) (lf 679963)) (lf 3506491) (lf 954857684640038940))) (node (node (node (lf 11074183301) (lf 9298086841542593069086) (lf 11074183301) (lf 11074183301)) (node (lf 516127) (lf 936836692953399310) (lf 516127) (lf 516127)) (lf 16443613413) (lf 13086670876)) (node (node (lf 44531361882121) (lf 9298059827641410191404) (lf 44531361882121) (lf 44531361882121)) (node (lf 59928551710733) (lf 801737501433020464) (lf 59928551710733) (lf 59928551710733)) (lf 16577896691) (lf 116561319460918)) (node (node (lf 1319071) (lf 138546787582006) (lf 1319071) (lf 1319071)) (node (lf 64327135043605) (lf 8560090982201348735014) (lf 64327135043605) (lf 64327135043605)) (lf 14093884494345342271550) (lf 927820693310439440)) (node (node (lf 103915460010125) (lf 6493992579054663139336) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956932425629850) (lf 15839232108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3539279) (lf 113254932594716))) (node (node (node (lf 9731907719) (lf 1135001672419213352) (lf 9731907719) (lf 9731907719)) (node (lf 1450145) (lf 134149948997646) (lf 1450145) (lf 1450145)) (lf 15503777959) (lf 918841536971112478)) (node (node (lf 10403094675) (lf 116553870131252) (lf 10403094675) (lf 10403094675)) (node (lf 8707854107422429315212) (lf 6494001601647080685604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134706416615636) (lf 1008919579315667022)) (node (node (lf 88255274378863047984037892) (lf 1008918474770874444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 974919) (lf 7010564482205951082538) (lf 974919) (lf 974919)) (lf 3391773) (lf 9298113855443775946768)) (node (node (lf 7449485327) (lf 7674485122781442850828) (lf 7449485327) (lf 7449485327)) (lf 16980353229) (lf 3490145) (lf 116556286296092))) (node (node (node (lf 42334217805837) (lf 954875276826345512) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412670170696942895236) (lf 8707628896098669903892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68726792233005) (lf 139651063988264)) (node (node (lf 1237141) (lf 954876376337989684) (lf 1237141) (lf 1237141)) (node (lf 53331750412365) (lf 7010555471708161441828) (lf 53331750412365) (lf 53331750412365)) (lf 8523849851) (lf 711647907975233552)) (node (node (lf 57727112241161) (lf 1004392885984198664) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288981) (lf 7010564485504485965872) (lf 6510288981) (lf 6510288981)) (lf 3211569) (lf 1134993975837704220)) (node (node (lf 1466419) (lf 8707601870102859120652) (lf 1466419) (lf 1466419)) (lf 1013431976714764496) (lf 3506553) (lf 1144001175226744862))))) (node (node (node (node (node (lf 1138821) (lf 774706005379743774) (lf 1138821) (lf 1138821)) (node (lf 16241811618) (lf 846770197829599244) (lf 16241811618) (lf 16241811618)) (lf 106994141370981130044981282) (lf 3416479)) (node (node (lf 112711552868493) (lf 113257751363624) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503794375) (lf 846774596413046804) (lf 15503794375) (lf 15503794375)) (lf 15906676941) (lf 1008900885470511148)) (node (node (lf 1777825) (lf 1008922871206674484) (lf 1777825) (lf 1777825)) (node (lf 53331750395977) (lf 846774597486788644) (lf 53331750395977) (lf 53331750395977)) (lf 16980599027) (lf 918813493921284112)) (node (node (lf 10920940892388331913224) (lf 116009215295500) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8120901705) (lf 1071960077219250224) (lf 8120901705) (lf 8120901705)) (lf 3391797) (lf 112155286634524))) (node (node (node (lf 1409392645) (lf 1134993975837900830) (lf 1409392645) (lf 1409392645)) (node (lf 1414197357364789290) (lf 12617613324) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 7315726437) (lf 918841536031588368)) (node (node (lf 113810124972175) (lf 94566053478444) (lf 113810124972175) (lf 113810124972175)) (node (lf 8560226109437932765320) (lf 855775199403425830) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960177) (lf 138551552344116)) (node (node (lf 1302559) (lf 1135019264605519926) (lf 1302559) (lf 1302559)) (node (lf 15101206729) (lf 6567833615037838524454) (lf 15101206729) (lf 15101206729)) (lf 139104664395965) (lf 79168461406224)) (node (node (lf 26941055082509) (lf 1044957720103157796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827037) (lf 1098981675117740082) (lf 1827037) (lf 1827037)) (lf 3227973) (lf 3624304668))) (node (node (node (lf 2617319431) (lf 1008893186003435550) (lf 2617319431) (lf 2617319431)) (node (lf 69823216672799) (lf 846773496498749454) (lf 69823216672799) (lf 69823216672799)) (lf 15369543845) (lf 116561319460892)) (node (node (lf 97316511015053) (lf 954857687056285740) (lf 97316511015053) (lf 97316511015053)) (node (lf 59928551661581) (lf 1098975076840013872) (lf 59928551661581) (lf 59928551661581)) (lf 9224480056519836713138) (lf 138549404860470)) (node (node (lf 15100813457) (lf 927851482454802504) (lf 15100813457) (lf 15100813457)) (node (lf 134704470204565) (lf 104464745218086) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443547838) (lf 1143993478645448720)) (node (node (lf 8707655931444491223180) (lf 8560036922513145774088) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6241820749) (lf 127556100358206) (lf 6241820749) (lf 6241820749)) (lf 3490133) (lf 139646432886812))) (node (node (node (lf 9597722763) (lf 113254932578344) (lf 9597722763) (lf 9597722763)) (node (lf 1663171) (lf 1098966279941685268) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 1134996726899245086)) (node (node (lf 10182981059645083369476) (lf 918844280247222324) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100949364644900102929465358) (lf 9002758795676143108132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800631) (lf 1008922877850550356)) (node (node (lf 1026915284114751620) (lf 1135020364117508174) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1777863) (lf 1062952877561839658) (lf 1777863) (lf 1777863)) (lf 3359007) (lf 9372080975723843518480)) (node (node (lf 7449436175) (lf 765699906978791436) (lf 7449436175) (lf 7449436175)) (lf 778271) (lf 3309929) (lf 1144037459110920220)))) (node (node (node (node (lf 1138823) (lf 900806791724957726) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 9002776796880513089548) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 3359103)) (node (node (lf 918828891648401546) (lf 123153356161064) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1646665) (lf 130851816718356) (lf 1646665) (lf 1646665)) (lf 15906480301) (lf 13086670900)) (node (node (lf 2080612379) (lf 123153356161076) (lf 2080612379) (lf 2080612379)) (node (lf 123709085573325) (lf 1062952877159186468) (lf 123709085573325) (lf 123709085573325)) (lf 2072701) (lf 79172890492944)) (node (node (lf 94569476931722) (lf 1004392886789505044) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101272265) (lf 8781505959779352690736) (lf 15101272265) (lf 15101272265)) (lf 3408183) (lf 138546786926620))) (node (node (node (lf 9463472261) (lf 9298059819944828796958) (lf 9463472261) (lf 9463472261)) (node (lf 11585104751532353863706) (lf 9003074034455920082956) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 7315693637) (lf 1144021517400522768)) (node (node (lf 927828394321764490) (lf 1008900880973873196) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 5302231115) (lf 103365502828586) (lf 5302231115) (lf 5302231115)) (lf 15906709681) (lf 139651063988276)) (node (node (lf 10551960982613777367054) (lf 1008922871206674486) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8265082710607389065360) (lf 8560081975002093977638) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1139548161054572732) (lf 1134986279256391696)) (node (node (lf 130304007577771) (lf 1044957720908464176) (lf 130304007577771) (lf 130304007577771)) (node (lf 1810587) (lf 1098982775300456510) (lf 1810587) (lf 1810587)) (lf 3391821) (lf 116553870114844))) (node (node (node (lf 13355835527) (lf 1144001175227400222) (lf 13355835527) (lf 13355835527)) (node (lf 1564861) (lf 936852086116188174) (lf 1564861) (lf 1564861)) (lf 16577798375) (lf 138551552344092)) (node (node (lf 97317584773261) (lf 9298167914032467279916) (lf 97317584773261) (lf 97317584773261)) (node (lf 114912724033677) (lf 107764757299268) (lf 114912724033677) (lf 114912724033677)) (lf 66528305913909) (lf 1144024269602144328)) (node (node (lf 417827) (lf 9371954905720602493000) (lf 417827) (lf 417827)) (node (lf 9002984002601856041108) (lf 846773498377797674) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163) (lf 1134986279256506384)) (node (node (lf 3288686631) (lf 96766150443016) (lf 3288686631) (lf 3288686631)) (node (lf 6241755165) (lf 129755526299716) (lf 6241755165) (lf 6241755165)) (lf 3359067) (lf 1008918473160097820))) (node (node (node (lf 11476787339) (lf 138546787024936) (lf 11476787339) (lf 11476787339)) (node (lf 117111747322053) (lf 846766899831537684) (lf 117111747322053) (lf 117111747322053)) (lf 16040960235) (lf 10939187240)) (node (node (lf 1237015) (lf 1135017065582231604) (lf 1237015) (lf 1237015)) (node (lf 8781650092566125297862) (lf 846770199440212004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13872496543863466164312) (lf 1135030262339436640)) (node (node (lf 126455045701766) (lf 1135023662652391508) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728663) (lf 104465013653546) (lf 1728663) (lf 1728663)) (lf 3490079) (lf 86865042718748)) (node (node (lf 3288702993) (lf 1098966279404814348) (lf 3288702993) (lf 3288702993)) (lf 1826975) (lf 3482023) (lf 774706000279437342)))) (node (node (node (node (lf 1335435) (lf 1008893184392462366) (lf 1335435) (lf 1335435)) (node (lf 1387172460461588500) (lf 7010555458514021908492) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1892547) (lf 3473791)) (node (node (lf 2080514063) (lf 139646433427496) (lf 2080514063) (lf 2080514063)) (node (lf 99135754527527676485877828) (lf 103365100175396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1957999) (lf 113260637044788)) (node (node (lf 10671579275) (lf 139646433427508) (lf 10671579275) (lf 10671579275)) (node (lf 15101206735) (lf 104464611000356) (lf 15101206735) (lf 15101206735)) (lf 1711436586065690716) (lf 711647909451644944)) (node (node (lf 128654337392778) (lf 122607358967856) (lf 128654337392778) (lf 128654337392778)) (node (lf 1007709) (lf 107763951239216) (lf 1007709) (lf 1007709)) (lf 3359035) (lf 900814488306286620))) (node (node (node (lf 10000375941) (lf 9298077834343338311710) (lf 10000375941) (lf 10000375941)) (node (lf 516151) (lf 747685508603494414) (lf 516151) (lf 516151)) (lf 16443580645) (lf 10939170844)) (node (node (lf 26939175854089) (lf 7527172396562072010796) (lf 26939175854089) (lf 26939175854089)) (node (lf 8634004080183119200394) (lf 1062942981286101034) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130857454665904) (lf 113260637044790)) (node (node (lf 8191210140627843104910) (lf 123153356161078) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1990867) (lf 846774597621006374) (lf 1990867) (lf 1990867)) (lf 14093884496544902529118) (lf 79168461504528)) (node (node (lf 130304812884139) (lf 103364831543304) (lf 130304812884139) (lf 130304812884139)) (node (lf 2056395) (lf 13960183888) (lf 2056395) (lf 2056395)) (lf 3440975) (lf 139646432870428))) (node (node (node (lf 1122313) (lf 954857684640038952) (lf 1122313) (lf 1122313)) (node (lf 12819243169) (lf 9002893891570336563214) (lf 12819243169) (lf 12819243169)) (lf 16040911047) (lf 89620801306654)) (node (node (lf 7674638256168252850312) (lf 9372080991117006307372) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8117504253868195217548) (lf 15570567272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513980628) (lf 112163273244748)) (node (node (lf 1466531) (lf 954875279242330188) (lf 1466531) (lf 1466531)) (node (lf 974937) (lf 9002803834970951778346) (lf 974937) (lf 974937)) (lf 3457297) (lf 9298086833846011674640)) (node (node (lf 4228259879) (lf 104462731952136) (lf 4228259879) (lf 4228259879)) (node (lf 16980386013) (lf 134156257230956) (lf 16980386013) (lf 16980386013)) (lf 3408225) (lf 113257751363612))) (node (node (node (lf 24740957921293) (lf 8053506088) (lf 24740957921293) (lf 24740957921293)) (node (lf 8412670172896167502018) (lf 846767999343181844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846250155) (lf 123158389325864)) (node (node (lf 1237127) (lf 112158239719476) (lf 1237127) (lf 1237127)) (node (lf 8781650092016033906830) (lf 93469494558756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693419988264484952) (lf 138549404860536)) (node (node (lf 57727112241189) (lf 1144037459111116896) (lf 57727112241189) (lf 57727112241189)) (node (lf 2023575) (lf 129753781469226) (lf 2023575) (lf 2023575)) (lf 3326245) (lf 954849988058529820)) (node (node (lf 1450157) (lf 6567779557548658819084) (lf 1450157) (lf 1450157)) (lf 1585320401457348688) (lf 3424633) (lf 1008893184392364062)))) (node (node (node (node (lf 7158066364012550996100) (lf 918821190502891550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503578646) (lf 96766418878476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925283) (lf 878288798419763216)) (node (node (lf 87420906365067) (lf 918828887084269612) (lf 87420906365067) (lf 87420906365067)) (node (lf 128107668906181) (lf 1098968479770247204) (lf 128107668906181) (lf 128107668906181)) (lf 17114718415) (lf 123158389325876)) (node (node (lf 1279072873654468628) (lf 1135017065582231606) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 114912724066449) (lf 129753378816036) (lf 114912724066449) (lf 114912724066449)) (lf 139105067245757) (lf 9297870661063897497616)) (node (node (lf 59926672416811) (lf 1004393987374891044) (lf 59926672416811) (lf 59926672416811)) (node (lf 1007691) (lf 130853695766576) (lf 1007691) (lf 1007691)) (lf 3522875) (lf 1008900880973791260))) (node (node (node (lf 13221666949) (lf 8265096195010743402526) (lf 13221666949) (lf 13221666949)) (node (lf 1040447) (lf 1071944681774759950) (lf 1040447) (lf 1040447)) (lf 15906676933) (lf 109964249595932)) (node (node (lf 44533509398541) (lf 9371846803936382615596) (lf 44533509398541) (lf 44533509398541)) (node (lf 59928820162629) (lf 103365905481776) (lf 59928820162629) (lf 59928820162629)) (lf 16846332147) (lf 123156241842230)) (node (node (lf 15100813471) (lf 139646433427510) (lf 15100813471) (lf 15100813471)) (node (lf 102762974726248130400632900) (lf 9002812839971183280166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 115457101795695841518534718) (lf 954842291477315600)) (node (node (lf 130303739076749) (lf 8560027915313891016712) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510321749) (lf 1099009163579523182) (lf 6510321749) (lf 6510321749)) (lf 3375445) (lf 116553870131228))) (node (node (node (lf 13490004103) (lf 1144008871808172072) (lf 13490004103) (lf 13490004103)) (node (lf 104466222547104) (lf 738678309751390228) (lf 104466222547104) (lf 104466222547104)) (lf 1908841) (lf 954870333990141982)) (node (node (lf 12013707411) (lf 123151745204276) (lf 12013707411) (lf 12013707411)) (node (lf 8707854109071898083468) (lf 6567788577942053109796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 138554908639444) (lf 113260637388878)) (node (node (lf 94569074278532) (lf 9298167931624653324364) (lf 94569074278532) (lf 94569074278532)) (node (lf 581655) (lf 8560090984400371990570) (lf 581655) (lf 581655)) (lf 3440925) (lf 9371900831738748370960)) (node (node (lf 4228210727) (lf 6272559594774731063308) (lf 4228210727) (lf 4228210727)) (lf 1135030266232471756) (lf 3514795) (lf 1135023662652096540))) (node (node (node (lf 95117487743115) (lf 1008918473160097832) (lf 95117487743115) (lf 95117487743115)) (node (lf 8412670172895966150788) (lf 93468420816916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429720636300764741676) (lf 94568939159596)) (node (node (lf 1237129) (lf 1008919572671742004) (lf 1237129) (lf 1237129)) (node (lf 44535523155985) (lf 8560081973902582349860) (lf 44535523155985) (lf 44535523155985)) (lf 1024123) (lf 774698303697944592)) (node (node (lf 26940786647049) (lf 1004393985495842824) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973385289) (lf 8707664940288851722288) (lf 5973385289) (lf 5973385289)) (lf 3244337) (lf 1144001175226662940)) (node (node (lf 3691421747) (lf 9002749775282748817420) (lf 3691421747) (lf 3691421747)) (lf 8302034753247350751392) (lf 3187075) (lf 774706000816341022))))) (node (node (node (node (node (lf 1204357) (lf 9297933719155262193694) (lf 1204357) (lf 1204357)) (node (lf 133052920774802) (lf 7010528436916257636364) (lf 133052920774802) (lf 133052920774802)) (lf 1892581) (lf 3441021)) (node (node (lf 774698310208405636) (lf 1008922871206674472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 13490512007) (lf 1098981673104474132) (lf 13490512007) (lf 13490512007)) (lf 15906676909) (lf 1135001675037114412)) (node (node (lf 1777801) (lf 116556286296116) (lf 1777801) (lf 1777801)) (node (lf 53331750395921) (lf 7010564478907416199204) (lf 53331750395921) (lf 53331750395921)) (lf 16980599019) (lf 927820693310242832)) (node (node (lf 1400875) (lf 122606285062156) (lf 1400875) (lf 1400875)) (node (lf 15101272277) (lf 1098981674983522352) (lf 15101272277) (lf 15101272277)) (lf 3506485) (lf 113254932480028))) (node (node (node (lf 4630618117) (lf 1144001175226859550) (lf 4630618117) (lf 4630618117)) (node (lf 1414197357364789274) (lf 104463000387596) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 7047258181) (lf 1008913528579162128)) (node (node (lf 711647915559436422) (lf 1135001672419278892) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8560262138234951729288) (lf 11141382182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040927441) (lf 139646432870435)) (node (node (lf 10551960965571011592206) (lf 954876376337989686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 123709085524113) (lf 846773498109362214) (lf 123709085524113) (lf 123709085524113)) (lf 139104127525053) (lf 900799095143464976)) (node (node (lf 59926672416805) (lf 1098994318561935396) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810643) (lf 12617924658) (lf 1810643) (lf 1810643)) (lf 3342661) (lf 109955995041820))) (node (node (node (lf 9597689991) (lf 9298167906335885885470) (lf 9597689991) (lf 9597689991)) (node (lf 8523341855) (lf 7010555459613533536270) (lf 8523341855) (lf 8523341855)) (lf 7449944167) (lf 123158389325852)) (node (node (lf 114908697059469) (lf 9298113870836938735660) (lf 114908697059469) (lf 114908697059469)) (node (lf 100344237589254090412032012) (lf 11812470832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007157) (lf 138551552344118)) (node (node (lf 1843361) (lf 8265096218100487585864) (lf 1843361) (lf 1843361)) (node (lf 9003002018649834406084) (lf 9002947947960004640806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1148555359906676926) (lf 954842291477331984)) (node (node (lf 8707709976289488486540) (lf 9002758780282980319240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8389369941) (lf 129755123646526) (lf 8389369941) (lf 8389369941)) (lf 3539285) (lf 954873077803057180))) (node (node (node (lf 10403029131) (lf 116553870114856) (lf 10403029131) (lf 10403029131)) (node (lf 1613893) (lf 10738630676) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 1135014319085289502)) (node (node (lf 14295408787) (lf 954873077803057204) (lf 14295408787) (lf 14295408787)) (node (lf 100949364644900102929432590) (lf 91270471270436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114783987) (lf 116561319755860)) (node (node (lf 3691323431) (lf 1008922872817385556) (lf 3691323431) (lf 3691323431)) (node (lf 2023641) (lf 1071960076816597034) (lf 2023641) (lf 2023641)) (lf 3408159) (lf 86864103194652)) (node (node (lf 11142328850567661928462) (lf 792721504743063564) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 1843423) (lf 3342697) (lf 138546787581980)))) (node (node (node (node (lf 1204359) (lf 918821190502875166) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 93467883945996) (lf 64324987297813) (lf 64324987297813)) (lf 1876131) (lf 3383707)) (node (node (lf 918828891447050372) (lf 1135030259721961512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 57729796874311) (lf 765702107344224292) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590605) (lf 109964249595956)) (node (node (lf 237595) (lf 1135030259721961524) (lf 237595) (lf 237595)) (node (lf 14027448525) (lf 1098981674178215972) (lf 14027448525) (lf 14027448525)) (lf 14020088513050675347548) (lf 1134986279256293392)) (node (node (lf 128654404575394) (lf 116009483894820) (lf 128654404575394) (lf 128654404575394)) (node (lf 1843417) (lf 9002866888664269963312) (lf 1843417) (lf 1843417)) (lf 3424567) (lf 139646432772124))) (node (node (node (lf 10000343173) (lf 7822338308443889827870) (lf 10000343173) (lf 10000343173)) (node (lf 16980091053) (lf 129751768203276) (lf 16980091053) (lf 16980091053)) (lf 7315693605) (lf 107212987154460)) (node (node (lf 927828394321764486) (lf 94566053494828) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 13893214411) (lf 855777398426681386) (lf 13893214411) (lf 13893214411)) (lf 15906513073) (lf 109964249595958)) (node (node (lf 86441664369572064459407374) (lf 116556286296118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 696403) (lf 8707655927592038826022) (lf 696403) (lf 696403)) (lf 1139548160517701820) (lf 1143993478645350416)) (node (node (lf 103915460059301) (lf 134154580099188) (lf 103915460059301) (lf 103915460059301)) (node (lf 2056415) (lf 12752224318) (lf 2056415) (lf 2056415)) (lf 3457357) (lf 123151745187868))) (node (node (node (lf 11208417415) (lf 9372080983420424912926) (lf 11208417415) (lf 11208417415)) (node (lf 12819341489) (lf 12617629710) (lf 12819341489) (lf 12819341489)) (lf 15638257863) (lf 139651063988252)) (node (node (lf 6493974569610265067656) (lf 9371954890327439704108) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 130305886822541) (lf 134153036365940) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461) (lf 954875284275494988)) (node (node (lf 1351843) (lf 1135017065582624840) (lf 1351843) (lf 1351843)) (node (lf 9003002017000365523092) (lf 7010555475006696325162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227913) (lf 1143993478645465104)) (node (node (lf 4228259883) (lf 7010564463514253410312) (lf 4228259883) (lf 4228259883)) (node (lf 8389369885) (lf 130855037943876) (lf 8389369885) (lf 8389369885)) (lf 3391835) (lf 112158239719452))) (node (node (node (lf 11476885643) (lf 139646432870440) (lf 11476885643) (lf 11476885643)) (node (lf 125908377215173) (lf 8707601874500905631764) (lf 125908377215173) (lf 125908377215173)) (lf 15906726059) (lf 109964249595944)) (node (node (lf 3691241495) (lf 927853678659469364) (lf 3691241495) (lf 3691241495)) (node (lf 8191291231262545068174) (lf 7010528450110397169700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1693419988264583272) (lf 1135030264486920288)) (node (node (lf 126455045701766) (lf 1144030862041350228) (lf 126455045701766) (lf 126455045701766)) (node (lf 1827015) (lf 8707746001783609655338) (lf 1827015) (lf 1827015)) (lf 3522847) (lf 900806791724777500)) (node (node (lf 3288670225) (lf 10738565132) (lf 3288670225) (lf 3288670225)) (lf 1843297) (lf 3252619) (lf 86864908582942)))) (node (node (node (node (lf 1597579) (lf 86869472083998) (lf 1597579) (lf 1597579)) (node (lf 34638307680295) (lf 7231916387398939181068) (lf 34638307680295) (lf 34638307680295)) (lf 1892515) (lf 3506559)) (node (node (lf 43432789811215) (lf 1144052852273938472) (lf 43432789811215) (lf 43432789811215)) (node (lf 99135754527527676485877768) (lf 855774099891798052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523735119) (lf 113262784528436)) (node (node (lf 86871821664394) (lf 1144052852273938484) (lf 86871821664394) (lf 86871821664394)) (node (lf 123709085573265) (lf 107763145932836) (lf 123709085573265) (lf 123709085573265)) (lf 14020088513050675347548) (lf 711647909585862672)) (node (node (lf 1417261) (lf 129756533358700) (lf 1417261) (lf 1417261)) (node (lf 761883) (lf 127555160834096) (lf 761883) (lf 761883)) (lf 3391803) (lf 918828887084204060))) (node (node (node (lf 11074117765) (lf 7822347315643144585246) (lf 11074117765) (lf 11074117765)) (node (lf 4228309023) (lf 765699907113009166) (lf 4228309023) (lf 4228309023)) (lf 15638241477) (lf 13086654492)) (node (node (lf 44531361898505) (lf 8265042159511796252716) (lf 44531361898505) (lf 44531361898505)) (node (lf 1679437) (lf 1098971778305130538) (lf 1679437) (lf 1679437)) (lf 129757943038128) (lf 113262784528438)) (node (node (lf 8191210140627843072142) (lf 1135030259721961526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728659) (lf 7010564480006927826982) (lf 1728659) (lf 1728659)) (lf 14093884496544902398014) (lf 900799095143563280)) (node (node (lf 130303739125901) (lf 936836692550746120) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663131) (lf 1099005865044639848) (lf 1663131) (lf 1663131)) (lf 3457359) (lf 109955995058204))) (node (node (node (lf 9740061023700435124228) (lf 1008900880973791272) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1548465) (lf 9002947934765865107470) (lf 1548465) (lf 1548465)) (lf 16040911015) (lf 107212987351070)) (node (node (lf 7674638256168252833928) (lf 112155286749236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707800064226900869260) (lf 15839002732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 138554908754148) (lf 1135019267223158860)) (node (node (lf 1351717) (lf 9298113888429124780108) (lf 1351717) (lf 1351717)) (node (lf 729111) (lf 96768432144426) (lf 729111) (lf 729111)) (lf 3293461) (lf 8265096187314162008080)) (node (node (lf 3288653839) (lf 127552476479496) (lf 3288653839) (lf 3288653839)) (node (lf 14832804045) (lf 134156391448686) (lf 14832804045) (lf 14832804045)) (lf 3440993) (lf 1135020364117164060))) (node (node (node (lf 42333143965709) (lf 138546787041320) (lf 42333143965709) (lf 42333143965709)) (node (lf 7822338331541218279556) (lf 6494019607249497178132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772246187) (lf 10939727912)) (node (node (lf 10671546515) (lf 1135019264605519924) (lf 10671546515) (lf 10671546515)) (node (lf 1712209) (lf 6567833613938326896676) (lf 1712209) (lf 1712209)) (lf 1693419988130267224) (lf 138551552344184)) (node (node (lf 26940786663433) (lf 9372081019704308629600) (lf 26940786663433) (lf 26940786663433)) (node (lf 9076798002143725928598) (lf 134151828045866) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3457321) (lf 1008893184392282140)) (node (node (lf 11879686289) (lf 846766899294666764) (lf 11879686289) (lf 11879686289)) (lf 1585320401457315920) (lf 3449251) (lf 86869471985694)))) (node (node (node (node (lf 872488965) (lf 954849988058726430) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503480342) (lf 8707664920497642422284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990851) (lf 89619861782544)) (node (node (lf 113809185431691) (lf 927836086473228332) (lf 113809185431691) (lf 113809185431691)) (node (lf 128106595131529) (lf 11007164452) (lf 128106595131529) (lf 128106595131529)) (lf 1144045712696983758) (lf 10939727924)) (node (node (lf 1279072873654468620) (lf 954875276826345526) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15101206733) (lf 134151425392676) (lf 15101206733) (lf 15101206733)) (lf 139105067180221) (lf 9371657637358869921808)) (node (node (lf 24741897609229) (lf 1004399484933111844) (lf 24741897609229) (lf 24741897609229)) (node (lf 614427) (lf 134152230699056) (lf 614427) (lf 614427)) (lf 3350935) (lf 94566053412892))) (node (node (node (lf 13221798021) (lf 954849990474891294) (lf 13221798021) (lf 13221798021)) (node (lf 8523341855) (lf 1098966279539032078) (lf 8523341855) (lf 8523341855)) (lf 15906676901) (lf 112163272884252)) (node (node (lf 44533509398537) (lf 918828890037256236) (lf 44533509398537) (lf 44533509398537)) (node (lf 44535388872717) (lf 855780696961564720) (lf 44535388872717) (lf 44535388872717)) (lf 16443662515) (lf 123158389325878)) (node (node (lf 10805829777) (lf 1144052852273938486) (lf 10805829777) (lf 10805829777)) (node (lf 102762089264516544363790356) (lf 936852087726800934) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204578824383) (lf 1008885487811067920)) (node (node (lf 130304812884109) (lf 90169080578056) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510321741) (lf 15973449838) (lf 6510321741) (lf 6510321741)) (lf 3391829) (lf 123151745204252))) (node (node (node (lf 9731907717) (lf 3624304680) (lf 9731907717) (lf 9731907717)) (node (lf 565315) (lf 765699907515662356) (lf 565315) (lf 565315)) (lf 66527500754985) (lf 1008913529518686238)) (node (node (lf 12013723795) (lf 8053506100) (lf 12013723795) (lf 12013723795)) (node (lf 61028331806735) (lf 846768000416923684) (lf 61028331806735) (lf 61028331806735)) (lf 2023543) (lf 113262784872526)) (node (node (lf 125355869642914) (lf 9371954907919625748556) (lf 125355869642914) (lf 125355869642914)) (node (lf 974871) (lf 8707664936990316838954) (lf 974871) (lf 974871)) (lf 3473693) (lf 9371954874934276915216)) (node (node (lf 2886000655) (lf 6493920523659648335884) (lf 2886000655) (lf 2886000655)) (lf 794719) (lf 3539297) (lf 1144030862041055260))) (node (node (node (lf 112709673787531) (lf 112158239719464) (lf 112709673787531) (lf 112709673787531)) (node (lf 1630279) (lf 6567833605142233874452) (lf 1630279) (lf 1630279)) (lf 16980484331) (lf 107213926858796)) (node (node (lf 1319061) (lf 113257751363636) (lf 1319061) (lf 1319061)) (node (lf 53331750412361) (lf 8707655926492527198244) (lf 53331750412361) (lf 53331750412361)) (lf 1040507) (lf 79168327090192)) (node (node (lf 57727649128485) (lf 1004399483054063624) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120901717) (lf 9002812845468741419056) (lf 8120901717) (lf 8120901717)) (lf 3309873) (lf 94560953106460)) (node (node (lf 7717969971) (lf 90169349013516) (lf 7717969971) (lf 7717969971)) (lf 1013431976714764448) (lf 3219847) (lf 774706000950558750))))) (node (node (node (node (node (lf 1335429) (lf 9371720695450234617886) (lf 1335429) (lf 1335429)) (node (lf 29140480991253) (lf 7231889365801174908940) (lf 29140480991253) (lf 29140480991253)) (lf 1925349) (lf 3506557)) (node (node (lf 918813498284261508) (lf 116556286296104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13893165191) (lf 12617678868) (lf 13893165191) (lf 13893165191)) (lf 16980484301) (lf 1135014320024813612)) (node (node (lf 972865490509791368) (lf 1135023662652096564) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 53331750363153) (lf 8707664933691781955620) (lf 53331750363153) (lf 53331750363153)) (lf 17114816755) (lf 954842291477118992)) (node (node (lf 368683) (lf 9530138638) (lf 368683) (lf 368683)) (node (lf 14564368585) (lf 12617908272) (lf 14564368585) (lf 14564368585)) (lf 3522869) (lf 123151745089564))) (node (node (node (lf 4630683653) (lf 7822320294045380313118) (lf 4630683653) (lf 4630683653)) (node (lf 1414197357364723738) (lf 107761535320076) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 7047258149) (lf 107212048367632)) (node (node (lf 7600770206283894702214) (lf 1144008871808237612) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8560262142083443769480) (lf 792727003643379754) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040730801) (lf 139648916504628)) (node (node (lf 10551960982613777399830) (lf 1008919572671742006) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14027399313) (lf 7010555472807673069606) (lf 14027399313) (lf 14027399313)) (lf 1139548161054703836) (lf 927820693310341136)) (node (node (lf 59926672416781) (lf 1099000915631702052) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810635) (lf 8560145031993947045938) (lf 1810635) (lf 1810635)) (lf 3408201) (lf 112155286732828))) (node (node (node (lf 11208302727) (lf 9371954882630858309662) (lf 11208302727) (lf 11208302727)) (node (lf 17114325151) (lf 96766553096206) (lf 17114325151) (lf 17114325151)) (lf 7047274535) (lf 10939727900)) (node (node (lf 114908697059465) (lf 9371900847131911159852) (lf 114908697059465) (lf 114908697059465)) (node (lf 100344827939109294114947084) (lf 103366039699506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727597867093) (lf 1008916280780783688)) (node (node (lf 15100813457) (lf 9298113886230101524552) (lf 15100813457) (lf 15100813457)) (node (lf 8117540287063797563540) (lf 127554489745446) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148553160883421374) (lf 1008885487811084304)) (node (node (lf 8707709974640019669132) (lf 91268592222216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241820701) (lf 114362363281476) (lf 6241820701) (lf 6241820701)) (lf 3359063) (lf 1135017065582231580))) (node (node (node (lf 11476770955) (lf 123151745187880) (lf 11476770955) (lf 11476770955)) (node (lf 46734412161093) (lf 6272631656766815633428) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542600) (lf 1144021518340046878)) (node (node (lf 14295408773) (lf 1008916274136809524) (lf 14295408773) (lf 14295408773)) (node (lf 131405666967695) (lf 6494019616045590200356) (lf 131405666967695) (lf 131405666967695)) (lf 17114783975) (lf 1135023667417153620)) (node (node (lf 11208507526) (lf 9298167936022699835476) (lf 11208507526) (lf 11208507526)) (node (lf 1777815) (lf 12617859114) (lf 1777815) (lf 1777815)) (lf 3440927) (lf 774706000279355420)) (node (node (lf 1450033) (lf 936836692819181580) (lf 1450033) (lf 1450033)) (lf 1827023) (lf 3178861) (lf 139646433427484)))) (node (node (node (node (lf 1597575) (lf 927828389891833886) (lf 1597575) (lf 1597575)) (node (lf 1387172460461703204) (lf 6567833600744187363340) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1925351) (lf 3408255)) (node (node (lf 918828891648401540) (lf 1144037459110920232) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57729259970569) (lf 792723705108496420) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 112161125400628)) (node (node (lf 253979) (lf 1144037459110920244) (lf 253979) (lf 253979)) (node (lf 14027448521) (lf 12617809956) (lf 14027448521) (lf 14027448521)) (lf 1711436586065756268) (lf 1143993478645252112)) (node (node (lf 1053936882281627786) (lf 122606553661476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1777865) (lf 104465416306736) (lf 1777865) (lf 1777865)) (lf 3506487) (lf 94561490010140))) (node (node (node (lf 11074084997) (lf 8265060166213724373022) (lf 11074084997) (lf 11074084997)) (node (lf 16912982188) (lf 134149814779916) (lf 16912982188) (lf 16912982188)) (lf 6778560549) (lf 94568939094044)) (node (node (lf 927828394254614662) (lf 1135001672419295276) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 13758980235) (lf 882798996190953514) (lf 13758980235) (lf 13758980235)) (lf 130857723297968) (lf 112161125400630)) (node (node (lf 8191075032088930599054) (lf 1135023662652096566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1745107) (lf 9002803832771928522790) (lf 1745107) (lf 1745107)) (lf 9335178535360133824700) (lf 7379472327789397770256)) (node (node (lf 95119232770189) (lf 13154017348) (lf 95119232770189) (lf 95119232770189)) (node (lf 2056403) (lf 13154877508) (lf 2056403) (lf 2056403)) (lf 3359055) (lf 8053489692))) (node (node (node (lf 13356032135) (lf 94561624227880) (lf 13356032135) (lf 13356032135)) (node (lf 1564849) (lf 9002866869972572291086) (lf 1564849) (lf 1564849)) (lf 15638257831) (lf 89620801290270)) (node (node (lf 7674566190327676371080) (lf 1135001672419835948) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 130306960629901) (lf 1540256) (lf 130306960629901) (lf 130306960629901)) (lf 139104664576213) (lf 1008918479804039244)) (node (node (lf 1368227) (lf 7822347340931912024140) (lf 1368227) (lf 1368227)) (node (lf 729171) (lf 7231916403891613597738) (lf 729171) (lf 729171)) (lf 3293449) (lf 900799098364952592)) (node (node (lf 3288686607) (lf 97865662087176) (lf 3288686607) (lf 3288686607)) (node (lf 15101305045) (lf 134153572876356) (lf 15101305045) (lf 15101305045)) (lf 3318163) (lf 1135019264605519900))) (node (node (node (lf 13624500363) (lf 116553870131240) (lf 13624500363) (lf 13624500363)) (node (lf 117111478853765) (lf 9002749779680795328532) (lf 117111478853765) (lf 117111478853765)) (lf 16846282987) (lf 113262784528424)) (node (node (lf 1237139) (lf 954875276826345524) (lf 1237139) (lf 1237139)) (node (lf 8781650092566125297806) (lf 8707628904894762926116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1693419988264583256) (lf 1144037461594194016)) (node (node (lf 26940786663461) (lf 9372081013107238862932) (lf 26940786663461) (lf 26940786663461)) (node (lf 2023623) (lf 107763548586026) (lf 2023623) (lf 2023623)) (lf 3195173) (lf 918821190502694940)) (node (node (lf 1369121227708629008) (lf 6272631652368769122316) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 12986944728738600517712) (lf 3375481) (lf 918821190502776862)))) (node (node (node (node (lf 1335443) (lf 1134993975837884446) (lf 1335443) (lf 1335443)) (node (lf 11437260579116744491030) (lf 8707655913298387664908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1990891) (lf 3539327)) (node (node (lf 5301739535) (lf 94561624293420) (lf 5301739535) (lf 5301739535)) (node (lf 128106595147973) (lf 936838893184614436) (lf 128106595147973) (lf 128106595147973)) (lf 17114718443) (lf 116561319460916)) (node (node (lf 1279038238836817932) (lf 1008916274136809526) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14027448465) (lf 127554355527716) (lf 14027448465) (lf 14027448465)) (lf 1711436585663037532) (lf 7822131135164449013776)) (node (node (lf 26941055131685) (lf 1310803) (lf 26941055131685) (lf 26941055131685)) (node (lf 680011) (lf 9003074054247129382960) (lf 680011) (lf 680011)) (lf 3440955) (lf 927836086473162780))) (node (node (node (lf 13221601413) (lf 927828392710619166) (lf 13221601413) (lf 13221601413)) (node (lf 8523341879) (lf 103364831592462) (lf 8523341879) (lf 8523341879)) (lf 15638241445) (lf 10939187228)) (node (node (lf 26939175837705) (lf 900814491527741484) (lf 26939175837705) (lf 26939175837705)) (node (lf 44535388921869) (lf 11409817642) (lf 44535388921869) (lf 44535388921869)) (lf 7852679219) (lf 116559171977270)) (node (node (lf 10805829777) (lf 1144037459110920246) (lf 10805829777) (lf 10805829777)) (node (lf 1744981) (lf 7674647266661679644710) (lf 1744981) (lf 1744981)) (lf 14093884496544365527102) (lf 918813493921480720)) (node (node (lf 130304007577765) (lf 6125057697579801018376) (lf 130304007577765) (lf 130304007577765)) (node (lf 2056347) (lf 15570796648) (lf 2056347) (lf 2056347)) (lf 3490127) (lf 112155286749212))) (node (node (node (lf 79791760605864921497911300) (lf 94566053412904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548449) (lf 114358739402766) (lf 1548449) (lf 1548449)) (lf 16577781927) (lf 900827138461597726)) (node (node (lf 3422724115) (lf 113254932594740) (lf 3422724115) (lf 3422724115)) (node (lf 8707854109071898132620) (lf 16375873652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 138554908754132) (lf 954876383787122766)) (node (node (lf 29140078370853) (lf 9371900864724097204300) (lf 29140078370853) (lf 29140078370853)) (node (lf 680007) (lf 846774597889441834) (lf 680007) (lf 680007)) (lf 3375389) (lf 954842293893496848)) (node (node (lf 7449485351) (lf 720654015100207116) (lf 7449485351) (lf 7449485351)) (lf 16980353237) (lf 3473761) (lf 1008922871206674460))) (node (node (node (lf 42334217707533) (lf 139646432886824) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412634141899923931268) (lf 6567806583544469602324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 138549404860456)) (node (node (lf 10671546503) (lf 1144026463994478644) (lf 10671546503) (lf 10671546503)) (node (lf 44535523156041) (lf 846773497975144484) (lf 44535523156041) (lf 44535523156041)) (lf 2056315) (lf 139651063988344)) (node (node (lf 57727649128487) (lf 1144052852273938552) (lf 57727649128487) (lf 57727649128487)) (node (lf 1777753) (lf 846774598292095024) (lf 1777753) (lf 1777753)) (lf 3457327) (lf 86869471903772)) (node (node (lf 1450129) (lf 7010501415318493364236) (lf 1450129) (lf 1450129)) (lf 123709622460577) (lf 3473785) (lf 1134993975837786142)))) (node (node (node (node (lf 2483101701) (lf 1008893184392478750) (lf 2483101701) (lf 2483101701)) (node (lf 4228276267) (lf 1062952875548573708) (lf 4228276267) (lf 4228276267)) (lf 1990819) (lf 107212047826960)) (node (node (lf 87420906365063) (lf 954857684640104492) (lf 87420906365063) (lf 87420906365063)) (node (lf 128107132035209) (lf 765703206855852070) (lf 128107132035209) (lf 128107132035209)) (lf 16040960233) (lf 13087211572)) (node (node (lf 10478164980977407000588) (lf 1008918473160097846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 123709085556881) (lf 6567806593440074252326) (lf 123709085556881) (lf 123709085556881)) (lf 139104664527069) (lf 774698303698042896)) (node (node (lf 59926403964965) (lf 950357388916310052) (lf 59926403964965) (lf 59926403964965)) (node (lf 1007643) (lf 855787295239290930) (lf 1007643) (lf 1007643)) (lf 3547567) (lf 1135001672419213340))) (node (node (node (lf 7231862348606289805445) (lf 9298113863140357341214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228309023) (lf 10738581518) (lf 4228309023) (lf 4228309023)) (lf 16443547845) (lf 113262784528412)) (node (node (lf 10035389090457605750796) (lf 9298077842039919706156) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 59928820162573) (lf 936845490254381104) (lf 59928820162573) (lf 59928820162573)) (lf 16577880243) (lf 10939727926)) (node (node (lf 15100813471) (lf 7822338331533634011208) (lf 15100813471) (lf 15100813471)) (node (lf 102762974726248130400632852) (lf 1098981674312433702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310388927) (lf 79172890689552)) (node (node (lf 6936768500368374268044) (lf 6494001586253917896712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8389402717) (lf 16376103028) (lf 8389402717) (lf 8389402717)) (lf 3424597) (lf 8053506076))) (node (node (node (lf 13490069641) (lf 109955995041832) (lf 13490069641) (lf 13490069641)) (node (lf 1614019) (lf 792721505279934484) (lf 1614019) (lf 1614019)) (lf 66527500509225) (lf 89620801847326)) (node (node (lf 1220629) (lf 138546787041332) (lf 1220629) (lf 1220629)) (node (lf 100949364644900102929465414) (lf 7674593222366639472676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523817079) (lf 1135020366734786638)) (node (node (lf 1026915284114751620) (lf 1135019264605880396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103367511432038938879508502) (lf 9002812842170206535722) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490077) (lf 1134986279257047056)) (node (node (lf 7449436199) (lf 8707529812508821061644) (lf 7449436199) (lf 7449436199)) (lf 778319) (lf 3162467) (lf 123153356161052))) (node (node (node (lf 95117487743109) (lf 1135019264605519912) (lf 95117487743109) (lf 95117487743109)) (node (lf 5302198343) (lf 8707655917696434176020) (lf 5302198343) (lf 5302198343)) (lf 15906726061) (lf 94568939175980)) (node (node (lf 1220745) (lf 1135020364117164084) (lf 1220745) (lf 1220745)) (node (lf 44535523123217) (lf 9002803831672416895012) (lf 44535523123217) (lf 44535523123217)) (lf 1007723) (lf 79168461307920)) (node (node (lf 57727112224777) (lf 1044957718224109576) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510288969) (lf 97868346441776) (lf 6510288969) (lf 6510288969)) (lf 3309875) (lf 3489988636)) (node (node (lf 92487031301390908245950482) (lf 6494019602851450667020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1013431976714698912) (lf 3375485) (lf 7822194193255813709854))))))
set_option maxRecDepth 524288 in
private def p18492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f426f84f3195a17ba665c38109fa08f46194c6587d60a041888c64999313842794aa183da05945504ca989fa0f846544cc78102006a662c075023916362b385f50b1a32d2661c46b10ad30c60708c309983038408d4cbf8416046a65ecc710439301e0a88c0686930cbc1eb83489977017c19380d297b30f8c1218bd899130f8c6444c6d850231b264cc38f00be03540698063011a00dc01982a10baf0dc408345c38bb6170a2d7c60d0b5d152e0a8854a8aa7090465a455187ca04ec64c40bf86020f041ee82ab017e15442a9860d0bd616bc2eb82e106a20fba65cc32d06fa038426583c7067d0d161978344817f01d417d80be98370cbc60d4cb787b2121c29345b787c2163c2c685db0bea16dc30882e3073614ea65ac165043932ce187829a8aef17ac2bb4cb189de328e651860097d30f845f44caf992a13ba656c60d0c1632a2655c4c9185d32a611d8534984f0e045ed84cb184d319e1ee83bf09f2319a653c5570239329607083c7099630c2651c6030be132862af85db0c0d327e27d84c90a212fa65f481268e3f0fa438f4c9d865a131c19f4c9b87ca32661c683fc992f0f7464385d30c0615641e080df18b521661f28858992b2fec2f84c9380ba016400d4c3989be30e2617c3dd07020efc6174c91844a32362c58c8b8c061652642c32d04ce0cea2c4c60d0b1114c62988588988331142f745c78c1a171c1af485789ca139c2104855873e31021a4c3890691213e1f2832307160fe23f5c6130b6b17ac2da477d890e0c8416b45ff909e1df42ff81390fd6215c0a288548e3f14042a145ff8efa213c2ff87eb0e3e32141bb885182160f8c645471f8efa323442a83e507fa216c1e8871f10a2323e045807513d931be1f1824318dd32363be885782160f8c42b838119170f041f885d10c1a158c644c23f17b12f862708be0990f0e041e083f090b70f9419484008bff1df42ff885b190b0e3442a485b909e0ddc1b3836510ae0f046418c6b10b5320e1ee84e109fa08dc633c535188e0fc242cc32907fd17fe3be85ff10b6091c427885384662b422ffc3eb109e320c42a8c2910a6216438f84f90bfe18343058c748bff0fac6148859079a215c2ab85ff021a047408d851100ea037c26284c718cd320e1f0885707020f041f885d10c1a182c12083e110ae138427e853499032d6412a81cb16f1214e42b83eb185221641e684f907c2138411b85350c1618342ff8511098e214c1948c0498ff07ec5f24c7d89f2310263dc3d1063a0fe263ac3e109c631d263cc43702b931be27c8c6f17b131de1bf830707dd30461978c108adb167c2b64c75848214d2639c21b18e317d42c64c6f97ce3102633cc6710a131b624d82ea98d70fa41238131076e150a625cc4b0ac531a628485070841130e199850709852e0e0f18b8298cf318c4294c6581460bb2631c32f07aa0d22630c32f06910d16135834498bf0cbc1a245d98bb6176262ec0db0401316e086811a98b30f8c049812a98af0e8417085cd0c0616c262ac0751445314e0fd8ba498630cb46184c518ba6180c3008c4f89f61442626c49709321082619c3e11865312e30685d098670fc42e8860d0ac6182c6194c498226026c09745918b3e1642623c5d1188b18343054c4387b2121c2964c4187c2138c1218534987f043c27d83e301da07ec11a82250b2a180c2b28126987b08cc5d44c3b8c0618022dec6050b7e0cfa2d3c5bd0c06169a2dfc5f50b7d30e61f084f9184614d461bc601186b180c3074c33824e0d7429a4c31867e16fc2fa855b023530be28883f117e32fc4300456b8bb615aa616cbf3023530ae301855898530f4c1fe4c2789de30962ec85db0bf1308e27c85109843046c60fc5630c1a155a602c3e518093076089813082b300a40ac4c1b87aa09ac1a34c1980ce301a22cc45908ae0dd2027c14f08b2013a14bc033011906c621a829708cd06460a88067036206422bcc46d00ce06d40c8456f8af215ba60bc52108721242047c06d0771022e0458003011d3056236818c982710fc26a43f786c60d941fb4c11879e0d22167c06b031d0b2616482cf0771303e142801a82db0e1c1ba404f809e05b21a1c03b068514c630685ee8a5314a41d4853084f7097c13d41b9829a00d40dc815a981b01240b545798bfa15e22f3c16702d2002c207819282c705340b14555829a00f4221816085d3179c23d404b84c2012c17484530511152e236818e85b7097c01e844304ed09e612f803d088609e2071c0e30a96155216ac2db074e0b522d1c5ed0b45302e0a6803d0886057a2b8c5ed0ae1302623a806f0321301e238818e82c7080410180050812058a602c3cf070a0fea601c60d0ac5300621d8526815b0d7c2b385f50b9102ae055800b01592ffe39f8757099a1d7a4ddc06b08da064a1fbc3e507ee15041d982ea85e305dc0b789ba85370f9c178429785360a5c1ba42a98226006a151c2a906c60a8a1a1c25f068610fc13d4bfd8ba62fee30185bc867b0f1c19e8bf982322fde2df85f50ab52fd61e0811907de2fce2ac8bf18c06174a5f7c2ab05890bc614082f097db11c40c94beb87c6043c27e812917d314d45f3c56b0bb618525f2c10d04492f8e036819097c307ec10d4bdf83f608425eec69f0d3a10825edc3dd06f20eec1f84bd981da049a034c06500d20ee25ebc14902b1) (ReplayFast.packedGroup 6 0x17120ddc1bb02bd364e1f583e90491364626f84e10e99363e1dd8d1c9b1b0df426583c31a39362e26587409883132427c8c410a6936262778c25984a0fba6c3c4df09c224da51ec093147936161338c8695272a4c5634d8386260ffa549c2091525185e2c886169b030df46bfc4c7078a34726bec31d07fd35ee11b8be09af3237426388de991b32c464f4c7389c631cc308421b83f608dc2718ccd191a086a6bbc10d079a04726bac3810bd534c61e08d30986f137c27c823d0ab230dc29a4c5981da3162305c60b0ba135ce2af85989ae304346524bfd97fa32e26b7cc4b1ab535b61ec848705a135ae1e385dd17b535a62e285870421359e26384ee9acb17446228ca89ac70f1c5ed85d3185634c26b0c035010910c6218852899db33b42e84d5f80ce063a6aec2630771356e1dd83ee9ab3126c1754d5798962f6a2efc4df0bbd2f9e5f385389aab13346274c59847e31626a9c10f1aa308e40944d4f806a057a6a6c4df09dd352e21c84d8873b02541ce82e29727025409245a58b4a15ca540cb9306722a0213bcc6118be149c073843b04ed0cf613380e1067935260858bd89a8f16bc1704d458216049a6a1c28906e92fa60768be8990f0f0c5f78c870675350626680e1150934fe0768c7d09c60d7c30842d984ca0b6269ec557180616bc692cd25024934ee20884d48b3708942cd86089a7334c469bcbf319d112ee25d84d49473025451c4d3580c60212699c28105d50b1e1cd82c69a63042c08d4d2f8bb20fca696c49b0a8133de2408cf69a570aac1d04d29890e0c8425a45fd84fe17f2616cc2d07dd100e22f8cc885d3100c1744d2798960fba692c35b05c1348e11a810f19fd0e761ce81248bf70e142fd4d2187160c8c2004d1f98560462157c38707ae121c18c8c1b04d60aba68eccaf067d346e01b82769a1b34343094d1985be1fac29945ad86e604c22aec5ad0ab92fa60878be89a2f16d42b44d1586ba13ba157c2d105aa0abc689c0330109344665c84cb195d343e1cd853290ab300c622885517b11806300860e9a1b16d41714d0b89f2137c29945a78b4e0cea603c06b180d342627e8d0789be14d2682c4950a7133662628cd89a070abc1694d0189be319a67cc27f05c100c6018827499bb300c2e88ce899971fac16f4c878b5a1702641c2e50fd614da63bc5d307dd31b626f8c3189f214d226dc43f04ed135e26d840909ad2fa627e823517d115be5eb856f03dd30561ce82e097eb11540b54beb879e0e141fc44438886057a306cc030ba207fa301ccf90a8117f615582de8bf70f3c1fe45f581be318a016c02d00620d1a2f9c3bf19b917b61e38c30867b0cb419e45eb87ba2fd22f3c10f1995154e27185528bcb0e0464145df847a2faa2edc30f18d9173e1ee8c7682b310bc0ac45cd879a308a2cfc3dd190d0fd60a885e685e3054460a426982ea0bc2094c3e3025107fe1ee83f48297052c0ff425d84ba09a2170c3df05c10cfe196833e86770cb419d43f387ba0fca29ac3e10a6904b61f1812c824b0f8c092412b87c604aa29bc3e10a6d14ce1f085328a770f8429d42e587be0b9216fc3df05bd0b8e1ef82e28b37167c2cd45878b3e161a2afc5db0abd15362f6854c8b4317f42d045ad8bd616b22bac5eb0ae90d7e2fa835e8b9717d42f945c98c0617222d5c6030b55160e3018582874318341d045938c1a164a2cec59d0bc916962ce85a48a9f173c2a744038bf6177c20143a18b960e822e4c5cd07410d7e2e4835e99ff03b4093c3e3024d0fbe1ee83ee868b0e1c1ea83448a730f8429c4cd5871e335260ec3eb183933f60a3885898bb054c62e42cf82a20b3a606c14f181930660a88c18937705444dd4bed82a22fb20b0c14d02c109ce12f827297c705445f1415d829a05720afc14d02bd056e0a6815a831705440c543ff87ca0ffa1fec3e507f90fee1f283fa87f30f941fc416b829e05aa0b4c14f02d1059e0a78166869b0cbc1a64347865e0d1a1a5c32f06950ace13182b284eb097c13a427784be09da176c3e705d910061f2840085130984144419382a2064a0c6c1510319063e0a8818e85df0f9c17742eb87ce0baa179c3e705e515261f485488a830fa42a0454587d21512102c153040908060a982008407054c101413587d604d2097c3eb025d04c61f5813082670fac099454387d2150a2a3c3e90a8d130e27284c28af305442bc4c0982a2302267dc0ef020d310662084ee99f313442678c4c99ef11f442b4cf58896119a653cc8b0ac931261f58c488b7b13342de45638ac618346534cf38ba6180630186010ab30f3462743f1879a0f741f885d30c061564678c3cd18b533ae2668cea98df042c63745bd865a0f342de4cef8b86181a63dc3e518f516f628880e10b79325664a84f08137026c04f801a99db18342b18c8899d70f346184ce987ba0fc2673c10b191133761c08cdc99cb131c6704ce389c213ba670c4fb185d337e11d8c6699bb13bc2f88cdb8c0618042884c79829a31e266cc0df18c1335e2828503084116a62fa85a88bbb177462d85618b3e158266ac0f1026e017c0834cd389e617bc305c60d07c2182c29a4c2987ca30a2668c60d0c1631d2667c4870a5131d627e8c74986b138c6668ca90b2b30d42ca4c33878213f4086823d18660d541a98be8999b13f411b8c7e93cf01d44f34cad87c2)) (q (ReplayFast.packedGroup 6 0xb7c1a883ee892f0e2402e80e7020d10fe38f84e5092e19ac21f80190c3a08145d2485782a2053c0a98a0f16b22c7c0e98b488cd7103424b871f09ca14042a2866b093e32f2335c4970c3a05440a9814d029e19ac42b8ae9160a076c56d466b8cd608cc0a9861d1751215e42b814f02a605cc599485782a2054c0a78b388d030c0c6f7446b88d605f40bb8181136d11ae340817f02e626fa21fc501092e11ac2a2871f09ca215c5d38c01087e33dc294448d891a2e1a340c6811371123658781a3144510fe2808497091a096c38f836f06ca151421c843f1b86309408082a516b530062188c4c974f0f5c6004b5b89360cac25a448d87b212342964b3996b62ce40ed8ba690af370428084970c3a15140f98a9509822d5c5cf81db166511ae24b871f09ca14042a2885708d632f6296852907ae13624face1f197a280c0cf89f4997b068465e4e1f943e2c2c0ce8b629b831c7c273816899870054004808c963310f40af461d892e1c7c2728cc30c3a0f5c58c840d09b214a42448e330cf52c6658c849717592c6624b8b19043e2d9a62ac13902612c6624b871f09ca14042a28b1918a935be1bc8d6e98ab2a545f68489002a019c2948c4d0882072258cc5010a8a07cc54a461d892e1c7c28085450a5a11ac1b28dc1163238941b483e90c3a300400a82630772045409c84a304b5187628084970a5a330c30e84890cf518760098e29092e1c7c28085450a5a11ac1b28dc11632387c6618e33091e021c0fd861d0d5e315431b4e3383f619fa714c5010a8a125c29684a3092e3092614c1451851384e220815c8b0f132c2c34cc38a0215140ca8a95092e385265ec1a915d531de01a815a984b050412d4c01892e1c7c1b285010a8a37042968b19198511c62388190978b349c092449784ae125a58cc3d709a2300462f45ed821a17b257fcc2b18ed161e65c80e10b8a161c1094af195e22c640cd8afe93f727ec58c81a715fd2c6e58089fd034e2c6a5b9c21f156d125e24b822d0a02151454a8187156d2cb65f183b896472bcc10481a516ea14845b94a2596d62e3c0cb819b03322c4c5e281bb14492af661284f295472cb40cf8ad8952b11c40c6468182f22b6224bc497045a1c7c1b28c290a0215147148a9511560e043c8810d0cfe1a0444b84e5189a384c65288a8952b09540fd84dd06e62c8c2ff8aa30ff608d469180ed157a2a542b3816f19792a8e09a81210466059455144979c5208b424b88ad155b07ec45144978a02151438f8373045a125c60e8135031604840c38aad153e074c12a8aa6892f38a411685010a8a38bc24b818d030e08e45564e318f5e07ec3df4e2f902a07ec4104e27921607ec4994e1d846a2ea2583c10f17c208d470e4af59c4e2bd45bd8197160d2bd60cd819f15e938b600880e89c4f2d745a481a515d12c8e1b9836502b600bc01c8106941f283c0e681db1645283e5bc81cb166927ce71389f3032e283a715c37d194938a62608ac89c4f06740cc8af49c4b005c00c8856940328045a481a315d1388e21e815c9c4300cc0744e1f800e002442b4e1d8b16322c1104e1b879601e408f412188aa303208bc117072a048270cc38119d1385e6688ce89c2b061c5b34e1387ae120426885269c230b8c707c39107dd38361de83ee9c17091c04d4397872e0d7a704c08b13d9381e01b8e0580c6021a701c067010d380625a82e7095d37fe01c834c9bfb205427088089bf700e401e83469bf305ac2a4c4e708aa1522668ccd10ba11436296850d0a5537de18c8487096937d61df83ee9a9315a42da856707c6025413f835f072e0b8268fcd1f0ac9130610184c1097e150a5f3c24317ce352225dccd7097503de1b880f705da0ac400d4c1b870e306a6f9c2511589332e0198037068d180e24a827f0556332c29d409b9bba026a286c50119ee180a04dc09b0553377409a813301ee0aa2163c8570a8d06ee01a81ba80ef143403b82c69be3042c6768bda9bdf099c1dd8bef0b5631da6f6c4fd0c1537ae0358bec99cf300c6734de986360a8a6f3c2d1076632da6abcd5719fd0a1e14380a105d937960d28aec9bc7203417c880e9bc3132c56b4ddf882e13626c7c4df1b1d35ee076861798ea185c6bd4ddd822203d409845a58b4a09726edc32701a9376608784fb1b79375e11a80ed17c2043c6eac58f0ad604b22c8ccb90b222f826e9c011031d374665c80e103f635a22f1c46100ae153c2f14dcf89b211046e54dcd85560b8a6e5c1c10392019c0c94dc987821792688c37d1a21371e244852c9b8b2f846d88d22998b0f2c6624dc387a6370638f850109ca352e2958d4b0a590c7e1e8831e9b7f01d46434dbd83f608d46488be09b77138426f87c29b7316b41fe836786ca0d9c63545ad87560ea412385ad1b6f091c2a14caf898e32ba6bec3d11af90e2e1c58db5864a10026d9c37d192b325419f431f863e0ffa5e7c267098e2f3a657ccaf06752f860768be09b6315ac2c74daf899233825f0c23517c136b61df8c8c9b5708cc0c38b6a9b53138426f893c991b13246464da78992131c4814da5891207226d1c197034a2d8a6d0c19f1701367e01c8d9d8882057a6cdc4890381366601d827a9b2f0e4c6744c47988e0fba225c44d08960dd2218c433086136565df8ba504122c3a549ca931599182e30583ee837710f40dd45918b22) (ReplayFast.packedGroup 6 0xb82757c301077a0fbc2e88c030b5e0aac692c0951a4938462b48c030b6a17447084d59855a0c346ac4d51812635420acc2ad02b11df61ec877c99db33b41f74e9b87823a6c1f74d379d4a183a08cc3c11a6e0462756c08317512ff65fe8bda8a730ef429c4eab88be13f46694ea989c23222621c50118853a9e034808c989b31342a14ea59916089a751ca9d02de2a92750c1a91581341e2f78d070bf13986730890e89b70d1c26d8c6099a7137c6694e9f8072056a016c38f01ce00b2683cc450bb2341a42cc3d310b139fe18d8e7e9d3b140465b4cb5996a100a66dc4fb078a336a74dc5d3185634c265ac5ef0b123226076823f196910e621d843918bd1636076823f0b1a322274cc5b90ada049274bc3cd08f23a34650851296e72dcc5644e959876327a275c6110b9613aa749cc9f08be38d26b3c37d1acd32be1c18cae9d230df41e284c719c6328c6274e8f864e0a82201c3830805365e19080d49a0f365c6834e8d879601e408e4e8b86420b5268ac4c51a29038e06b80e29d13102c00d485b84e20d322e0c32101a115fe1c6885a87f70f4418e83fa81c7038c2bf43f7812a02ac51f43a780e60472137c2670b8217f201fcccb010d00b6137802d199637ec01f436f87ee126c18983a707520bac1b785408bfb0bdc2fe42c5855615741624e87870239f264ec3c519393a1626b838515ad3a0e22f84ec9bd309ac02f8de89d0337643de4e7f81060352192c325180939f61df8ce89b130efc1c08d889cf7172c2764d1586aa3452609c3471826318273ccca1023939d619384b49a7b02541558d3d023937866f087b08b83170473a4e7784ce39d61be83c30675399e7338da7121939560d78e5484e710ec1394ba983ea2c62140c281062238a2544cba91512081c5894e679b4e132c4b34c5784d217fa607c27f130e315a1fcc261181d0e162648e66850b0e14665828487ef126c1898d8307ee0fe2739c5c90ac939c6263851085370c4414d4e6f8a02371a2e0c5b50b810bbe24d82ee9cdb103420f84d49cd700d42204d3b880a34ea2cdc59b189d39a6209841d09d233ea733c4c71211376e2028d989a3b0df468e4c119bb224aa58cc05f1bb5116601c8b18809b059c0b4804d08b10a161c28c1109b6088a037c06f032505b6142816c9ccb30241dc4e63829a05440df4e619b8a24da72fc23d046a24da64ec37d193910f621e81609cbb02541704e5b89c2137c43b4945887210ec1a6461d86fa0e0c4a2453985560be424a861d0a71396617c8e0c9caf02840694e5580ce0222729c479072539462aa82a2888311040b04c4189be3102727c4c714b10bbe18b82ee9c9b09445674e4b8a0214b2724c2f917dd295e04b8a5691b3131c26488d89c8f08ec3054b5b96b612ba722c23d1a11390e27e83050c1539061338bc69c7f110426a4077987616ac1e4847900ed38f61828e0c9bbf101c6ef4e3b89960cfa71cc187044d38de01681069c6b328c2764cfb84c20cc41ba4bc980f601fc00d436b8712039467d436186c20dac0834af195e22f240d2819716e12f265cb819f16a52db650c833913b92d3e5a781a703322db25a7cb9103422d3a207c407081e119a028c0f300a1175e133845f17910d8e1b185d69c670a140284e29854e0a8421a827a9c4b011401580609c3f183c64582249b9b0cb41e185c88c831904321801a8b4f18e431b801a89eb169c14944ed89da0d4c27a46558fd63732329c6530caa006a702c6630cca006a02dc0f300b6041a657c3c904ce32ba6fac3b5025d363e1c08d8e960f07ec5834dbd821e36f26d0c1971b4131560788c549bdf00bc0ad45db80d6062a0acc3e90bb505260a48158835706ac1784223870a088a614c38d185136e609f8db89bdb0df42de4d6381c2358a634c1450bf5313627384e518d231342a2416d865e05b216fc2fd04fe0b7a658c4df1962308a2decceb073e16f26e1cdc30d2e131c3514dc3899613243734d6f870a0f3c62f49c9863627226b6c25f083a102c1c484d518bd2b8626f8dec93870edc296450f864e2722134c46b0a1e09a4570817b13852bee1908afa96570c3457dc25f04c635b24e4c25f04c2017c1c782a08a2f0c5c13182611ab1143e23589c915f605c459542b19ade049a04ec09d05620bb2111c3cf068d0886111839f044111be224846f08410e4e28783930a2d370607681249ab70fcc625812899ef08f43fe4cbd92fe25e24d4c2391351319e0008003015d309611c823b100d26a61f483eb046608ec412497d8316063400189a892f325e44be49ab800e02324d4c40702bd26464c8898e9327019c0c549919326065c4c849a3886e353a4bfc44f02d11a061c1868092f325e44bf817b134525e60be8978933b1eec11b87dc92fb26744be817f135525e60c08978933711540b4497b8092059a23dc47b135225f40b8899c88f711ec0b7817512f111ee4bd817b133511a6234847a9803011c0b34be9808e113c0b54ba7875a0e8c6e34881813222025acc4e317d114de30e85369693011c5fa411982160f0408c4b3986f2356a10cc4e306f2319a10bc21906ba085a58fc01f17ad0b3e23681ab059d183604a83010c1a04a2582c27f05fa0b8256dc02b01823812507c37f137f0bf41f749b986fe37d24dbc37f03fd1c7e0248df88cd7138422f84f08c3b184c30a85b50bb2))) (q (q (ReplayFast.packedGroup 6 0xfe402d8e37014208b41eb88d7068612240e0852f0a0a064a050c05f028207c41b58e8917920b1402d80df00fe01ec1fc8071064a39fc1c780a106220e54153812d0f7a1f843d68787099205941938cbb054201241a18b44825b05040f8805f1cfe0dac744807100fe01ec1fc8bc900b6037c16280a106220e541538325025a0f2c1e6895a825b050402f81f11cfe0c94744807106d601fc03d83f91792016c06f82c5072a028418882a70216099408f8557180616240964265926a247c1e6829b04c904b6076823f025a3aa4440426580be0e3c4938bef04ca3a3a153c381054e042c2f542a78aba0ef41c082a70f821ee43d18099055613241f78d890ba20d646a342a7877a017c1c784e1064e0a9c22d858f87022af22aec7cf0f4e1edc26484e11b110e5618880a100be05040f8836b1d122f24162838f00b601fc03d83f901be01c41928e7f05ea034c153809108b60e541c081190aba138427985ef0b12163c17c8ea90f05163e75487848abb1ee417c87b689db1f3c17c87d4872b0e5449a888d0fc208fc75480ed021637521cac39510e21e1c076823f02160f3468f812c872b116c1ca87bd11b6042c1e684c9023e39ec2ad439581da08fc754858f0ad604b40858c4c8623028402f814103e20dac7448bc9058a0e3c02d807f00f60fe471b8325065e39fc594831105ea034c15382a10092116c1a18395103e204c42287f302ca13245978ae302f627121cacde3072a0efc26484ed1d2a17c21cac83905f220ca188c05f00b60e3c1938cbb054e0a84024845b06860c441ca88230fee05944e0439587020efc1f785d50b9613cc27684c91bf90c4640f8813108a1fcc264816516890b161888e5681430e3c02f814106d63a245e4807f00f60fe471b81f11cfe028214dc55d023d05b649488fd187e258a050c14100b6037c038832f00be0e3c5948adf0142266c024804d02d20a6c1d183e5089e34ec62f897904ca0b12050c0f300b6037c038805f071e38cc04880c501420a846028265058a16ac23d816d072916ae490893312520be454b8abf02f626d2162c89110fa220c3c4888b07920be41628d30872b03b411f8c890b16163c2d5856b025a0e5408587d30fbe39243e64b2987d6027c026805095bf0504079832f00be0e3c3fa88211062059456f8cbd00992b7e71980c50142301441b884305f227064e08adf02f62ca2744c141175136b63f987ed1b5a1fda71bc55502c210dc1524bc582160e041e08bc49ab70e0474d4c4d9bae1eb25adc10b1ab5235e02f838f1d1d10f621e81c502b517ce34e8255175910ee1be8381120509c626f84e111c109b643688670efe372442e40bf827203c41f5824702620ec475f8365017e10fc43588df009a17f205fcebf06ca36e409c80f1048e04c41d883eb017e236c119804d0b6e2d0a05fcec309f63afc26e83651d1204e4078824702620edc1d5843f1b7202442a2849b1c6e1a2c34488d7189a17cc262875318be154c138843b04da10d404d8b5b11aa1ccc0f380be9c6f091c09c897b1bba080471b8ad09d87091c3d1877f12f617f275fc13901e231aa756c6070bb22ce2744c0f10272091c09883b70a8a048446e823310d205945a14e37954a08545644bc3829a3a240b0469d971e2d0c0bb817502de2f0c4e98b130cab00bc309c43702c117f60b28233168516de46d816510cd16d619a832f01d1154e1c480e71c6d0d6e25e8202863f237427e80f1189207dc34e869f09c6154c76080910146027c1ad88fd092a14ec30985b50b6e23cc18f8ddd0136324c04080d48b6f17f417c88e90716242a18fc1f7063e242c17e88e91d5a092c451886902ce05940f48b248aa70c8475f88f286b7138c34e869f0caa23cc1908ec1014623f424a853b0b6e184c2da82e506b6154c43446558d3a1a7c75f8ec1014623f424a86550a753b060788c49025e034c0888c929d7f0c5c19388fd0c0623a26e0c10f1b812bfe1e4807515fe35da75ec06b03253aee65c80e10b8a158408b4eb7800602a214ac35506b60a5274cc1fb02ae2c0a679ccf317b507960b281e49a4b16bc6018d249cbb0ef418283f29a570f7c1de8d2a9c4b0c146938c5887330e6409641ff86020d442e88e9903fd3846147825c9a930e046d64c4b9a46312c743439d878233a21a8c5af18060e72171c5691c2216d41a882e483ff0fcc0ff839105c5345e1df83f28cd70c0460a85d11a2d18761c1866a88eb0e0430e40c18182389202dc38f00b501be23a806e84ef0f5c13b4d3f85fe3522301c2f70c0503de07a80f687c30f8469f433d86f60cf2628c3bf18a239f268bc09506023aec0ff839507220d440948d171cb90b8e1aa82e29d330e541f942e3812a3a64171485590aa3ada4dbc307136d3aee18083f3182a1742241c48309693ae60e2843d037d3ade2e883f29d6b312c1f9485b9b3a216c0af4333866a0ccc1024d2f9a5e1852759c00f002a098405282ec982b16bc6018095025704ac094835b182935461c08d509d63300c1844d078702341a231c46508c535761de8cdd99ba0c22231c46308410cc61988d5c82db13740b64e3b8816107426c4e0f8996338a6a8c3bb1c752fc65f885128ea7236449784cb11bd178604c87528b4316842f0439d812a0e741ad82e48613043c6a842ad855a0c2469942e18ad2300c2da85d11c1e) (ReplayFast.packedGroup 6 0x31142e9853506a633a20a1c1430539193e1c184c71b09191e085807505f634f2319c0750bd70c2460f8d768b730c241828d268b67329c1ac4335877a0be419a45ab847634122cdc2cb1c0d16462128e108a9315240b441e583da07922c6cc0908da2cb229bc55d0a6d161e4058267102115b6078812e8ac7157440a45378a6e205a276cdc309d915762ae8849099a20f22aec4c9099620fa29bc4c7102114be2978a8e8a670684573452f954e06744f240cb97fe032c1c344ed8dca1a7c26686f48987131c26488108197131c6c540c38196030c09744b7896e368c6d08b4a896f2bdc585819b15d51216263855919de327223fc08b07b201a2235c04d1681016602c805f01f6350a210c3c71981106e09d829c87f3125404b8d0d0a650f6e653835e87770e0426f8cde872b0ea407243878e761d141c387170e0e04343ab83bb0eaa30a46dc87590eb613ec1ca43bb85aa1d640de875b073313f41cac23706d90e1e3a2873b1b8a1d5a1b6c1fb1c3e31d21afc10d1c710d6627d8e38868713ec5f2433f849609545c74335892a0aac29b43258702340218fc98701590c6e1f185b30b720d7c2b68398862306140e142d589c23522159c4fb0b350a9e27d81fb0b350a962ec859e85470be47068d2b0ba10a864a2834d18c20b341c38d1a853b0e34200429b840e082c54d428389160b52140c29d04c909ee0428065025d09b6136886884d709ac5358b0d04162c0a135c26b15060824542426b841a081c5d1414b896e052a06dc1f70282036c64c4265886a119a0dec247087d05c605183171d8104666b9811e81e7044409740e5828a326a016c05f071e0f541358c1b063600b415080e507f201f468140ef96e62b4206cc17102f62cc203fca65040e2b2203dcb0f150e081c5d2405b93a20a3c5d7404f801a004405440178a1e036c00b807b0282017c0f88e7f071e3a24038807f0502016c06f80e9001a013c06c838b11b6242c478890309c20f0c0798813013608c407740f381b2036c0a081f100be39fc03d80171d1201fc03882810a1e016c06f838b11e2240c1e188db121613841c780e9001a013c11a80ef9216360468e869d121a131412584890a5103661c7805f028207c473f807b002e143c744805b00fe03a4006804f01be036c038828101ba0e2c077809b049603cc06c89331c4e0462079c1bd123d03be0a0838b01b601ec02f81f11cfe03bc4ac891f0f9620bc2c8895081df0504744807b002e143c02d80df03e2017c73f80db00e20a041c780dd01e5016e02f838f00b6041c0778bc881b30e3c02f814101ba33540788e0b01d2361c00680d9009e04bc06282650786132c6d9845b1ca211aa132c92b037b07ec08cc165166503ce1c5807f03e239fc07981190136092c13240f3871601fc0f88e0b04ca08b40dc81bd04f60f0c1418e271cce03cc22d8e748507273c5bf817b161109964e88b87174a05ec0fd826484f70a0c41d411984f604646c38d8d125635ec4b44119926625cc08c87de850724ac4b28dd912cd0a061c781411b6a221443d888b0f0e219c1e180e1197204345fc40dd8402317406e810684f7207c421882f1076211c2718d8c84cb24cc3de85871255086e0b38268809f05ac6ed804e81e70df419f8c950b7e13843028c4f1269036e00b81410a1e036c07780f317922ea20dac3bb077a0f043e440db8282036c03f8ba8809f013c0b5844f0549036e06d81b503e2121473a41b588ca036a096c22d0a51036e0a0805f071e041c03d81f11cfe36640b080db05060a94150845b089e0bd40da821b08960fa423d8789025a0eec1de887884370cd407441b5889e116c1e080e9066a112c1f583e908f604b443488871ac61fd2096ce5b0b1d036e0a0805f03e239fc1c7810700f60a04074800d0022036c1258ddd015e32ea08cc0ed0435036e0b081f1025a0704244814102c207c409681c10a1e005c02f838f020e01ec07480d901b639fc6cc8011066a3a24038828101be0fb41ed84d704b608c4193847f1c520a8c159842106da116c1dc84c309ee04641328d950f5d046626b811907023654669890904e235fc48a411989ae05046ca8913120a23cc47e831f05f20462096c14100be07c41c7810700f603a40088e89036a0c9c0964265870236ec27985f90bb209942768d811a921eaa132c3811c1a157208cc3c106f22ce408c85d3102a212461d8d54825b2fb4258401780f6050402f81f11cfe0e3c2068007002e09ec09680e9020d04b602f838f06e23a3a03dc12d03e2050465d8091175201c4193805f00f639fc132829b054e193c34486690c66042c162c4e10b190a9e162822d054e36bc36142c5883e05440a6840d02a6070424484d515250a9e270822d1bae3524331429b8d7e197c323810b01da0f042b1812484cb107c20d814f082a10340a980a304ca1afc5ee86750da21b6c0fd82f902ca2cda132c0a303e20994344868f0d2602fc11984e10a721a9a132c41f02a205340a7840d04ca070424484d5053613846a486d50cee1b7c17c816516790a6e36186af0d66132417c8bb084cb106c20a822d049606f462a84b1076e12746db84dd1a921b0c0fd8856825b07c40a0807b029e054c19286710d321aec0fd816510ae092c599407b8a1e01ea050c639046a18b203dc14100be0dac0f88e7f071e3a2403f807b1792)) (q (ReplayFast.packedGroup 6 0x190c1c386e705f22bfa1d0c63f001200540a28c29053a31a46be8d210652021c348864f0c860e1c373810d09f60e82327c145053a0bd46348c29071a0f9431f86cd0c9e36e439d46cd8c7e107420584d304be00540078123014e1b343418621179e18a2366c7310c75193e316861b0cae193c332469198d21b3431e86b10dbe1a4234bc6e70d720b5434b475984be0d1c1a583d7098a33843624609879a33c42b08609189d1cee0788e688e63192c324825f083a102c32184d3179d1cbe5b38b8703362ee2141c32101060a0a370c3d51ad91b762638d671946156236cc4fd0702391a0a1c3290285088e1118d9f1add1b5e28083e907b20cc2305c60b15f22bb40cc89f68d6b08d411b86668d2b34bc63a412b877a0aac18083df021e02540958eaf069e1722343cd271a891a16087810d0c591a0e04a873a874302c41ef82b505560f2c6628075010e155c4c083a08cfb359c2638cdb0be119ee1c483468c7f18fc34a466f8a020cc22fdc4df0bf518fe33786d70c7e31a436c463f883a102c33d84d507ae1b7412f8389068e325c31f467b84be19ec1eb86c28cf71b7412f8d6f0db236bc370466f8032107410286dd0826003c19b84cb1c761ad40fd866f02d6059459d463186f633aa317c3af075a0dd2225c3a3074a112a305c60b034606745a6460b9426065c50246018756270a2eec30d015515fe6fd86128a8f0f5c62f4539877e3ab46aa446f81d2000475b43ff98da131c300436d83f62b221b5cc2b1aed0d4e73e83531861090622f8cd2843b122c258416382ca08cc5a180c384962d0202fc1f7018604f42ff81650482138410e8d210a1e335465d8b1901be027c4bd80331b02017c33d82d50d05017e0788c4900be142c00d822f06d6058c44f421d827a030c2ff8165048208740b2823307fe07ec1b643ff91320e0c65688a7048e02fc1b9436d842e162c2c48c8b0bde0d0c2018792848308cc2a3810d0f39087622f83fb116a0b5444c40c3827a03740de80dd03ee0ffc271821d07fa03c4120836d078230d433e867b02e2227429c82df113622641ec848701863354016852701be227c2628d8f11450db6450810d09fa0db21ffc3fd01ba233445885ff03ee229c119816503f6085c2c485ef11a20e042018cc91176116c6fb80da843b087406e80f10c5e18c41ff8799092e026c24383d90496030c29643ff8c5e18c419080f1090e0cdc0fb8ec1096a030c65b84b1014610cc22484d905a3105c24e40c38642121c1ec83b3076e140c3be82d1018612d4258843508dd08763ce879107fa1e6c3d08795077a0e042708c7509fa08dc308860b18e20be418187970f26028c63283b50bfe04bc0b280eb04390ff661480dd915e0ff446580dd06f22f6c2ea85cb119e383c45240dd87fa232c06e8731118a1e7c08683ff117e14362ca8e5c87ff0ff446583c107fe22e460d80df0bba0ff4465859f119d0ffe06e873107fa232c4db85ff115e17542e58403119d0aa675885d081bb22bc3cf83fd1196037445c837f073a233c2ea85cb080617fa06ec8af07fa232c342879f01ba231401680da81bb037440283fd1be2232a06ec1410d0e1a141ff88d3048e382c02e857f11720e3c15480dd0a1a17fa2bfc0f102820ffc4698247026a028c46083fd11961e7c1e086870d0a382c24b88c5119e283c2e98bfb197222921ffc79f115e31d43078c8b199a22921fec1450afe0e343cf873107fa0f4464788be87f734841c6829d06520fea185c3d106160ffa1fdc72f0f260fec64788b28eaf0c4c20045c78b8e16ec73b464f80ea193a3aac10f1ce637023a2c3d101c91cee03a89d68e2f0c540a144f59bf6367217bc37b04ce0bdc13f84f48e0f042c6988c1f024d16565f98cc48a77138c27e8ccd0b2a14ea36fc4cb1ba11b5665c80e11ad116461de8e24897b0f040858cec890700842c8446588ca120a092c1250ba20d541f7416383f62ccc1018c5d02c612f45398add041a2cfa286c8af114a09d60b2850c807700ec13a46d19bba080459a46af991236c462c40db864e036a2a3c4fb155a115e648821682d305a44cd84570a8d191e08782c48ad715ac6914373826a04cc1b983b71b6d0aa60b4897b02ce104c00082a88a1b07ec1198b348663005400c811506610c3e1878d3288871044233428f8796191a0bcc3d70a02143201ec32317d500e60c38aab007a2abc14786d5151a06543688ab502b606e40ae8001000a00e401789e3080a102421b8a5d13620b0c55883390e0e110c0bc816b153d110e430834510c900f636a8a8d007a0654221428f8daa2a340ca828f18f22ac2147c6d5151a065474f86df13621b54546819518162abc1478a5d18ee278c161815b000a384c0ae8ab508120ce435787078416081455446af91ca238c1ea86ae8dbf1b5454681951bdd1b6e00580848dab067c55b46d1832a384a361c38918bd1afe35f89e3032e278235fc1a303322a3235dc6bb034e068455346bb9566066456046b393ca27a40cd89e2825716c42b2812a8093012405446af807a37fa353c22d1b8d0b9613f82ff05c91a6624a8c828b5f138c16f439b8702137c1cd83910c150b7e50784950ba216bc6228d0f05bd17ee6b28e18828f051c2fd469387a20c2c169468f821a0e8233bc10d198919d61eb83b88b9b32842e6465f9806351229ac5571856) (q (ReplayFast.packedGroup 6 0xea46158c3b0236336428845b394923af45ab456b8ad616620d9c1b305e116b63c887a104861d9a2d3c0030325115622a816b00162fb22d0c5a108c1169626684c91185166e45184c7113d14ee01985b48a732e0450881a1169514be29781a3034e0664577452f8a5e27e40cb8a088a5f066c0d289ee814b003c00a80a486f70dec64242bd857a289c5e382bf17950af62978bd1057a28b2297c2bb058628a205cc01d0172015a28bcb6d1429143e35f852e88eb024c2f0442f877e0e046238d0a8093018c06282e7009110b609e8e0a82930c1457f40298052052217bc3c305ed0dce123837287ff03142cd438f84c60e3a1e7c02f08810e8628b80a0872f2cac0504277871209da1c8c3d510b50e3e75980a0850b0f3c14242e58fd60b921c1c3c10d0d0d9e0878309047216ca04dc0f1092e026a1a8c7b3045a0934614890f122604341c083c119d2174c615811d114e01cc1a8874286bb00ac69a435180e201e447b84870efa302435d434f8056019c0648084829310bc2d28148865706940d389e086372a045ce42fd87b208ba099c5db02650be62168b1e826704cc089818a85c7092c6ee42e187822d6a16fc1391b8a21120b0c1610dd904a61be832d07be09fc2e34125899218d2053cbd5179a0ce454540958782042c180809505c60d4409240a1814e028431f812918521ba416f86c118521ba40878419083a104c205823501da348c15885650dca322c1eb8649015e2f7466686f68253029c050863f0cc206f437b86490d8208dc24a853b0d3d029e050863f0c9204a437483e50142192431f8009002a003c0728145071a0eac1e8829d0d021b4c1948661014e189c043868282531bd41e6810d09f6097c16f82e10dc21b4c1f985d10ba634ac1a7812885c30b7c37a86e50a721a7a16fc30105fa189c28786c8815f0fa405742c181be131430442a38abe33c20efc4c7028a2b5a0b0c4c70dc504a661d8c2b0782043427d8d770546144c16189ae815f06f433740a18c7e077c28780af025218ec13f82fd0142193426f84fd0db212541c88d188143143c31d83810282002400c8015001e169c27080a101e206f4123864b026a0efc64680be8143002400c8015001e169c31680a1013203b413f83df1b820c6c2b38397160904a605781df0a1e18fc160816102520d7426f86670d960bf404c8bc48253143c086838105be199c365827f05fa08e404c82e102510b7e1e08c3305be195a0b0c1df01e20fac31f80af05820f040fb850f1cd2003c209816b0012102c082846702c209a433686791cb60b7a160c14107d20b0407881bd048e16b41b38cfb06e635b426e80bf0d2e352436f86c485830504287841d0032081416082f90ca207ec6d78ac70cca0c7e125843e85f30f041c08d231b8a300c34685d1137d0b0608683810012006400a800f0ca61ab434582fd194a356c35c80df07121d62057c1df0a1e0e8431f86450d8e09fc1c182c10d7a197407684e10c7e0f7c00a800f015e026418f8dc08583050435e82c1037a091c2d68d6d06e61b8c36f80be85831af411984e101e20fac28786c704be1bc473484fd0b56180c1c4860f0d9e1b8c6458afb05060ffc1af80dc83bf0e8417c8625002a003c1608139065602a409c863f08320054209800f0326127404b816b03bd0b061d082f905821b3c312863f002a003c053865d012a0e3c2ef86f0871f107420586d70dc21bb437184d31c9d0be6160863f05f20e3c30680a10c1a08c430d843f08ea08d435886c50dc2339435c461b86020e041e083ef0ba2300c30686b50612002400c8015001e194a306c301070218341e083ef0ba2305432c84750dae2b84333460d8d0a0e04306862c88eb196433286e119ca196a1c7c2f902720cac09c863f08320054209800f012e05ac0c980a9093a077e5198a3503be28ea17cc2c10c460be430d8139065618ac30c83c10bca187a195c015001e188217cc6190782048c2f3862b0dae1b843148ce5070d0b061d0863f0582043c17c83811d5e11d217cc645051e1892160c2c1071e0e8431f82f90c32186c312810d07d61a441c086810c520eac27d8d6d05460cb41c342f985f20b041c78009002a0ad404383a1083a102c19586450cba01d41f5868107561a446b684d30dda1b8c26389ea86570b041c78009002a18fc15583df0032003c1c08e590ba630ac33b862d07d60cac34083ab02123734320864f1ad91a0639d8643848e3152195c4fd09f619340de864a85f318fc1d081390d0a18b432e83810b2a3962160c2b5074218fc00a800f06560be409c8685014e0b04316861b0cae197403a82fb07062bfc34086650c9e196a160c009002a0ad404382ab04be1b9c17d80951a4a276452885d1058201d431d85cf0c8911d63668e5885f318fc1d082b5065611d417c8015001e02a417d8a568c43091c054837285f3097c312862105f2390223ac2b507420cac23a863f002a003c09180a70c861b9e30c862507820e0417c83ef0d9b17446018d230c3d190e17d8a3888eb18fc1d082b50656190c32784748c87002400a82b5010e1b8c321838705f2279a327c3a10c7e097c1c483d7068e037c348861b05f6193a348c3eb01e206f4734464f8d0a18b432e80751ae911d623a8d6d0712193c30d86570cca197417d838315fe18b2327c3a30b5a1cea23ac4750dc6) (ReplayFast.packedGroup 6 0x10a41744219846e0862089c2c50226224c4398c3510d10b161628daf10b90b1608982d504d9044e18a8643076e091c2a2811101e204e463584e5040a044c5f684dd026a1c7c1ac82c5027203c412381351a9202fa162c87105de0b121acc87310d207ec162431586b2142c18a87f486b3142c0918359062a222a1acc35918960efc11a810f01da1e243838d231aae037c2b28c03071630ac61d85d106ee04721c5cc4b110d0dde74383bf09f615646748d170a2613141bb82bf18c621f21acc50b024621cc18ac31506ce0ea218ac3af0fda21ac3bf885d021e03b4270823518d221941c68145098e03941e8840110c20c541ac8cc5183e351218ac38b062a217c0948862875f0ecc1d78781079a327c30385c3197231a443743af9bb21d946ec84c903f61b5463487f087530ea4433436786ce0ebc6d783b38fee371443a43af8fda21ac625885c875321c44468dd90fe50d9e3fa886910e630fc44843598e561c8c39087291bb21c4219dc4b1096a1264140404f809e11ba188c1f71b2d0bfe2978afd16a2067450b42ef8b8e219a126c24d087d0b9e5f18e6485bf1aec35942d984ae2b12054c04505ce031c05440258856009412e40a980d602a216bc42702fe2f5a163c3d905a50ade11982391011039e0738ad0856304341e68e790ab10a8e2ab83550cbd08960388310842707ec15b41ad9a7e2e4a0a5c1ad01dd038e5c38a4d03aa2d0206bc0d704260edc32182df01c604341e684f705460ac40fd82d5046608942cc855f029607dc0f98719074e200a0a5c2df01c6035c10982b103f6141c1018509029614f412582c682970b7c07180d704260ac4283820302950ade119816508ad0ac615183b70c86118a151c10d079a141c28084f707520bfc6558435125a16d406f8d310aae300c28083b3061e354c3a4809101320bbc0b640d781c60b7c1db8643042614041518815021a338474380d70a6d0a8e1ee810d079a141c28083b309ee0ea415182351a4603b462585650e0e30ac64580df1aee16d40388905065a0ac42e482f5056e23cc16b848b06b2228a151c10d11ba338474380d711b1084e10983a901ca242c1db864310260b7c07183cd07660a8c06f88db061e1cf416c8dc10ace31c47548866861f0434610830885b3024404c82ef11f50a8e1db864307520394109881312160b7c071810d079a141c28083b309ee16d4481843b09ae369c151853d061e1cf418485eb06ce1594038807511422fec478833b09160b62187c8db03ee092c5c282390496219c5dd8ea903a23a942c542a38752039410983b70c86204c11c850109ae038c4858da711b60b7c5d5822f03e62e34151873d002e239c4338ea90a621872151c813047202c42f58093017601d45278bc10bba23c2109c3a901ca0edc32182df01c6141c280821301be03842da851084270b7c0718213075203941db86431086207c26484f717be16042c9830e8427038c61f83a901ca0b7c07189330992116c1518ded1256084c1d480e50a02141c2da83af10e10a8e1518584875f0e241d480e5075e0fa40aa8157115607cc02680ff04d1116e1d480e51266132422d855b9c6a1562288c965182220ea231cdaf104110e61018ba4886b0de4675439584c202841d080a509360bca16fc3b70c8610d41ca80e308720b7c16a8c3f0eed10e63ef8e810ee910d63d1877f076e190c3d786470ed10db65f883ee85bf1efc6d787bc858b08cc5cf8c810da1052e0fd8c3c81cf095c5d640e38a02039c1db86430ef2038c3f28dc50f81039e1db864301c6039c28084f70752039416f40e78296038c28385090a020b140738203104607ec125824f058f2e845bb81d103b216ca073c0e30a020b14332866307da052c2838509075221241c0820310461b7c270883f071216d407382c708720db425781f301ba08bc0ad8e991b590db621a843318bd0b160718501058a155c6158c030ba60e741aa83811a8a08d449c42c58a0e140427b83a905890c762e8839c858b042c698842101be16d4162430f846631fa17fc2350ad631fa0a5c53d076e31541ca80e30a0e140427b83a905be0f040a588231272042c1c08ca5125e16d406f8d388297038c1ca814b0a0e080c1b642df908a25c46de8934829714040a5897105be24d20a5c1410a7a0edc62a850109ee0bfc0a580e1107e0b164b58dbd125d052e280814b09260b1418e830f1a6220fa187c5010296124c162831d061e17b4698855c863b156c2df83191aa2126c4b1431989362582187c38106f225aa0a5c38706f2052a17fc5070a020ea407e85b4858b0f041808095109204341c08c2c829704343af8ca5070d038e28083b701c6052c62a8816829714043d8810d10d6237c162891082570aa40a540e38a021ec41258501048e205c46f853d04621a8435185070a1213dc1d480e303ee33f448683c11a4615946018c8b0ba20d7c06e812b11d60c9c23184b282570dfc1f782f5060612c424588f481c7140412388170a7a08c43a083090126093c60185d1025623ac0a5890d06de23fc05582ff01c6292a095c5010d421a8c2838509076613dc1d4884f061e118c48688ff096604ac18c88f482970f042e740e3863a0dbc47a828f11fd035e28885d28047035c01180e3029514461c485108b8f07ec43845b58712304a098c0f1027604c2288c3cd09ee))))) (q (q (q (ReplayFast.packedGroup 6 0x8345be40d19c462a42006c05108fa08b4711800d049610fc06881f7031909ce14d8a5b0412298a0c6c18d06ee182a068c22d00a2388c006808108fa121c60b80d102ae0b8c1398989133e082c4d242e39342262c10589a684e7003411681f702820144711816b88fa147429282e70a1d03460068051045a07dc0a08e2307a2143a006c051045a07dc0a083270bfe110c0dc80d10496080c10082e3087e1044006816b0abd06e6116848708fa305c28e827704e6226c44f88990bae228a068c1f7064e110c11680510a4a14742d981411c46092c21f8a890a1203c46ee805f1892170c33f8c930b31014611681f70282014425780d108e225f44cd83c281a307dc02884af01a20c84116824b087e0ccc0dc80c900162fd41348599080217fa199c1f7028208b40688051095e092c21f831718520ccc066812106c2101c17f436183ee17fc2038268866703ec02e8105018e056c09a82ff06be1424199820306b612fc20883ad00b101461938051045a103c0c6405183ee05041168c79064e110c288808101a20c5c050832105fe2bd42ab8533018a03241b18361049610044d4897f0b8e014422b820b15e2146c291843300d2119c00d85850712332a288c3d106b6004417f4443845a31e4614824b087e07341af850904061024221450988762a220e6c1410266073221dc43b0a1233da068c22d064e07dc0a08c29096a12c429580d118f2119c20782650812102c2068433069a092c21f844f040614442ff85f30b5a16041af45ad828207dc0b8849c8b0314242d688ad11562ff4454446587b2119c13284331bcd0c9e0fb814116321774041832708ca353c2c084871a52113c29783da8a23144404045dd828207dc00b835085c70b8c10045db953a2b241ad8c5d15ae083453245cf8b9e176c0ce84168bb7105c10481971431173e20b82091416068c1048b528b9327cc50045c7840e0ecc0ed81971545170e4bd8c0101991446578851115e9004600882028b6702842b583e701460cc22ccc26906ed02365748b5f041a29da008c2010a0600440028cb7011912ce515820b1439002e000800b011905f602184470bc505ce0fb85ff0b3205f45ca817302fe2cc425989ca82fb07dc0be817b02de27542598b468b3307dc58b8b01030205dc4de8ae5096703240238bf5096512ee299820488a7146425d84af08a61144317458b949a073c5b281d9148115ae131856a8a7b2e1c29e8b66839b25fc0e68b551662076c5c741cd8b162d0c0e68b208b17072c0e98b6a889f113c5f48c0d01a50bae130826305d60282176c26104c6028418b82ec8b0b104426c458183ee0c842438c09096230643be42ed85d6301c60482ec85ef1edc3da87b905ee1eea1e1c32b07b503462588c0708e203421bdc3c306f50f3e6e58ebd035e0f3c066452b8962112425a44cf87ae140c267852a8ad709841ae80a08abf309434e455d9a0e35322abc0131355152e11c823b108d151e18183828a7b066451145398a7214f42a38199143d151e5b1853d834e066c501453380220014046445788ae29a2203ce2318f205742578e01080a101c24e4527865e19d2288c209041629c21edc5ff158a2a941c8817718f22b4a1c8cea315890d7e45088a70f1e30cc3fd406b80d637ac2a5853d031d0d7618b82ec86a30c9c64c411781c232e45fb8e1a8103095c1ed885903ee0d740868511045a020440983c10a4e216440983c11d1a047440680710a8d020612b83db10b207dc1ae810d06a213f4116823d0a6615741af85571d1a047408b88f1078e037c19084870a8e020448184b1072211c4297455d90b201c403c854711e114ce1ae810d06a20f04299855d023914ce11e84fd0a6515761a8835d0782179c1ed81f704ae08b4038807911e6151e694848718f20caa1edc35d06a2144461483db0e261cf41e085e70e7d14ce2ab835f8b260d7a1edc10d00e60f6c40983c1023a149e61585d31c3220521edc4fd047a0f6c184435d86a214443b4823d021e13f40c382271916183c72287ae86a30d44126852686a3144412b835106ba2b4223fc0e1078e2fe465c442780720b7c297899508fe3582200c401084d14be01c85330a5e2b0229ec4b1095e0c9c207453380722aca297c1971531149e12b822d0a4e0bc44be8993065714bc1958a99034627a2297ca8f1d422792293c18704ae2ada1aec2390476206213dc02b06ba09ea17fc52f05fd1446125851083170434293406d8316176c036812e8a4f137c27e8187047634dc654451181e2095c0de8c1d045a062c0c38b6b1b5608ec4704509846e10ea283c38909eb0f5c60584f50a8d0d361eb834c89ef29d40d389da88df2d4c50581a716e1118e2318199034229fa231c9dd0336277a22dc19703462832215c42b16010bfe17f845b035214ca22dc9f1033e27fa213c42715f1115e1d9819b14d910ee40388b103f6387221ac011000a0212215cb55033a286a214cb990352286a213cb89033e2d32001c0031c59105e4fe8b0103322bca200c4011622065c5b44401833637921dccc09031a062c6ef806d07710f461018201082e374a1d6c3a3075a149a1dcc32f07710ece53c8a75034a299a1d7c1e7163606940d18a2c85c3024c17043a99bba080407742b3821a0aca1c5c4cd15ad0dde11d823310ed0d6662a83ab0aa10ba612a8ace858b) (ReplayFast.packedGroup 6 0xe1c1d5824b00ea04bc511804f15b60172048c0911852002c1c3810d001a00dc1e5814f10760c142ca83f2829f0244614800b070e003401b83cb02c605cc6198305029d05ce4958b5912d1058e048800b070e003401b843f0462058c18282e082c70244614892b12ca37144814091821a003401b8091028a348414e82f50652058a0b6c3030db1058e18983870156058c41f8475147d058e03a83cb09f617ac413883507be0aac04b8c0e8123024441d89671256259427d8dbd1205053e75a88411a4624c20a5c08b144504f60868e8c80bf16ac24a809705c900363a2800d056a017c3eb813192d224ac61a8902801b1d1409882b500be00344b284d71cce2efa098c2b500be003412b896509ae399c56b400d801a06f4098413b970e03ee1298bac80db0efc27d836c80bf00dc02f806d0fb61eec3ec809585aa1eaa036c00d070e0254078813901f61eec3cc806d1b56061c0f5824f16a902563b9800d0f762d6409887dc80bf00dc02f809501df03c409c80e7848e190c1b98c6b1bba0edc27282050a8a37ac0774091812204ec2cf85d101ce300c6918752827724b44b58c3f120904c61f483d9090e3a74621850101a20ee412b824d084e230c3ff88a91b8a227a04ac131070e0fa406b813b06ce024404a836509ca080c09e8369009a040412b8259168227440ba8b86827b26645678255049608bc026814b072104ee18f8c42826307dc00583210282035c567824b045e150c00b848b0506139c07cc2650969039e2e885d3180630ec2ac80f880bf00dc02f8387019e0f044b6859f0ba630ac07b88c701f6034c073896e819f0f0406783c10bca30d448241138552167a02fc0370782017c49880cf8bf624b202fc00b019e034c02f896f12da039e1c28c2e819f039c067884112de312c4b640cf986608dc067405f83ee002c0a0810d078208dc61a8c750c1e30ac6458c3b0226037c4838513044e047c23b818500e2068458c8e8b00be09e40e1411398ea18442e58c3500160fb466a81310226241420188e4826325ac4a38403111104161168ace812b34b42a08493012a23e40b68daf063103ee24383d903e61a9c11685050a06373c66740f9925e348c41f40f7821a0e9a073c81d186624c206ac5d10ba6164c61580239876008a069c4fd09f625ba068c3d9045a123c72540cf908220fc192883c812320fc40e883d05aa2042046c08d0b3d01f603e8cc6811b339c2e84037923a00dc4ab8953011a25446e487c8806f254c048882d006e255404689511d0e17446018d230ba630ec61585930f9208e4011403792a60244416810f123a10fc1188cff180617440468951070200da066c23301cd02460de8955011a25444a9891d05aa23ba046c08d105a04ec690893f011a20b42a880f108360eac17a8313025e253c048827f011a20b40988231185225546dc895709f21a62046c123028a050c1c3808d06260fdc4a7408d828a0a7203dc08b00e6288a011c10d06860f342ac8cf11aee32fc011405d871a04ec078810680b300d430940518b4a166a00dc9d1161e05fc5db40118022028c2b58317026e03c409783b506ba014400d81f70016034c07f814d029e107c206815309aa09ac34481630cd1014602e8497019e38841b14037836a33a200dc0a3003603dc6fa82868023028c09e80f1049604d2005c0cd028207dc005825b002200dc254808d01aa15e422783270902119c2448e23001a08c46148e150bfe11ec028807b1b2a0162066c14103ee004401b84a9011a0354193848108ce1044244800d0975014624084890a3e14640288584811b00dc005832700221204233844d082233d4006805d01fe03ec082844b0c5e136c6a540599142226c44c889706060ef422f84e10b1d00de008848900b200dc0fb81410b860f6a03dc5ff117a228c45688b711920ef46ca837f060607e41f785d10b1201ae0b2821680b300dc0088489001607dc711848c806f0044244800b1c4615e401b405187120cbc6658ea6806f38540b94011801605040fb825b0a52004425a84af062e266c050803700b20e8c1d283d71bbe01ac03d8051019a12740de8ebd18ce3ae429c843d18ad01ee29f84b909d101ae005852903ee050402c83d71bbe0044735806b02e60f3c6cd406b832a357c25b405983ee0504005825b002212d418b80a1006e12bc2968e4b0a0a1272028c10500b100de2578529080a104420a849909b20f5c1c4852d049203c42294011801614a4006814103ee0c9c614843119ea119c20984150b0a11341eb838902f215fc296835b0c5e03e407d80f109b60d1c01b8da5002201ec1af400d864e07dc006400b864e07dc005800d864234a4243852b090e1192005c00b045a07dc0a08c29049603e407f843f1d3e317400685ff00a2073409a809f043501461af843b13a60cfc0bd8b12801b07dc0a0800b045a3a7c07f800d00220a5c033852e8023033403582fe801b002c116832703ee11f460b851d08b209dc001818f052e317400680810b9e1722006c14103ee002c116847d182e0c9c28e827700060a5c07f80d509520334125843f0b860d82005c051090e0c9c23e822d182e147429285b303ee0504711800d0aae14cc0c8800b002202342ff84430372092c21f850901e231240b38c9304d1023611681411c4602041398e2302820234068819714fa)) (q (ReplayFast.packedGroup 6 0x10942d08482808f25ec5264027856a0b2c0138b8716922d040e58b67035e3062013cbaf176e2e1c5de8137019200bc5dc804700c20a2c0138195069e1cba013c423049a17a42d180ff004d011602280c6809302a4024409d83962d9a031cbb700c607445b381d913762932031c49f177901260ea8a4c804f09740138a8680572e1c01580c91caa2d9c02482a680530aec0144049970e00d403180c5011206bc5b381cb1682012404e40c7818e01820abc1d91779052e04e8b6682771c1424a870e826f075c5a0412388e63af208bc17702de05d45db8293161d026604980990e0903e6418816d1079023e236806f011e064a053c82b04ce20fa04ec1d1177901ee1e38c9d0b8a16fc2b08605023e0e7c738407398ea22b472287fc80bb05d4572404b82762b3a01cc05d0072012c0c581f880bb012c6148c690e8a06541178195028601ec15440398096017404e804b01f2045c0ca800b0eba029c039848713da2b544c98038822f012c0ca814104ae1d74039814b009606540858973121e38ac006838901f213d412b8123090e2c3c5dc81a50a9604ea07cc973121e042c025819512ea0f34264817f026e1d7407c800d09ae038408b8cb912ba17142df85610c0a047c1c9807108ee06a474581f7181627ea07cc90f12e625d4264804b032a07dc07c895d06a2394c4a586050b96060a07cc1f70712243c4b9897509920f34377804b005a0f54190894b02ae060c2f88c2b1876047c1c980df08ee16d41a3841101f1060e741888e82af1324038831100a6223c0ab8e8308be17c42fb8c3b0aea0e4c0d38182826f132409b417f921e25cc4ba84c9009605043ae813780e60ac2053c195016201cc704409d828a0e3404e81430e8631ec16c409d985231a426b800d028a0384053809d001a050c168409d832a02c40398a6313d610d4710405d809602744878819032a30a4117891501e2051448981430e8601cc634800d09ae0e142428a2101be09ec02e409d809602740ca893703f6061c11982210b2e31c40bf8216813b31a40068c2909ae30a40538195045e2efa025c13704da04dc0258e5f013a08b416b409d83f2397c730809d052e09e216bce4d1759027604e890c858307d404185c0826f30a409b41bf837e3ae201fc32f007d04de160804b18d204da154c4d70286032c5df4137801a042c15482d71c5604da154c10b055231bc46e8d79186d0b5e5ac88de85830b0416b42d991ee0a3c3ab890085af244c0a2891518d23a12168c7611b223442160c04b021631a400680e1014e38ac30489768567117c2ad42a9899a173421042a7839e293213fc259159d089e61a874a826f30d449c404b809630a409b827f108d04de153800d03f209b409b8d87047632a408684fd0c1e322c1138185045a12240f981310a510a9e153826c83f325cc0fc890a854f08b409c80f107ae154c24481f30d4e14a428284411b9509ce267843882e738ac006404b809605cc136c8cd021a09ca0b9c04b00a308bc06e8c6909ae01445df4137921e24dc36f8972814f133426589768097012c0538137126a236c11d8297126504de0538173186a204c48583cd09c632a43078c3b184608ec64583430c22172c13681370e7909b600b88e708060bba09bc1f31b4e0e2419783eb04da01342db81ed067e2c92053c975121e24dc0fd823303ba13244b9404b8096029c09b88210096029c09b8c35102904de11d8137050f208c61a8816826f0a1c63484c2814f21344128819079a08cc08682a70992212a027cc690019012e078838d028a0f940a181f301ca34846be875718d20d641d283ab001a04dc26b812f0096013c053831b03ae092c235429789920a1a149c65513a10a1e1e68c3884ff207c61a881284f305cc49a42778142028c2b5427391560e64450426b932638520c4c4ff0312089a134c45f052509960fa80831b2d00de1e383cb006d04de018803b00b9012e025837508a20b44274409b826e026a129c5370ac5093621184688437095416c4069803e0b5a012c2c3004900fe034803e837f37ec0df420d812e20da101c75f12be0a3c4b141f9986a24ca0f5cc0306fe0c720eec3cd0565073626285f48373028418b82ea813b236c637890e8047035429a83530046183a008c09d002106d60ee8b66830f061c466419198360b041a2418d82a23852079c0f3002105fe49b8165111d05ee2718be682f3161c4064173986a24320b8c0e11ad505b6133882882c7298456583391599053e5218b83169501660e08059038904c60e08e6b03890416131839481df061c1d94095876204ba048c3150fed008e6458022801b02440778773001a00dc3ec80950fb630a40de800b0fae1f744ce8dbb070e0ef41c08e42812b02443ec84fb0f76138408280950fad041604880ef0ee604e400680371b7234843ee899d053a1f1418986030fa103be04887d9012203bc61487d700160e1c0068037077a0e042dc40ef81221f643ed87bb1bb21eaa069c5310805033e70181c08123033c00583870122003401b8075027227b4082808a819f04c404880ef0272003401b80cf070e07dc06d80d30796053c11d833502c6138c61a890502da23920b1c6b70d7205c4492414f92de24c44b682d51211033e03a8e5d019e174c1b5896e8263003401b809101de04e40788131053a0ca464d83590626) (q (ReplayFast.packedGroup 6 0x1562cf85d50b96174c6158381021a0f04138809709e6143407b85fb0166245435486a510da117402a4023802204341e080b109fa08ec01182d70a6a30d434a821b023a02ec39f40118272004400580a70b3e17442c480ad016608cc04f8895122a07ec035409f814e167c2ea85cb0702002c09c8011015a02cc27084ef04660e1416b824b013d02b62cf85d50b960e0400583c1015a35342f280db098a0d143a940a7821a04e400881f700160f0405884fd014e335458c823b01be01c429a811e816723846d7893c816304344bb89131276224c27d8212815b0f042fd80a7878208ec0118c35014d008e46e893902e2008a04fc389065e04e4008827701e20fac62a813501360eac04f8415083e39b427486c306ea06c41448de901b502a60b28b3e814f23a448985af11f902763908723186a1cb204ac3eb12f602540264099844e1d8a04bc7431c2e1cca037c12300de3af42938dde804713f41e0802280230c5c04b837101ea004204bc0a3189203ca034c01b18022d045d681d300c500ae1fa802a80c709fc5c34045879a011201ec3bf007900be032802e808f07d40234061803a2e1a02fc19500b60bc41d784291635016e215845b082d015e53f8b9106722e5a02ac233021a13ec2e885d30b2630ec1a18189189e144c0fe82c4809337ac0e140478642087201ecbf11d0d00ee61f8918806f1d0436f874a803b00f400e874506de01246dc805518d205140a18037001a3484196804700760f8c02b805b00be133403187510e9e0aac030837a80c7042c03a828f067a250a02fc73f051e23f202bc10b11e6257c3188940807702ac26b871904a6018c07c820d0076294a023c145053a348401e8c69001a00740a1804900aa36e41b78745008e042c0348e2b0156135c006805f098e28f439c873300ae1cd2034c10b06fa38ac08588ed11aa1cdc47180ed09c206b2023c03d18d200341be8145053a0bd4690801d0286012402a8db906de1d1429b8069012e011c36f8714808f00f4634800d0e8a00741b78db902860514690829d05ea0df402480550a6e01a404b80e100ea01ec02340978e26203c0bc8dbe80d300f4634800d003a36e43a2880d0dbe206a031c81501c202ac26b871904a608345184061808a16ea02fc00d008e1d0202dc963051e1d7a01ec1430079015e27080ed025100f600e8049007a01546dc87af0fca1ddc61f87be807b012400e8db900aa00f438686fd0df2376437f40558a1608b41fe403d8e8a00746dc8055045e0dbc055805700b600f404c8dd6807b07ec0f9836f1b721de43b883c9099213ec15582fb0466025c01e876d19f216c42c18c8b17f630ec108820f04420dec28a80df02aa06140068477050a070a02dc7690f621ea41f18099079213ec1558755065a013a02bcdb906de02ac3e0876b0f46132404c8c6909ae296202ac7a70f9e1dbc6ec87b6807b0c8c01e84d714a901260ca8c29045d011627d868e803b01040228049185231a4022800d02861c3c00e870c809714845cc404982861c2a022cc6907da00e4024850b008a051400687af09ae0e2a024c0450e8a012401b800d185225dc4af80751222038449c810d02323332024cc290fc9011661484d7001a077c022404780ea0bd41be8d210626011c1478ebb11fd011e12980a7190e20e2022c041028a003461484d71bc1010e1f180ed09c202b4691404187da00e2013c4df00bd007e3f3823d0eed00761e284c706fa32c200dc9d1003a007c0fb84a3095a12ac0f98bbd17662edc148801b0bfe009c167804316ce2c3c0ce80451445009e5de8a4d016a0b74013401b803e007425581f31c46006a013c72519661c9a00fc9d1003a2e1c00f818100c5007e0138047170e27440ab80b300820074250849f17662edc148801f0a9e15f40f781cf032a2a545b3401f803a02e402b8a23003e06ec587404580c2022a013c04500920074167802716cd01260228b41170e00740e589bb16cd01165a080e3149a00740d581b4808706dc711402f886a045200ec27f170e00bc00e8455177a0764023402f96ce00740178b87008604841534043805e052c5c3402f803a266c5b38bbd159e078407d402b92f6266c2c5814e8053000436d40279682079c0ed804a804b0dfc2a3402181522aea00ec27f16822e1c5dc8025176e12d42578177003a00840138a23034e17fc02481c4804f009c0154021970e05dc5dc8b0f034a17fc02481c0803b2e1c0128bb702ee2ee42118447096a2744014801d016239d419082db175e016c010401d804a2edc25a8447170e05dc01489d100862ee40178a23016e00740d381ef0af6153402a402f806a2e1c0ea8a4d013a34d2014c9d11772108c5c38b0f034a007c03485ff0ade15cc0e480b30b3a293423083ff00b500965c38bb9022e00944e8802f03aa29345dc8b8702da12945d9844905022ebc32a85ff17722c3c0e4802905160302017cbb9170e05b42ff84b1053e07545268045018200bc0e4402582da17fc02181d7177a12945d980bd03de15ec2b882f9161e03140128a23013b06bc04e416d832a069c0d28a2313462c3a08bc117170d0086010817c826f096417440c98f1605943e040c79bbe169a001c00303250316224843708cd02a651b80b31365009614585a30a9a009405c8baf05322eca030c44513a20ad41668baf00b6) (ReplayFast.packedGroup 6 0x2f64653822a807f36ec1c084f10bde311468480378f661f0c6e2877a806337143d6402d80060084116825b1b26092407880548043000c21f824f0042034428083e9045a0cbc1eb8389007e392c04781be8043000c21f824f01a208b4244812d0262031c04a4003805a000c12c801d159d004e67582a30841000e0018053008200b2003c013000e05340a88e63010e122c0e04003805a36e402983e5028a0e343a280e518d20e94006804d000600841b780311542237a018c03104062122018c10d0dbe11fc03a8922804300dc3af4003805a0f941c680e5074a013400e814518d2135c006829d0e8a36e4029836f1a4202ac0018059004203fc018816280b3135c39980cb0151000e0498d410952103c001805880a707cc0294061847a08dc3b5405380a600b202ec2370c2e0d54620405380c205141c6874518d2014c6908757001a01746dc81ed00e10246119823b0f8500b609b802c80db01b43df8dbb1a9101b616a81fb0fce01b41cc810918a900b601680690496024410d803901ae15240f685fd0e8d024638487bd014e07b40b2809080d33934034402b80562d02048cb2707ea266c4bd8b4d1716078c522402d804a00b4125821b019a014a022c2330d3900b6012802d0462027c1238045004a024459881650161027e0128df300a601760f6870d0df21c2c6ec86fc805b027c016802500a608cc022405383da1bfa022c1ed0e1a1c3c38580530df900b6012825b01ae040c08080fd027215242a2854300ba124c24d84dd09ca155471f8045069600b204fc025013e02b4058c7c10f860eec3df40ad84662e3a04fc025013e2e3a053c2330f79027e06b84c10a92150c5bf8b3109ba38c4064821507020efc64687a281230fd44cd897b16aa2e6c0f18a4681071dd43f087bd0f5a37643ef405d8122020c06c805c812b110404a40998702353415285f880db1ddc03687be812713346a089ad170a2ed407f804d02ee06044e24091810626f40b789c68107272c06c8b0080e3032c380870302761c2c137870480db03b41218c7318f901ae11f82d680a70e046204049911600443c440458e161ddc0ff87d2805b003404b8c270f461da435786fc804b0094008803b1046205c4248381005a20cc08683c1008a026438d4045846607ec42483811066036c415830307de17442c4806b0fed009601d802d007a0e040368025008a37140498740804b00b401d803d00da036c01282351b8a03b40244025828200b406d803b007a01b404b83c107020e2448d8239060600946ad83ef01d6037c2ea81070b5221d4029845f052901b647a8dc5124501166ae874a807b043401d802d12be24e411a8d2301da00942b2894d185604f466280dd002e1d7a01dc4fb007600b400883dd00da0e046d7803d1d0e20342e885d30baa052461585a90e2635dc16182b9057e01141ab80db101609a43f6406d807600b404b83890022205441884fb021a143474b87191006036c0fb882906fe027c18183f118a217442e9806d01be13141058593185611dc1a582291aee1554112403b805a025c19b801100763a1c6d78c4b056e035201dc4fb0216025c19b8071187e248474b850d115a1d2400b82390076035404f407189f6042c47988dd1d2e143411a80ed11461cfc01280170075012601288ea805b01c40168083014e012448888df02560e0447584bd02b20c0447f4049812e0f0418780df183601246e28090814f020c038802d1866044c4bb40918256246a041c071012e06441c480a7070202b2038c01100e2025c1e0838910920e042cf85d30baa30ac2e58c5b01be318c2628ce3104501c604b838900220644053838106fe20a2024c12b1299011e041848b0506011c1608555009100b604b802d07120e041ea83c1021a0244619839d014e17442e98c031856348c3a58141064207dc49e8c5b023a037c5678071068e08bc188848b0675024604b8389065e00441f680b30e3607dc058882307d208cc04840b3812e0e240168381014d0246048804d02ca030c34e402d812e02dc059875f0de600b449c894d03d6348a059c097071202ca05bc011021a212427d8821102a084c3fa40b38322029c056c37f007700ec47440a798a207341f84097801a02b4059800d06f20f040568ce90baa172c2e98bfb185602d400880a7197237f407b87fb0912025c09640b5801a05c405a40938126316425e823f0b2215a4183830111ea15dc47588ff055a21ac24981e4816b02b4006837900220f0467485d1180602d41848816816b00341bc83c1015a33a42e88c03061200341bc83c119d2174c61d801104a61562059c37907823372056c00d016a02b400580b3087e08c408681711aae1cca056c0b5015a003205ac00d06f2004405a800b0e2635c438c40b5801a0de400880b5016e205c36f8822816f00441bc80b50b7a37f436e40b5902a16f442440b3801630cc0b8874281630a1c42640ad97b617446018d2302e235e467988de814f00440b88814813f0c0c4dc40998b2a38f204bc4c509dd025606781c8802304e407880e7002101be04d800c80ab122429486010262008e037812e8023004409c8acf049608b409983a880230f0408680230b3e174c615811b01be17542e58381002204e4078805502e236bc04c83a7001a36a406e850d071213bc0f98095098a318c43f8aa11245)))) (q (q (ReplayFast.packedGroup 6 0x106400a840b003a051c1118085004e00fa00bc01718521ba200bc00307ae192400883c1015e1b0433086f710aa05ec17a849305d5001e25180068007000c050871700060284189841b071d001e25682ea80070104322804500820004010841d0816001c26980a1001210641308015000600f46ac80890922057c2768016807b003432682190c71000e0228041074206e42498277007a003432686490c5a18e41968379085e09141f0800313920a3431d403d80020bb40fb80070079011602080070c95010e12f82bc808300040108007016a1bb43748161001a107420584d300120064074869b02be32e407085bf14de01ec30281a90725001e003800b0002002420c8015010a0102003c043001a01140038277008e004401c40478002002400a80850c8a18e430c804719a22ce2023c25f04c60bd418282c70c79011605083d3027e360a021c1bd020901060c780a104c60984020403d800210642058cc3092200f2020c38f014a0bcc25084a7007900fe248802c807b000401080090816057c17f4037800208ba018c30d05a500b620c8015031e008a015c539038a0082013c0a104be098c3494023838e27d4010c02700a200840118027115622844648dd901b9009e0118021004e142c1fe88c9114200ac21f823111561b7c0fd8dd7160e00340e7833f04e500ae0108039004d008e01080270072008c3fe80211b7222aa011c021004e00e4011802b1191008e0118027004200e401686df009e200412381391bba08bc1008c52805b22846dc87fa80470084013850b07fa008c4004021804e004404b802d00421ff43fd8031006e30d440340378ff61ff421f81fb049609ca018c02700221ff416a80dc804300b40138031004a025c1c0839d0baa172c2e98c2b0ba23114601810b078200440398c5b1162037c21f834904620082018c027011a00b60138011100600f401388ad1146004440180970a0e00b416b8257155a176a016c231048610fc468402b9b72200a013c79d00561e6c3c88027001600b2013c79d0f221bec013876718b2159c6388ea90bfd009e09c80370f42009c3b38791048e214a013c6fb00621e6c4cb8791006e1e841c080271a46010c601827d0ba2356471e8794806f1e44018879b070231d430a85d900621e6c37d8e3d1cfa2f6c4db879501ba0034157879280631e740a283fb006e1e8426f804f07fa009c6578030806f0dbc013403186161e52013c02700570ff43ce87911d22013a013c7970df61e6c0138767047219aa013c79d0df61e5c09c80270f361e44270823300561e840de802d81ba0b543c7402b860213f41cd83f8804f0fec6dc80270f41008e0de803880433454093401f83d22be457381db15b1006e195852f00ce344a00bcb1d17a606a4517401384d6017a003c64d012e1bc2001c4df098e13ac63640018006050c001800b000e000401280388003001c01280030002223418a824710ce0124339867110e21b7c0374001800e009400986ed0dd6035c0018935002e2114123842d000237e400d4017804a243449a801712e225240698be08037000c0f882470089004e00380250006004c00b88db1266245c26482b28027001c012800303e2043427d80130426242a009c23307d2138433e800d065e0e24026869d04962e1c00d8b4102de05dc5878655176d001e00181f1002e001c00980b10f79004e048801f00261f943ef87af00da0594125802a8027004c3f087ad00ba1f8a009c38100261fa475587c680270e0427d82d50f6609043d24007803e000c0a08017000e03c43218247189204d40888169017e028c10080a104ea1efc31b87c10f6a1324649809b08be099417b4007803e000c00b8083000e1e8c3df87c10f6a13241df8e92800f020c00f80070fca1ebc3bb84fb021e084a003c003002e138400387c7196a1de2003c4e1000605040f883bf05aa1e9422f858f0606011c3d340038042000c0038013021a21cc634817310b9004e0038c290042001c02080071b720084086801d00060514634874505d2096c006823100461b7c44880130fe9008e390886b0fda18cc430402180061e04001800718521dfc3c4878b1bb21d946dc805d0f19001e001800710e2008411680688043009400f4007800600b411684890a5200dc00382ef06b62e92003c22d03e6001c001822d012e0f5c7378011078207cc04e80230bca00840184037805a000c3c3822d091214a4262877f0f120e0427084ef0bde16246228be118ea1d940de878c805b000c00f8025111a219c177888b0992223411981dc804701ac3fa40219b9204346e2850d0fde03443fc401f8f121e2c3bf878705aa1e02001c01f03ce000c1168062803f007c0018021004608b4244852906b600b401c8ba518660044717402d9226314c49d4023800608b42448ba70a521804098802d027203c4011402d80060084016801e806308b42448529121e20643558097070203b411a83d709a20e0c3538cd705ea14aa016c22d091214a4262802d013200e2016c02d007208b42448529098a0f041c08ce90ba2175460185cb19c60c24412402d8e861c746e2874c803f0084001822d185200b41288101027212242948131098a0d6c0c2801f0eea1ef401887de803f00dc00f8e31007e2de40c089cc806f00dc1c080610ab900fe01f87e71c621efc3bb84fd021e) (ReplayFast.packedGroup 4 0x4c01040258002002c1174023800200840c2805b0542003418d8197163a2c5419c8a70803b2dd453d833916dd00662878020802300642378011067213da00cc19b0342145a00bcb7b143a06645ae401588c629e2008cb4f140d003e007824b04aa00440008021010205440a68a25002a005c5808b550412067c0258b9c802f05440a6821f164500560a8814d02a62c245b0819716fd004601b800f8002063401040099c46056c01a802a800f00044c940038022002c008800307ae097c33d80070012000c1a080110012146c00183d701420f9c19880af0e750026001801107ae097c3614007800e106400a8192800f002400a8011072e021c00c800f000e12245e18022800f002400a8011072e021c0108017000e14f200bc009002a00441cb80870006141c0114011802e004400080210832102c2488cc3003a1bb432286cf08f201e4516401d8006097c00e82230059005e0088001000602840048261002a009c04281470c8a356401c4011802e0e040048019002a003c012864b0d8a00444288e04804b000420c840b004a00c401384910c7a0efc00b838100020084050804305ea0c5c1f786190ba6049403b40278006028412f8263004d00c600186e11985009e1ea8030802f005c37a8649004e00ec37440278002005c001825f0012)) (q (ReplayFast.packedGroup 3 0x95c003851d00020084005802f0a7615e44c882c8800f000400d8020800b00040108e2318ee25f416f400384aa0004002800b05fa095c0038c77037a003c01080810022092c6ee820100060074009852105420b34006401388022bd40778207003d002e000800b0115004600080090051003600c800c800b095400080210102004c6058e2302ba056c74f8e1312fa0d342048005001a08140088057002e0054259820b033211ba009c2570026000401081b30655004e12b8012803f059c00f8376803b00cc6898d3500ca15b2001c00300f90066011801c8027000400c4009804a07dc000801312fa0022009c1f70002) (q (ReplayFast.packedGroup 2 0x2634548800b02d60caa005c257131a263c00080210102002c017800d05fa296c14d85210a363994297400f800200841e88201086a143a003c25504ae00040108081001e2ae410482071586297c2908006801f0004010808104aa000c12b81a300fe095c0008021000e1474292800d0a1e26144c1858c801b) (ReplayFast.packedGroup 0 0x69006e095c12a8005001209540018257000200840078007131e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18492 : (runProg 6 (evenMask 217) (s18492,get4 s18492 0) p18492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h96 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u76 Z1445 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1451 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1456 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1458 76) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s18492 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5217,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z6960,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,(R Z2486 u128 128),Z3874⟩,⟨⟨Z286,(R Z5398 u84 84),Z286,Z286⟩,⟨(R u107 Z1815 107),(R (R Z7237 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2771 120),(R Z4324 u91 91)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z5637 u90 90),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z2058,(R (R Z7433 u64 64) u128 128),Z2058,Z2058⟩,(R u109 Z3134 109),(R Z4759 u78 78)⟩,⟨⟨Z1008,(R Z6037 u16 16),Z1008,Z1008⟩,⟨(R u43 Z2248 43),(R Z7656 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3563,(R (R (R Z5076 u78 78) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5255 u91 91) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z7007 u30 30),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,(R u113 Z2521 113),Z4016⟩,⟨⟨Z333,(R Z5438 u90 90),Z333,Z333⟩,⟨Z1885,(R Z7308 u16 16),Z1885,Z1885⟩,(R u120 Z2869 120),(R Z4462 u90 90)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5684 u91 91) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u120 Z2091 120),(R (R Z7500 u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3202,(R (R Z4786 u84 84) u90 90)⟩,⟨⟨Z1105,Z6308,Z1105,Z1105⟩,⟨(R u45 Z2312 45),(R Z7702 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3633,(R Z5101 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5302,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1590 23),(R Z7098 u30 30),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2557 113),(R Z4166 u78 78)⟩,⟨⟨Z380,Z5492,Z380,Z380⟩,⟨Z1961,(R Z7339 u16 16),Z1961,Z1961⟩,(R u113 Z2937 113),(R (R Z4504 u91 91) u124 124)⟩,⟨⟨(R u96 (R u76 Z820 76) 96),(R Z5793 u124 124),(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨Z2197,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2197,Z2197⟩,(R Z3258 u128 128),(R Z4836 u90 90)⟩,⟨⟨Z1143,Z6800,Z1143,Z1143⟩,⟨(R u45 Z2333 45),Z7806,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3712,(R (R Z5136 u78 78) u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5344 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7179 u16 16) u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2651 u56 56),(R Z4244 u124 124)⟩,⟨⟨Z478,(R (R Z5597 u90 90) u91 91),Z478,Z478⟩,⟨Z2018,Z7406,Z2018,Z2018⟩,(R u43 Z3009 43),Z4668⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z5841,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u107 Z2226 107),(R (R Z7587 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3458,(R Z4902 u124 124)⟩,⟨⟨(R u23 Z1163 23),(R Z6917 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3794,(R Z5185 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5235 u90 90) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1316,Z6967,Z1316,Z1316⟩,(R u113 Z2508 113),Z3879⟩,⟨⟨Z296,(R Z5406 u84 84),Z296,Z296⟩,⟨Z1833,(R (R Z7271 u64 64) u128 128),Z1833,Z1833⟩,(R u120 Z2775 120),(R (R Z4422 u90 90) u91 91)⟩,⟨⟨Z618,(R Z5642 u90 90),Z618,Z618⟩,⟨Z2076,(R (R Z7443 u64 64) u128 128),Z2076,Z2076⟩,(R u109 Z3145 109),(R Z4763 u78 78)⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z6174,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7663,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3572,(R (R (R Z5085 u78 78) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5282 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z7026 u64 64) u128 128),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,(R u49 Z2527 49),Z4044⟩,⟨⟨(R Z349 u87 87),(R Z5448 u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1889,(R Z7321 u16 16),Z1889,Z1889⟩,(R u120 Z2878 120),(R Z4467 u90 90)⟩,⟨⟨(R Z748 u16 16),(R (R Z5690 u91 91) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u120 Z2095 120),Z7506,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3206 u128 128),(R (R Z4796 u84 84) u124 124)⟩,⟨⟨Z1114,Z6356,Z1114,Z1114⟩,⟨(R u109 Z2316 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3654,(R (R Z5120 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5310 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R Z7119 u30 30),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,(R u113 Z2602 113),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨Z392,(R Z5500 u124 124),Z392,Z392⟩,⟨Z1979,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1979,Z1979⟩,Z2959,(R Z4612 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2204,Z7567,Z2204,Z2204⟩,Z3263,(R (R Z4846 u91 91) u124 124)⟩,⟨⟨Z1147,Z6824,Z1147,Z1147⟩,⟨(R u45 Z2337 45),(R (R Z7826 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3719,(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5349 u84 84) u90 90) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1754,Z7190,Z1754,Z1754⟩,(R u49 Z2682 49),(R (R Z4262 u84 84) u90 90)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5622 u90 90) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z2041,Z7412,Z2041,Z2041⟩,(R (R Z3047 u91 91) u124 124),(R Z4700 u124 124)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z5856,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z2233 107),Z7608,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3464,(R (R Z5060 u78 78) u90 90)⟩,⟨⟨(R u23 Z1202 23),(R Z6928 u16 16),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3813,(R Z5192 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5241 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6973 u30 30),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u113 Z2512 113),Z3883⟩,⟨⟨Z300,(R (R Z5415 u84 84) u124 124),Z300,Z300⟩,⟨Z1856,(R Z7296 u16 16),Z1856,Z1856⟩,Z2785,(R Z4440 u90 90)⟩,⟨⟨(R u109 Z657 109),(R (R Z5650 u90 90) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2082,Z7464,Z2082,Z2082⟩,(R (R Z3181 u30 30) u64 64),(R Z4768 u84 84)⟩,⟨⟨(R Z1093 u93 93),(R Z6244 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z2299 45),Z7669,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3579,(R (R Z5090 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5289 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1572,Z7051,Z1572,Z1572⟩,(R u113 Z2549 113),(R Z4132 u78 78)⟩,⟨⟨Z353,(R Z5453 u91 91),Z353,Z353⟩,⟨(R u109 Z1931 109),(R Z7327 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R u120 Z2890 120) u128 128),(R Z4484 u91 91)⟩,⟨⟨Z773,(R Z5697 u91 91),Z773,Z773⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7511 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3210 u128 128),Z4811⟩,⟨⟨Z1129,(R Z6766 u16 16),Z1129,Z1129⟩,⟨(R u109 Z2324 109),(R Z7785 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3682,(R (R Z5125 u78 78) u90 90)⟩⟩,⟨⟨⟨Z139,(R Z5319 u84 84),Z139,Z139⟩,⟨(R u96 (R u92 Z1657 92) 96),Z7152,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,(R u113 Z2612 113),(R Z4204 u90 90)⟩,⟨⟨Z403,(R Z5507 u124 124),Z403,Z403⟩,⟨Z1990,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1990,Z1990⟩,Z2989,(R Z4638 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5823,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z2212 43),Z7574,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3392,(R Z4886 u124 124)⟩,⟨⟨(R u23 Z1152 23),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z2357 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3758,(R Z5172 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5358 u84 84) u91 91),Z247,Z247⟩,⟨Z1774,(R (R Z7201 u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2720 113),(R Z4294 u84 84)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5627 u90 90),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z2047,Z7421,Z2047,Z2047⟩,(R Z3076 u28 28),Z4708⟩,⟨⟨Z992,(R Z5866 u124 124),Z992,Z992⟩,⟨(R u107 Z2239 107),Z7628,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3491,(R Z5066 u78 78)⟩,⟨⟨(R u96 Z1241 96),Z6934,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R (R Z2458 u16 16) u64 64),Z3859,(R Z5202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5246 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1382 u28 28),Z6980,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2516 113),(R Z3980 u78 78)⟩,⟨⟨(R u23 Z320 23),(R Z5434 u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1875,(R Z7303 u16 16),Z1875,Z1875⟩,(R u120 Z2818 120),(R Z4450 u90 90)⟩,⟨⟨(R Z693 u16 16),(R (R Z5677 u91 91) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u120 Z2087 120),Z7484,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3189,(R Z4781 u124 124)⟩,⟨⟨Z1098,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1098,Z1098⟩,⟨(R u45 Z2308 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3595,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z7062 u16 16),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R u113 Z2553 113),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨Z366,Z5479,Z366,Z366⟩,⟨Z1953,(R Z7332 u16 16),Z1953,Z1953⟩,(R u113 Z2921 113),(R Z4492 u91 91)⟩,⟨⟨(R u96 (R u76 Z809 76) 96),(R (R Z5705 u91 91) u124 124),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨Z2175,Z7517,Z2175,Z2175⟩,(R Z3236 u64 64),(R Z4831 u90 90)⟩,⟨⟨Z1138,Z6781,Z1138,Z1138⟩,⟨(R u109 Z2328 109),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3688,(R (R Z5131 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5325 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (R Z7172 u64 64) u128 128),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,(R u113 Z2617 113),Z4224⟩,⟨⟨(R u65 Z437 65),(R (R Z5592 u90 90) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1994,Z7399,Z1994,Z1994⟩,(R (R Z2996 u90 90) u124 124),Z4656⟩,⟨⟨Z906,(R Z5829 u124 124),Z906,Z906⟩,⟨(R u43 Z2222 43),Z7580,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3452,Z4892⟩,⟨⟨(R u23 Z1158 23),Z6895,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 Z2363 109),Z3762,(R (R Z5180 u78 78) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5391 u84 84),Z267,Z267⟩,⟨Z1781,Z7223,Z1781,Z1781⟩,Z2754,(R Z4312 u84 84)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5632 u90 90),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z2051,Z7426,Z2051,Z2051⟩,(R u45 Z3108 45),(R Z4751 u78 78)⟩,⟨⟨Z999,Z5972,Z999,Z999⟩,⟨(R u43 Z2243 43),Z7635,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3546,(R Z5071 u78 78)⟩,⟨⟨Z1254,Z6942,Z1254,Z1254⟩,(R Z2482 u128 128),Z3863,(R Z5207 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5219 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R Z6962 u30 30),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,(R u49 Z2505 49),Z3875⟩,⟨⟨Z289,(R (R Z5400 u84 84) u124 124),Z289,Z289⟩,⟨(R u107 Z1818 107),(R Z7239 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2772 120),Z4350⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z5638 u90 90),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z2060,(R Z7435 u30 30),Z2060,Z2060⟩,(R u109 Z3137 109),(R Z4760 u78 78)⟩,⟨⟨(R Z1015 u28 28),(R Z6038 u16 16),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u43 Z2250 43),(R Z7657 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3564,(R (R Z5080 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5256 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,(R u49 Z2523 49),Z4020⟩,⟨⟨Z335,(R (R Z5440 u90 90) u124 124),Z335,Z335⟩,⟨Z1886,(R Z7312 u16 16),Z1886,Z1886⟩,(R u120 Z2870 120),(R Z4464 u90 90)⟩,⟨⟨Z724,(R Z5685 u91 91),Z724,Z724⟩,⟨(R u120 Z2092 120),Z7501,(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3203,(R (R Z4787 u84 84) u91 91)⟩,⟨⟨Z1107,Z6332,Z1107,Z1107⟩,⟨(R u109 Z2313 109),(R Z7703 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3635,(R (R (R Z5115 u78 78) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5304 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1591,(R Z7109 u30 30),Z1591,Z1591⟩,(R u113 Z2558 113),(R Z4168 u78 78)⟩,⟨⟨Z382,(R Z5496 u124 124),Z382,Z382⟩,⟨Z1962,(R Z7341 u16 16),Z1962,Z1962⟩,Z2942,(R Z4506 u91 91)⟩,⟨⟨(R u76 Z821 76),(R Z5799 u124 124),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2201,(R (R Z7545 u64 64) u128 128),Z2201,Z2201⟩,(R Z3260 u128 128),(R Z4837 u90 90)⟩,⟨⟨Z1144,Z6801,Z1144,Z1144⟩,⟨(R u45 Z2334 45),(R (R Z7811 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3713,(R (R Z5137 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5345 u84 84) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7186 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2660 120),Z4246⟩,⟨⟨(R Z483 u12 12),(R Z5617 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z2020,Z7409,Z2020,Z2020⟩,(R u43 Z3018 43),Z4676⟩,⟨⟨(R Z934 u90 90),(R Z5850 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z2228 107),(R Z7601 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3460,Z4903⟩,⟨⟨(R u23 Z1164 23),(R Z6919 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3799,(R Z5186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5238 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1317,Z6969,Z1317,Z1317⟩,(R u113 Z2509 113),Z3880⟩,⟨⟨(R Z297 u78 78),(R (R Z5409 u84 84) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1837,(R (R Z7291 u64 64) u128 128),Z1837,Z1837⟩,(R u120 Z2776 120),(R (R Z4424 u90 90) u91 91)⟩,⟨⟨(R u45 Z622 45),(R (R Z5644 u90 90) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2077,(R Z7457 u30 30),Z2077,Z2077⟩,Z3158,(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z6176,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u107 Z2273 107),Z7664,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3574,(R (R Z5086 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5283,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1492 29),Z7032,(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u49 Z2528 49),Z4048⟩,⟨⟨(R Z350 u87 87),(R Z5449 u91 91),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z7323 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2879 120),(R Z4468 u90 90)⟩,⟨⟨(R Z749 u16 16),(R Z5693 u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2097,Z7507,Z2097,Z2097⟩,(R Z3207 u128 128),(R Z4797 u84 84)⟩,⟨⟨Z1125,Z6476,Z1125,Z1125⟩,⟨(R u109 Z2317 109),(R Z7774 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3672,(R (R Z5121 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5311 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R Z7139 u30 30),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,(R u113 Z2603 113),(R Z4184 u78 78)⟩,⟨⟨Z393,Z5501,Z393,Z393⟩,⟨Z1982,(R (R Z7363 u16 16) u30 30),Z1982,Z1982⟩,Z2962,Z4620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5810,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2205,(R Z7569 u30 30),Z2205,Z2205⟩,Z3326,(R Z4847 u91 91)⟩,⟨⟨(R u23 Z1149 23),(R (R Z6828 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 Z2338 45),(R (R Z7829 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3733,(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5350 u84 84) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1768,(R Z7193 u30 30),Z1768,Z1768⟩,(R u113 Z2708 113),(R (R Z4266 u84 84) u91 91)⟩,⟨⟨Z512,(R Z5623 u90 90),Z512,Z512⟩,⟨Z2043,(R Z7414 u30 30),Z2043,Z2043⟩,(R Z3073 u64 64),Z4702⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5860 u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z2234 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465,(R (R Z5061 u78 78) u91 91)⟩,⟨⟨(R u23 Z1204 23),(R Z6930 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3830,(R Z5193 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5242 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z6974,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u113 Z2513 113),Z3884⟩,⟨⟨(R u23 Z308 23),(R (R Z5416 u84 84) u124 124),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1858,(R (R Z7298 u16 16) u30 30),Z1858,Z1858⟩,Z2787,(R Z4442 u90 90)⟩,⟨⟨(R u109 Z659 109),(R (R Z5651 u90 90) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u120 Z2083 120),(R (R Z7467 u64 64) u128 128),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R Z3182 u30 30) u64 64),(R Z4771 u90 90)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z6248 u16 16),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z2300 45),(R (R Z7672 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3589,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5290,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z7054 u16 16),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u113 Z2550 113),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z359,Z5473,Z359,Z359⟩,⟨Z1939,(R Z7328 u16 16),Z1939,Z1939⟩,(R (R u120 Z2891 120) u128 128),(R Z4486 u91 91)⟩,⟨⟨Z774,(R (R Z5699 u91 91) u124 124),Z774,Z774⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7513 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3232 u64 64),(R (R Z4826 u90 90) u91 91)⟩,⟨⟨Z1130,(R (R Z6770 u16 16) u30 30),Z1130,Z1130⟩,⟨(R u109 Z2325 109),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3683,(R (R Z5126 u78 78) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5321 u84 84),Z141,Z141⟩,⟨(R u96 Z1659 96),Z7156,(R u96 Z1659 96),(R u96 Z1659 96)⟩,(R u113 Z2613 113),(R Z4206 u91 91)⟩,⟨⟨Z404,Z5508,Z404,Z404⟩,⟨Z1991,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1991,Z1991⟩,(R Z2993 u124 124),(R Z4640 u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5825 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z2213 43),Z7576,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3395,Z4887⟩,⟨⟨(R u23 Z1153 23),(R (R Z6862 u64 64) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z2358 109),(R (R Z7851 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3759,(R (R Z5175 u78 78) u124 124)⟩⟩,⟨⟨⟨Z261,(R (R (R Z5360 u84 84) u91 91) u124 124),Z261,Z261⟩,⟨Z1778,(R Z7206 u30 30),Z1778,Z1778⟩,(R u113 Z2725 113),(R Z4296 u84 84)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5629 u90 90) u124 124),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z2048,(R (R Z7422 u64 64) u128 128),Z2048,Z2048⟩,(R (R Z3077 u28 28) u64 64),(R Z4722 u124 124)⟩,⟨⟨Z993,(R Z5867 u124 124),Z993,Z993⟩,⟨(R u107 Z2240 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3496,(R Z5067 u78 78)⟩,⟨⟨(R u120 (R u96 Z1242 96) 120),Z6935,(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,(R (R Z2459 u16 16) u64 64),Z3860,(R Z5203 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5250 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1383 u28 28),(R (R Z6981 u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2517 113),Z3984⟩,⟨⟨Z328,(R Z5435 u90 90),Z328,Z328⟩,⟨Z1877,(R Z7305 u16 16),Z1877,Z1877⟩,(R u120 Z2821 120),(R Z4452 u90 90)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5678 u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2088,(R (R Z7485 u64 64) u128 128),Z2088,Z2088⟩,Z3191,Z4782⟩,⟨⟨Z1099,Z6296,Z1099,Z1099⟩,⟨(R u45 Z2309 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3596,(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5298,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z7065 u16 16),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R u113 Z2554 113),(R Z4156 u78 78)⟩,⟨⟨Z369,Z5480,Z369,Z369⟩,⟨Z1955,(R (R Z7334 u16 16) u30 30),Z1955,Z1955⟩,(R u113 Z2924 113),(R Z4494 u91 91)⟩,⟨⟨(R u76 Z810 76),(R (R Z5706 u91 91) u124 124),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2176,Z7520,Z2176,Z2176⟩,Z3237,(R Z4832 u90 90)⟩,⟨⟨Z1140,Z6788,Z1140,Z1140⟩,⟨(R u45 Z2330 45),(R Z7794 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3707,(R (R Z5132 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5326 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z7173 u16 16),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,Z2628,Z4232⟩,⟨⟨(R u65 Z440 65),(R (R Z5593 u90 90) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1995,Z7400,Z1995,Z1995⟩,(R (R Z2998 u90 90) u124 124),(R Z4662 u124 124)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5830,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u43 Z2223 43),Z7583,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3454,Z4893⟩,⟨⟨(R u23 Z1159 23),Z6904,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R Z2381 u78 78),Z3763,(R Z5181 u78 78)⟩⟩,⟨⟨⟨Z276,(R Z5392 u84 84),Z276,Z276⟩,⟨Z1782,(R (R Z7226 u64 64) u128 128),Z1782,Z1782⟩,(R Z2757 u56 56),(R Z4318 u90 90)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z5633 u90 90),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z2053,Z7429,Z2053,Z2053⟩,(R u45 (R u29 Z3115 29) 45),(R Z4753 u78 78)⟩,⟨⟨Z1001,Z5976,Z1001,Z1001⟩,⟨(R u43 Z2244 43),Z7639,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3547,(R Z5072 u78 78)⟩,⟨⟨(R u29 Z1255 29),Z6944,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2483,Z3866,(R Z5209 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6963,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2506 113),Z3876⟩,⟨⟨(R Z294 u78 78),(R Z5403 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u107 Z1819 107),(R Z7263 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 Z2773 120),Z4362⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z5640 u90 90) u124 124),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z2064,Z7436,Z2064,Z2064⟩,(R u109 Z3139 109),(R Z4761 u78 78)⟩,⟨⟨Z1042,(R Z6040 u16 16),Z1042,Z1042⟩,⟨(R u107 Z2269 107),(R Z7658 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3569,(R (R Z5081 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5257 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z7015 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u49 Z2525 49),Z4032⟩,⟨⟨(R Z347 u87 87),(R Z5441 u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1887,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1887,Z1887⟩,(R u120 Z2872 120),(R Z4465 u90 90)⟩,⟨⟨(R Z746 u16 16),(R Z5687 u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2093,(R Z7503 u30 30),Z2093,Z2093⟩,Z3204,(R Z4790 u84 84)⟩,⟨⟨Z1108,Z6342,Z1108,Z1108⟩,⟨(R u109 Z2314 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3641,(R (R Z5118 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5305,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1592 23),Z7110,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2576 49),(R Z4172 u78 78)⟩,⟨⟨Z383,Z5497,Z383,Z383⟩,⟨Z1965,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1965,Z1965⟩,Z2946,(R Z4508 u91 91)⟩,⟨⟨(R u96 (R u76 Z822 76) 96),Z5802,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨Z2202,Z7555,Z2202,Z2202⟩,(R Z3261 u128 128),(R Z4843 u91 91)⟩,⟨⟨Z1145,Z6804,Z1145,Z1145⟩,⟨(R u45 Z2335 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3715,(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5346 u84 84) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1731,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1731,Z1731⟩,(R u120 Z2666 120),Z4248⟩,⟨⟨(R u76 Z489 76),(R Z5619 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z2021,(R (R Z7410 u64 64) u128 128),Z2021,Z2021⟩,(R u107 Z3037 107),(R Z4684 u124 124)⟩,⟨⟨(R u23 Z941 23),(R Z5854 u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z2229 107),(R Z7602 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3462,(R (R Z5057 u78 78) u84 84)⟩,⟨⟨(R u23 Z1173 23),(R Z6920 u16 16),(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3800,(R (R Z5190 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5239 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,(R (R Z6970 u64 64) u128 128),Z1327,Z1327⟩,(R u113 Z2510 113),Z3881⟩,⟨⟨(R Z298 u78 78),(R Z5410 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1843,(R Z7294 u16 16),Z1843,Z1843⟩,Z2777,(R Z4436 u90 90)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5645 u90 90),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u120 Z2078 120),(R Z7459 u30 30),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R Z3179 u64 64),(R Z4766 u78 78)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z6234 u16 16),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7665,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3575,(R (R Z5087 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5286,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1560 96),(R (R Z7033 u64 64) u128 128),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2529 49),(R Z4124 u78 78)⟩,⟨⟨(R Z351 u87 87),(R (R Z5451 u91 91) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u109 Z1918 109),(R Z7324 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2882 120),(R Z4480 u91 91)⟩,⟨⟨Z750,(R (R Z5695 u91 91) u124 124),Z750,Z750⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7508,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3208 u128 128),(R Z4798 u84 84)⟩,⟨⟨Z1126,(R Z6594 u30 30),Z1126,Z1126⟩,⟨(R u109 Z2320 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3675,(R (R Z5122 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5312,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1653 96),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2604 113),(R Z4188 u78 78)⟩,⟨⟨Z400,Z5502,Z400,Z400⟩,⟨Z1988,(R (R Z7368 u16 16) u30 30),Z1988,Z1988⟩,Z2965,Z4628⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5814 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2206,Z7570,Z2206,Z2206⟩,Z3353,(R Z4848 u91 91)⟩,⟨⟨(R u23 Z1150 23),Z6831,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u45 Z2339 45),(R (R Z7831 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3735,(R (R Z5169 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5351 u84 84) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1771,Z7198,Z1771,Z1771⟩,(R u113 Z2714 113),(R Z4280 u84 84)⟩,⟨⟨(R u43 Z531 43),(R Z5625 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2044,Z7415,Z2044,Z2044⟩,(R (R Z3074 u28 28) u64 64),Z4704⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5861 u124 124),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z2235 107),Z7614,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467,(R Z5064 u78 78)⟩,⟨⟨(R u23 Z1207 23),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u23 Z1207 23),(R u23 Z1207 23)⟩,Z2435,Z3854,(R (R Z5195 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5244 u90 90) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1371,Z6975,Z1371,Z1371⟩,(R u113 Z2514 113),Z3885⟩,⟨⟨Z309,(R Z5417 u84 84),Z309,Z309⟩,⟨Z1862,(R Z7299 u16 16),Z1862,Z1862⟩,(R u23 Z2807 23),(R Z4444 u90 90)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5652 u90 90),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2084,(R (R Z7473 u64 64) u128 128),Z2084,Z2084⟩,(R Z3183 u30 30),(R Z4772 u91 91)⟩,⟨⟨Z1095,(R Z6278 u16 16),Z1095,Z1095⟩,⟨(R u45 Z2301 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3591,(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1584 29),(R Z7055 u16 16),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2551 113),(R (R Z4140 u78 78) u90 90)⟩,⟨⟨Z360,Z5476,Z360,Z360⟩,⟨Z1943,(R Z7330 u16 16),Z1943,Z1943⟩,(R (R u120 Z2892 120) u128 128),(R Z4488 u91 91)⟩,⟨⟨Z775,(R Z5700 u91 91),Z775,Z775⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7514,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3234 u64 64),(R Z4829 u90 90)⟩,⟨⟨Z1131,(R Z6773 u16 16),Z1131,Z1131⟩,⟨(R u109 Z2326 109),(R Z7789 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3684,(R (R Z5129 u78 78) u91 91)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5322 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z7161,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,(R u113 Z2614 113),(R Z4208 u91 91)⟩,⟨⟨Z405,(R (R Z5590 u90 90) u91 91),Z405,Z405⟩,⟨Z1992,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1992,Z1992⟩,(R (R Z2994 u90 90) u124 124),Z4642⟩,⟨⟨Z883,Z5826,Z883,Z883⟩,⟨(R u43 Z2214 43),(R (R Z7577 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3418,Z4889⟩,⟨⟨(R u23 Z1154 23),(R (R Z6877 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z2360 109),(R (R Z7852 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3760,(R Z5176 u78 78)⟩⟩,⟨⟨⟨Z262,(R (R Z5361 u84 84) u91 91),Z262,Z262⟩,⟨Z1779,Z7215,Z1779,Z1779⟩,(R u113 Z2726 113),(R (R Z4302 u84 84) u124 124)⟩,⟨⟨(R u107 Z551 107),(R Z5630 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2049,Z7423,Z2049,Z2049⟩,(R (R Z3078 u28 28) u64 64),(R Z4724 u124 124)⟩,⟨⟨Z995,Z5868,Z995,Z995⟩,⟨(R u107 Z2241 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3512,(R Z5068 u78 78)⟩,⟨⟨(R u120 Z1243 120),(R Z6937 u30 30),(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R (R Z2460 u16 16) u64 64),Z3861,(R (R Z5205 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5252 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1385 u28 28),Z6988,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2518 113),(R Z4002 u91 91)⟩,⟨⟨Z330,(R Z5436 u90 90),Z330,Z330⟩,⟨Z1879,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1879,Z1879⟩,(R Z2839 u87 87),(R (R Z4458 u90 90) u124 124)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5681 u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u120 Z2089 120),(R (R Z7488 u64 64) u128 128),(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z3193,Z4783⟩,⟨⟨Z1101,Z6304,Z1101,Z1101⟩,⟨(R u45 Z2310 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613,(R (R Z5099 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5300 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1588 29),(R Z7066 u16 16),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2555 113),(R Z4160 u78 78)⟩,⟨⟨Z372,(R Z5485 u124 124),Z372,Z372⟩,⟨Z1956,(R Z7335 u16 16),Z1956,Z1956⟩,(R u113 Z2928 113),(R Z4496 u91 91)⟩,⟨⟨(R u96 Z811 96),(R Z5707 u91 91),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z2177,(R Z7533 u30 30),Z2177,Z2177⟩,Z3252,(R Z4833 u90 90)⟩,⟨⟨Z1141,(R (R Z6792 u64 64) u128 128),Z1141,Z1141⟩,⟨(R u45 Z2331 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3708,(R (R Z5133 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7175 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2637,Z4236⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5595 u90 90) u91 91) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2006,(R Z7402 u30 30),Z2006,Z2006⟩,Z2999,(R Z4664 u124 124)⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5831,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u43 Z2224 43),Z7584,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3455,Z4897⟩,⟨⟨(R u23 Z1160 23),Z6905,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3764,(R Z5182 u78 78)⟩⟩,⟨⟨⟨Z277,(R (R Z5394 u84 84) u124 124),Z277,Z277⟩,⟨Z1784,Z7227,Z1784,Z1784⟩,(R u120 Z2762 120),(R Z4320 u90 90)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z5635 u90 90) u124 124),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z2054,Z7430,Z2054,Z2054⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4755 u78 78) u90 90)⟩,⟨⟨Z1002,Z5984,Z1002,Z1002⟩,⟨(R u43 Z2245 43),Z7641,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3550,(R (R Z5073 u78 78) u84 84)⟩,⟨⟨(R u29 Z1267 29),(R (R Z6945 u64 64) u128 128),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2484 u128 128),Z3868,(R Z5210 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5221,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1315,Z6964,Z1315,Z1315⟩,(R u113 Z2507 113),Z3878⟩,⟨⟨(R Z295 u78 78),(R (R Z5405 u84 84) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u107 Z1828 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2774 120),Z4364⟩,⟨⟨(R u76 Z613 76),(R Z5641 u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2067,Z7440,Z2067,Z2067⟩,(R u109 Z3143 109),(R Z4762 u78 78)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z6165 u64 64) u128 128),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u107 Z2270 107),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3570,(R (R Z5083 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5279,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z7021 u64 64) u128 128),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u49 Z2526 49),(R Z4040 u124 124)⟩,⟨⟨Z348,(R Z5442 u90 90),Z348,Z348⟩,⟨Z1888,(R Z7320 u16 16),Z1888,Z1888⟩,(R u120 Z2876 120),(R Z4466 u90 90)⟩,⟨⟨(R Z747 u16 16),(R Z5688 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u120 Z2094 120),Z7504,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z3205 u128 128),(R Z4792 u84 84)⟩,⟨⟨Z1111,Z6344,Z1111,Z1111⟩,⟨(R u109 Z2315 109),Z7707,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3653,(R (R Z5119 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5306,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1608 96),(R (R Z7117 u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2579 49),(R (R Z4178 u78 78) u124 124)⟩,⟨⟨Z386,Z5498,Z386,Z386⟩,⟨Z1967,(R (R Z7344 u16 16) u30 30),Z1967,Z1967⟩,Z2958,Z4604⟩,⟨⟨(R u96 Z823 96),Z5805,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z2203,(R (R Z7560 u64 64) u128 128),Z2203,Z2203⟩,(R Z3262 u128 128),(R Z4844 u91 91)⟩,⟨⟨Z1146,(R (R Z6805 u64 64) u128 128),Z1146,Z1146⟩,⟨(R u45 Z2336 45),(R (R Z7822 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3716,(R Z5163 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5347 u84 84) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1742,Z7189,Z1742,Z1742⟩,(R (R Z2678 u84 84) u124 124),Z4252⟩,⟨⟨(R u76 Z500 76),(R Z5620 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z2032,Z7411,Z2032,Z2032⟩,(R u107 Z3042 107),Z4688⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z5855,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z2230 107),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3463,(R Z5058 u78 78)⟩,⟨⟨Z1201,(R Z6926 u16 16),Z1201,Z1201⟩,(R u109 (R u107 Z2419 107) 109),Z3810,(R (R Z5191 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5240 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1329 u28 28) u30 30),Z6971,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,(R u113 Z2511 113),Z3882⟩,⟨⟨(R Z299 u78 78),(R Z5411 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1853,(R Z7295 u16 16),Z1853,Z1853⟩,Z2780,(R Z4438 u90 90)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5646 u90 90),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u120 Z2081 120),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R Z3180 u30 30) u64 64),(R Z4767 u78 78)⟩,⟨⟨(R Z1091 u87 87),(R Z6236 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7666 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3578,(R (R Z5089 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5287,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R Z7036 u64 64) u128 128),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,(R u49 Z2532 49),(R Z4130 u78 78)⟩,⟨⟨(R Z352 u87 87),(R Z5452 u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u109 Z1925 109),(R Z7325 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u120 Z2888 120) u128 128),(R Z4482 u91 91)⟩,⟨⟨Z772,(R Z5696 u91 91),Z772,Z772⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7510,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3209,Z4804⟩,⟨⟨Z1127,(R (R Z6649 u64 64) u128 128),Z1127,Z1127⟩,⟨(R u109 Z2323 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3680,(R (R (R Z5124 u78 78) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5315 u84 84) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z7150,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,(R u113 Z2605 113),(R Z4202 u90 90)⟩,⟨⟨Z401,(R Z5506 u124 124),Z401,Z401⟩,⟨Z1989,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1989,Z1989⟩,Z2978,Z4632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5817,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z2210 43),Z7571,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3357,(R Z4873 u124 124)⟩,⟨⟨(R u23 Z1151 23),(R (R Z6838 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z2356 109),(R (R Z7832 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3756,(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5357 u84 84) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1772,Z7200,Z1772,Z1772⟩,(R u113 Z2718 113),(R Z4288 u84 84)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5626 u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z2046,Z7419,Z2046,Z2046⟩,(R (R Z3075 u28 28) u64 64),Z4706⟩,⟨⟨Z990,Z5862,Z990,Z990⟩,⟨(R u107 Z2238 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3489,(R Z5065 u78 78)⟩,⟨⟨(R (R Z1227 u32 32) u56 56),Z6933,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,(R Z2457 u16 16),Z3858,(R Z5200 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5245 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1381 u28 28),Z6978,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2515 113),Z3886⟩,⟨⟨(R u23 Z310 23),(R (R Z5431 u90 90) u91 91),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1866,(R Z7301 u16 16),Z1866,Z1866⟩,(R u120 Z2815 120),(R Z4448 u90 90)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5675 u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u120 Z2085 120),(R (R Z7482 u64 64) u128 128),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R Z3184 u30 30) u64 64),Z4778⟩,⟨⟨Z1096,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1096,Z1096⟩,⟨(R u45 Z2306 45),Z7683,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3593,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5295 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1585 29),(R (R Z7059 u16 16) u30 30),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2552 113),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨Z365,(R Z5478 u124 124),Z365,Z365⟩,⟨Z1947,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1947,Z1947⟩,(R u49 Z2902 49),(R Z4490 u91 91)⟩,⟨⟨(R u76 Z808 76),(R Z5701 u91 91),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z2155,Z7516,Z2155,Z2155⟩,(R Z3235 u64 64),(R Z4830 u90 90)⟩,⟨⟨Z1134,Z6779,Z1134,Z1134⟩,⟨(R u109 Z2327 109),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3686,(R (R Z5130 u78 78) u91 91)⟩⟩,⟨⟨⟨Z164,(R (R Z5324 u84 84) u124 124),Z164,Z164⟩,⟨(R u96 (R u92 Z1663 92) 96),(R (R Z7162 u64 64) u128 128),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,(R u113 Z2616 113),Z4220⟩,⟨⟨(R u1 Z414 1),(R (R Z5591 u90 90) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1993,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1993,Z1993⟩,(R (R Z2995 u90 90) u124 124),Z4652⟩,⟨⟨Z894,Z5827,Z894,Z894⟩,⟨(R u43 Z2216 43),(R Z7579 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3451,(R Z4891 u124 124)⟩,⟨⟨(R u23 Z1155 23),(R Z6885 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u109 Z2361 109),Z3761,(R Z5178 u78 78)⟩⟩,⟨⟨⟨Z263,(R (R Z5362 u84 84) u91 91),Z263,Z263⟩,⟨Z1780,Z7216,Z1780,Z1780⟩,Z2734,(R Z4306 u84 84)⟩,⟨⟨(R u107 Z556 107),(R Z5631 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2050,(R Z7425 u30 30),Z2050,Z2050⟩,Z3105,(R Z4728 u124 124)⟩,⟨⟨Z996,(R Z5872 u124 124),Z996,Z996⟩,⟨Z2242,(R Z7634 u30 30),Z2242,Z2242⟩,Z3540,(R (R Z5070 u78 78) u124 124)⟩,⟨⟨(R u120 (R u96 Z1247 96) 120),Z6938,(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,Z2479,Z3862,(R Z5206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5253 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1477 29),(R Z7005 u30 30),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2519 113),(R Z4004 u91 91)⟩,⟨⟨Z331,(R Z5437 u90 90),Z331,Z331⟩,⟨Z1882,(R Z7307 u16 16),Z1882,Z1882⟩,(R u120 Z2867 120),(R (R Z4460 u90 90) u124 124)⟩,⟨⟨(R Z696 u30 30),(R Z5682 u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2090,Z7490,Z2090,Z2090⟩,Z3201,(R Z4784 u84 84)⟩,⟨⟨Z1102,Z6306,Z1102,Z1102⟩,⟨(R u45 Z2311 45),(R Z7697 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3620,(R Z5100 u78 78)⟩⟩,⟨⟨⟨Z87,Z5301,Z87,Z87⟩,⟨(R u23 Z1589 23),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2556 113),(R Z4164 u78 78)⟩,⟨⟨(R Z377 u16 16),Z5486,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1959,(R Z7337 u16 16),Z1959,Z1959⟩,(R u113 Z2934 113),(R (R Z4502 u91 91) u124 124)⟩,⟨⟨(R u96 Z813 96),Z5790,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z2178,(R Z7537 u30 30),Z2178,Z2178⟩,Z3255,(R (R Z4835 u90 90) u124 124)⟩,⟨⟨Z1142,Z6794,Z1142,Z1142⟩,⟨(R u45 Z2332 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3710,(R (R (R Z5135 u78 78) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5343 u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7176 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2648,(R Z4242 u124 124)⟩,⟨⟨Z459,(R (R Z5596 u90 90) u91 91),Z459,Z459⟩,⟨Z2017,Z7405,Z2017,Z2017⟩,(R u43 Z3005 43),Z4666⟩,⟨⟨(R Z932 u84 84),(R Z5835 u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z2225 43),Z7586,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3456,(R Z4901 u124 124)⟩,⟨⟨(R u23 Z1161 23),Z6913,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3765,(R (R Z5184 u78 78) u124 124)⟩⟩,⟨⟨⟨Z285,(R Z5395 u84 84),Z285,Z285⟩,⟨(R u43 Z1789 43),Z7234,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2764 120),(R Z4322 u91 91)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5636 u90 90),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z2056,Z7432,Z2056,Z2056⟩,(R u45 (R u29 Z3125 29) 45),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨Z1005,Z6012,Z1005,Z1005⟩,⟨(R u43 Z2247 43),(R (R Z7642 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3560,(R (R (R Z5075 u78 78) u84 84) u90 90)⟩,⟨⟨Z1278,Z6959,Z1278,Z1278⟩,(R Z2485 u128 128),Z3873,Z5216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18492 ok18492)
